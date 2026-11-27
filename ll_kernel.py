"""
ll_kernel.py -- batched construction of the discretised Li-Liu operator
               T_N = P_N - D_N - K_N  on the boundary of the strip.

    from ll_kernel import kernel_matrix
    res = kernel_matrix(194, alpha=0.06, T=6.0, dt=0.02)
"""
import numpy as np, math
import ll_core as L
from scipy.special import gamma as Gamma

_NM = 64

def vzeta(s_arr):
    s = np.asarray(s_arr, dtype=np.complex128)
    tot = np.zeros_like(s)
    for n in range(1, _NM+1):
        tot += n**(-s)
    w = _NM+1.0
    tot += w**(1-s)/(s-1) + 0.5*w**(-s)
    rs = s.copy()
    for k in range(1, 21):
        m = 2*k-1
        if k > 1: rs = rs*(s+(m-2))*(s+(m-1))
        tot += float(L._B[2*k])/math.factorial(2*k)*rs*w**(-s-2*k+1)
    return tot

def _tail_vec(w, X, scale):
    """int_X^inf u^{-1-scale*w}/log u du, vectorised over w (grouped by Re)."""
    w = np.asarray(w, dtype=np.complex128)
    out = np.zeros_like(w)
    cs = np.unique(np.round(scale*w.real, 8))
    for c in cs:
        m = np.isclose(scale*w.real, c, atol=1e-7)
        t = scale*w[m].imag
        V = 40.0/max(c, 1e-6)
        v = np.linspace(0.0, V, 1200)
        f = np.exp(-1j*np.outer(t, v))/(math.log(X)+v)[None, :]
        out[m] = np.trapezoid(f, v, axis=1)
    return out


_PR2 = L.primes_upto(20000)
_LP2 = np.log(_PR2.astype(float))**2

def _psi1(w_arr):
    """Psi(1+w) = (log zeta)''(1+w) by finite differences of zeta (hurwitz, a=1)."""
    from ll_core import hurwitz
    out = np.zeros(len(w_arr), dtype=np.complex128)
    h = 1e-3
    for i, w in enumerate(w_arr):
        s = 1.0 + w
        z0 = complex(hurwitz(s, np.array([1.0]))[0])
        zp = complex(hurwitz(s+h, np.array([1.0]))[0])
        zm = complex(hurwitz(s-h, np.array([1.0]))[0])
        z1 = (zp-zm)/(2*h); z2 = (zp-2*z0+zm)/h**2
        out[i] = z2/z0 - (z1/z0)**2
    return out

def _psi_many(s_arr, sofar):
    """add sum over primes of log^2 p p^{-s}/(1-p^{-s})^2 (valid for Re s >= 2)."""
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    out = np.zeros_like(s_arr)
    for i in range(0, len(s_arr), 128):
        ss = s_arr[i:i+128]
        acc = np.zeros(len(ss), dtype=np.complex128)
        for j in range(0, len(_PR2), 512):
            p = _PR2[j:j+512].astype(np.complex128)
            x = p[None, :]**(-ss[:, None])
            acc += (_LP2[j:j+512][None, :]*x/(1-x)**2).sum(axis=1)
        X = float(_PR2[-1])
        acc += X**(1-ss)*(np.log(X)/(ss-1) + 1/(ss-1)**2)
        out[i:i+128] = acc
    return out

def D_N_batch(w_arr, N=None, MMAX=12):
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = _psi1(w_arr)
    for m in range(2, MMAX+1):
        c = L.C_COEFF[m-1]
        if c == 0: continue
        out += c*_psi_many(m*(1+w_arr), None)
    ps = [2]
    if N:
        n = int(N)
        for q in L.primes_upto(int(np.sqrt(n))+1):
            if n % q == 0:
                while n % q == 0: n //= q
                if q not in ps: ps.append(q)
        if n > 1 and n not in ps: ps.append(n)
    for q in ps:
        r = q**(-(1+w_arr))
        out -= np.log(q)**2*r/(1-r)
    return out

def batch_logPN(w_arr, N):
    w = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w)
    X = L._XP
    for p, lp in zip(L._PR_XP_o, L._LPR):
        if N % p:
            out += np.log1p(p**(-w)/(p-2))
    out += X**(-w)*_tail_vec(w, X, 1.0) - 0.5*X**(-2*w)*_tail_vec(w, X, 2.0)
    return out

def batch_PN(w_arr, N):
    return np.exp(batch_logPN(w_arr, N))

def kernel_matrix(N, alpha, beta=0.125, T=6.0, dt=None, p=None, want_mats=False):
    p = p or N//2
    if dt is None: dt = alpha/2.0
    ts = np.arange(-T, T+1e-9, dt); nt = len(ts)
    pts = np.concatenate([alpha+1j*ts, beta+1j*ts]); npts = len(pts)
    SN = L.S_ser(N)

    # ---- P_N (exact low rank)
    CHI, js = L.char_table(p); nch = len(js)
    A = np.zeros((nch, npts), dtype=np.complex128)
    for i, s in enumerate(pts):
        A[:, i] = L.g_chi(s, p, CHI)          # NO 1/(1+s): the denominator is applied once via den below
    Pmat = (2.0/(p-1))*(A.T @ A.conj())

    # ---- w_ij = s_i + conj(z_j): Re w in 3 values, Im w = t_i - u_j
    dts = np.arange(-(nt-1), nt)*dt          # Im w = t_i - t_j  (length 2nt-1)
    rews = [2*alpha, alpha+beta, 2*beta]
    tabP, tabD, tabS = {}, {}, {}
    for r in rews:
        wv = r+1j*dts
        tabP[r] = batch_PN(wv, N)
        tabD[r] = D_N_batch(wv, N)
        tabS[r] = SN*vzeta(wv)*tabP[r]

    def gather(tab):
        out = np.zeros((npts, npts), dtype=np.complex128)
        sg = (alpha, beta)
        for a in range(2):
            for b in range(2):
                ii = np.arange(nt)[:, None]; jj = np.arange(nt)[None, :]
                k = (ii-jj)+(nt-1)
                r = sg[a]+sg[b]
                out[a*nt:(a+1)*nt, b*nt:(b+1)*nt] = tab[r][k]
        return out

    PwM, DwM, SNwM = gather(tabP), gather(tabD), gather(tabS)

    # ---- K_N(s_i, conj z_j)
    S = pts[:, None]; Z = np.conj(pts)[None, :]; W = S+Z
    Kmat = N**(-W)*SNwM*(Gamma(0.5-S)*Gamma(W)/Gamma(0.5+Z)
                         + Gamma(0.5-Z)*Gamma(W)/Gamma(0.5+S)
                         - Gamma(0.5-S)*Gamma(0.5-Z)/Gamma(1-W))

    den = (1+pts)[:, None]*(1+np.conj(pts))[None, :]
    E = Pmat - DwM - Kmat
    wts = np.full(npts, dt)
    R = np.sqrt(np.outer(wts, wts))/den
    def nrm(X): 
        ev = np.linalg.eigvalsh(R*X); return float(np.max(np.abs(ev))), ev
    out = dict(N=N, p=p, alpha=alpha, beta=beta, T=T, dt=dt, npts=npts,
               norm=nrm(E)[0], normP=nrm(Pmat)[0], normD=nrm(DwM)[0], normK=nrm(Kmat)[0],
               evT=nrm(E)[1], ts=ts, diagE=np.diag(E))
    if want_mats:
        out.update(P=Pmat, D=DwM, Km=Kmat, E=E)
    return out

if __name__ == "__main__":
    import time
    for a in [0.10, 0.06]:
        t0 = time.time()
        r = kernel_matrix(194, alpha=a, T=6.0)
        print(f"alpha={a}: npts={r['npts']} ||T||={r['norm']:.3f} ||P||={r['normP']:.3f} "
              f"||D||={r['normD']:.2f} ||K||={r['normK']:.2f}  [{time.time()-t0:.1f}s]", flush=True)
