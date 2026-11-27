"""r/b/lib_ptval.py -- PAPER-CONVENTION point-value lower bound for ||T_N||.

DERIVATION (paper Sec. 5.4, Prop 5.4; reversed Cauchy-Schwarz)
----------------------------------------------------------------
H_N = H^2(S_N), S_N = {alpha < Re s < beta}; boundary norm
    ||h||^2 = int_R |h(alpha+it)|^2 dt + int_R |h(beta+it)|^2 dt      (Gamma_N, |dz| arc length)
Reproducing kernel at z in S_N  [(5.6)]:
    k_z(s) = (1/(4 Delta)) csc( pi (s + zbar - 2 alpha) / (2 Delta) ),   Delta = beta - alpha
    h(z) = <h, k_z>_{H_N}
Normalisation [(5.7)]  (z = sigma + i tau, sigma = Re z):
    ||k_z||^2 = (1/(4 Delta)) csc( pi (sigma - alpha)/Delta )
              = 1 / ( 4 Delta * sin( pi (sigma-alpha)/Delta ) )
Paper identity (proof of 5.8):
    E_N(s,zbar) / ((1+s)(1+zbar)) = < T_N k_z , k_s >_{H_N}
Hence for EVERY pair s,z in the OPEN strip:
    |E_N(s,zbar)| / (|1+s||1+zbar|) <= ||T_N k_z|| ||k_s|| <= ||T_N|| ||k_z|| ||k_s||
i.e. the RIGOROUS lower bound (no constant left undetermined)

  ||T_N||  >=  B_N(s,z) := |E_N(s,zbar)| * 4 Delta * sqrt( sin(pi(sig_s-a)/D) sin(pi(sig_z-a)/D) )
                            / ( |1+s| |1+zbar| )

with sig_s = Re s, sig_z = Re z, a = alpha, D = Delta.  Diagonal case sig_s=sig_z, s=z
reduces to the form used in atk/d.

Residual (paper 2.17 / CONVENTIONS):
   E_N(s,zbar) = P_N(s,zbar) - D_N(s+zbar) - K_N(s,zbar),
   P_N(s,zbar) = (2/phi(N)) sum_{chi in X_N^-} g_chi(s) conj(g_chi(z)),
   g_chi(s)    = (L'/L)(1/2+s, chi mod N)   [PAPER convention: g_prim + e_chi, audit/b/audit_lib]
   D_N(w)      = sum_{(n,N)=1} Lambda^2(n) n^{-1-w}          (ll_core.D_N_grid)
   K_N(s,zbar) = S(N) (pi/N)^w P_Nprod(w) zeta(1-w) X1(s) X1(zbar),   w = s+zbar,
                 X1(u) = Gamma((3/2-u)/2)/Gamma((3/2+u)/2).

P_Nprod (the Euler product) is computed with the CORRECTED tail expansion
(E_1((k+m-1+m w) log X), not the buggy E_1(2 w log X) of routeb/num_core.logPN_batch).
We never call ll_kernel.batch_PN or num_core.logPN_batch.
"""
import sys, os, math
import numpy as np
from scipy.special import exp1
from scipy.special import gamma as Gamma

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "audit", "b")):
    if d not in sys.path:
        sys.path.insert(0, d)
import ll_core as lc
import audit_lib as al            # audit/b/audit_lib.py: paper g_chi (g_prim + e_chi)

# ------------------------------------------------------------------ corrected log P_Nprod
_XP = 3.0e5
_PR = lc.primes_upto(int(_XP)).astype(float)
_PR = _PR[_PR > 2]
_LPR = math.log(_XP)


def logPN_A(w, N):
    """Corrected log Euler product  sum_{p>2, p nmid N} log(1 + p^{-w}/(p-2)).
    Exact product p <= 3e5 + E_1 tail expansion (atk/c/build_n2.py pipeline A, audited)."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    keep = (int(N) % _PR.astype(np.int64)) != 0
    p = _PR[keep]
    out = np.zeros(len(w), dtype=np.complex128)
    step = 128
    for i0 in range(0, len(w), step):
        wc = w[i0:i0 + step]
        x = p[None, :] ** (-wc[:, None])
        out[i0:i0 + step] = np.log1p(x / (p[None, :] - 2.0)).sum(axis=1)
    for m in range(1, 6):
        sgn = (-1.0) ** (m + 1) / m
        for k in range(0, 10):
            coef = sgn * math.comb(k + m - 1, m - 1) * (2.0 ** k)
            d = k + m - 1 + m * w
            if np.all(d.real > 0.02):
                out += coef * exp1(d * _LPR)
    return out


_P0 = 3000.0
_PR0 = lc.primes_upto(int(_P0)).astype(float)
_PR0 = _PR0[_PR0 > 2]


def _pzeta(s):
    """prime zeta function P(s) = sum_p p^{-s}, Re s > 1 (Mobius over zeta)."""
    out = 0.0
    for m in range(1, 30):
        mu = lc._mu(m)
        if mu == 0:
            continue
        z = lc.zeta_c(m * complex(s))
        if abs(z) < 1e-14:
            break
        out += mu * np.log(complex(z)) / m
    return out


def logPN_B(w, N):
    """Independent corrected log P_Nprod: exact product p<=3000 + Mobius prime-zeta tails."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    keep = (int(N) % _PR0.astype(np.int64)) != 0
    p = _PR0[keep]
    out = np.zeros(len(w), dtype=np.complex128)
    step = 512
    for i0 in range(0, len(w), step):
        wc = w[i0:i0 + step]
        x = p[None, :] ** (-wc[:, None])
        out[i0:i0 + step] = np.log1p(x / (p[None, :] - 2.0)).sum(axis=1)
    pall = _PR0

    def tail_sum(d):
        fin = np.zeros(len(w), dtype=np.complex128)
        for i0 in range(0, len(w), step):
            wc = d[i0:i0 + step]
            fin[i0:i0 + step] = (pall[None, :] ** (-(1.0 + wc[:, None]))).sum(axis=1)
        return np.array([_pzeta(1.0 + dd) for dd in d]) - 2.0 ** (-(1.0 + d)) - fin

    for m in range(1, 6):
        sgn = (-1.0) ** (m + 1) / m
        for k in range(0, 10):
            d = k + m - 1 + m * w
            if np.all(d.real > 3.5):
                continue
            coef = sgn * math.comb(k + m - 1, m - 1) * (2.0 ** k)
            out += coef * tail_sum(d)
    return out


# ------------------------------------------------------------------ E_N machinery
def X1(u):
    return Gamma((1.5 - u) / 2.0) / Gamma((1.5 + u) / 2.0)


def K_N(s_arr, z_arr, SN, N, w=None, use_B=False):
    """K_N(s_i, zbar_i) along paired arrays (or all pairs if w broadcast given)."""
    if w is None:
        w = np.asarray(s_arr) + np.conj(np.asarray(z_arr))
    w = np.asarray(w)
    shape = w.shape
    wf = np.ravel(w)
    lp = logPN_B(wf, N) if use_B else logPN_A(wf, N)
    zt = zeta_vec(1.0 - wf).reshape(shape)
    return (SN * np.exp(w * math.log(math.pi / N)) * np.exp(lp).reshape(shape) * zt
            * X1(np.asarray(s_arr)) * X1(np.conj(np.asarray(z_arr))))


def K_split(s_arr, z_arr, SN, N, W, use_B=False):
    """K_N(s_i, zbar_j) for the grid: K = X1(s_i) X1(zbar_j) * f(w_ij) with
    f(w) = S(N)(pi/N)^w exp(log P_Nprod(w)) zeta(1-w).  f is evaluated only on the DISTINCT w."""
    W = np.asarray(W)
    uW, inv = np.unique(np.round(W.ravel(), 12), return_inverse=True)
    lp = logPN_B(uW, N) if use_B else logPN_A(uW, N)
    fw = SN * np.exp(uW * math.log(math.pi / N)) * np.exp(lp) * zeta_vec(1.0 - uW)
    f = fw[inv].reshape(W.shape)
    return f * X1(np.asarray(s_arr))[:, None] * X1(np.conj(np.asarray(z_arr)))[None, :]


LOG2 = math.log(2.0)


def _L_prim_mat(uu, p, CHI):
    """L(u, chi_prim) for u a 1-D array -> (nu, nch); Hurwitz representation (generic p)."""
    uu = np.atleast_1d(np.asarray(uu, dtype=np.complex128))
    av = np.arange(1, p) / float(p)
    Z = al.hurwitz_grid(uu, av)                      # (nu, p-1)
    return (float(p) ** (-uu))[:, None] * (Z @ CHI.T)


def g_paper(s_arr, p, CHI, h=2e-5):
    """PAPER g_chi(s) = (L'/L)(1/2+s, chi mod N), N = 2p, p odd prime.
       g_paper = g_prim + e_chi(1/2+s)   (paper (3.8) / Euler factor at p=2; audit/a+b convention).
       Generic in p (audit_lib only implements p=97)."""
    s_arr = np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    u = 0.5 + s_arr
    L0 = _L_prim_mat(u, p, CHI)
    gprim = (_L_prim_mat(u + h, p, CHI) - _L_prim_mat(u - h, p, CHI)) / (2 * h * L0)
    c2 = CHI[:, 1]                                   # chi(2), a = 2 is index 1 of arange(1,p)
    eu = c2[None, :] * LOG2 / (2.0 ** u[:, None] - c2[None, :])
    return gprim + eu


def g_paper_direct(s_arr, p, CHI, h=2e-5):
    """INDEPENDENT route for validation: finite difference of L(u, chi mod 2p) with chi extended
    by zero off the units mod 2p (genuinely imprimitive object)."""
    s_arr = np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    u = 0.5 + s_arr
    N2 = 2 * p
    aa = np.arange(1, N2, 2)
    a = aa / float(N2)
    res = aa % p
    ok = res != 0
    C = np.zeros((CHI.shape[0], len(aa)), dtype=np.complex128)
    C[:, ok] = CHI[:, res[ok] - 1]

    def Lm(uu):
        uu = np.atleast_1d(np.asarray(uu, dtype=np.complex128))
        Z = al.hurwitz_grid(uu, a)                   # (nu, len(aa))
        return (float(N2) ** (-uu))[:, None] * (Z @ C.T)

    return (Lm(u + h) - Lm(u - h)) / (2 * h * Lm(u))


def Pmat(s_arr, z_arr, p, CHI):
    """P_N(s_i, zbar_j) = (2/phi) sum_chi g_chi(s_i) conj(g_chi(z_j)) -> (ns, nz)"""
    Gs = g_paper(s_arr, p, CHI)
    Gz = g_paper(z_arr, p, CHI)
    return (2.0 / (p - 1.0)) * (Gs @ Gz.conj().T)


sys.path.insert(0, os.path.join(ROOT, "routeb"))
import num_core as nc      # only D_batch / zeta_derivs (vectorised Euler-Maclaurin).
# NOT used anywhere: num_core.logPN_batch (known bug) and ll_kernel.batch_PN (known bug).


def D_vec(w, N):
    """D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w}, analytic continuation.
    Uses num_core.D_batch (vectorised); validated against ll_core.D_N_grid to 1e-9 (see report)."""
    shp = np.shape(w)
    return nc.D_batch(np.ravel(np.asarray(w, dtype=np.complex128)), N).reshape(shp)


def zeta_vec(w):
    """vectorised Riemann zeta on a complex array (audit_lib.hurwitz_grid with a=1, validated
    against ll_core.zeta_c to machine precision)."""
    shp = np.shape(w)
    out = al.hurwitz_grid(np.ravel(np.asarray(w, dtype=np.complex128)), np.array([1.0]))[:, 0]
    return out.reshape(shp)


def EN_matrix(s_arr, z_arr, p, CHI, SN, N, use_B=False, Klags=None):
    """E_N(s_i, zbar_j) -> (ns, nz) complex matrix, paper convention."""
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    z_arr = np.asarray(z_arr, dtype=np.complex128)
    P = Pmat(s_arr, z_arr, p, CHI)
    W = s_arr[:, None] + np.conj(z_arr)[None, :]
    Dw = D_vec(W, N)
    Kw = K_N(np.broadcast_to(s_arr[:, None], W.shape), z_arr[None, :], SN, N, w=W, use_B=use_B)
    return P - Dw - Kw, P, Dw, Kw


def bound_B(E, s_arr, z_arr, alpha, beta=0.125, normalize=True):
    """B_N(s_i,z_j) from the E_N matrix.  normalize=False returns |E| only."""
    D = beta - alpha
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    z_arr = np.asarray(z_arr, dtype=np.complex128)
    sig_s = s_arr.real[:, None]
    sig_z = np.conj(z_arr).real[None, :]
    sin_s = np.sin(math.pi * (sig_s - alpha) / D)
    sin_z = np.sin(math.pi * (sig_z - alpha) / D)
    if not normalize:
        return np.abs(E)
    fac = 4.0 * D * np.sqrt(np.maximum(sin_s * sin_z, 0.0))
    return np.abs(E) * fac / (np.abs(1.0 + s_arr)[:, None] * np.abs(1.0 + np.conj(z_arr))[None, :])


def delta_R(N):
    """(R) threshold delta_N = sqrt(S(N)/N) (log N)^{3/2}."""
    N = float(N)
    return math.sqrt(lc.S_ser(int(N)) / N) * math.log(N) ** 1.5


def Selftest():
    print("== r/b/lib_ptval self test ==")
    ok = True
    N = 194
    for w in [0.185 + 0.3j, 0.5 + 2.0j, 1.0 - 0.4j]:
        a = logPN_A(np.array([w]), N)[0]
        b = logPN_B(np.array([w]), N)[0]
        good = abs(a - b) < 1e-4 * max(1.0, abs(a))
        ok = ok and good
        print(f"  [{'PASS' if good else 'FAIL'}] logPN_A vs logPN_B at w={w}: {a:.10f} vs {b:.10f}  d={abs(a-b):.2e}")
    # kernel identity sanity: K_N via ll_core.K_N_fact with its (buggy-tail) P_N vs ours
    CHI, _ = lc.char_table(97)
    SN = lc.S_ser(N)
    s = 0.0925 + 0.5j
    Kmine = K_N(np.array([s]), np.array([s]), SN, N)[0]   # z = s  =>  w = s + conj(z) = 2 Re s
    Kref = lc.K_N_fact(s, np.conj(s), SN, N)
    print(f"  [info] K_N(s,sbar) at s={s}: ours={Kmine:.8f}  ll_core={Kref:.8f} (rel diff {abs(Kmine-Kref)/abs(Kref):.2e}; ll_core uses buggy tail)")
    # paper g_chi: two independent routes
    for s in [complex(0.0925, 0.5), complex(0.05, -1.3)]:
        ga = al.g_imprim_vec(s, CHI)
        gb = al.g_imprim_direct_vec(s, CHI)
        rel = float(np.max(np.abs(ga - gb) / np.maximum(np.abs(ga), 1e-300)))
        good = rel < 1e-8
        ok = ok and good
        print(f"  [{'PASS' if good else 'FAIL'}] paper g_chi route A vs B at s={s}: rel {rel:.2e}")
    print("== " + ("ALL PASS" if ok else "SOME FAILED") + " ==")
    return ok


if __name__ == "__main__":
    Selftest()
