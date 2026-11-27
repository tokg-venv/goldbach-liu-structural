
"""s/c/fastcore.py -- fast operator core for the coarse many-N scan (task-38).

Same physics as r/n/ncore.py (paper convention, true contour, direct mod-N Hurwitz g_chi),
but the N-independent kernel pieces are vectorised:
  * zeta, zeta', zeta'' via the SAME Bernoulli/Hurwitz asymptotic expansion that
    ll_core.hurwitz uses, but vectorised over w and at a = 1 only;
  * D_N(w) = sum_{m<=24} c_m Psi(m(1+w)) with Psi = z2/z - (z1/z)^2,
    replacing ll_core.D_N_grid's per-point mpmath calls (40 s -> <1 s);
  * P_N(w) (Euler product) and zeta(w) are cached by the w-grid.
Validated against ll_core.D_N_grid / _Psi_mp.
"""
import sys, os, math, time, hashlib
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
if ROOT not in sys.path: sys.path.insert(0, ROOT)
if os.path.join(ROOT, "r", "n") not in sys.path: sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import numpy as np
import ll_core as LC
import ncore as NC
from scipy.special import gamma as GAM

_B = LC._B
_BC = [float(_B[2*k]) / math.factorial(2*k) for k in range(1, 21)]   # K=20

def zeta_derivs(u, Nn=64, K=20):
    """zeta(u), zeta'(u), zeta''(u) for complex u, vectorised; same expansion as ll_core.hurwitz."""
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    n = np.arange(Nn, dtype=float)
    lb = np.log(1.0 + n)
    E = np.exp(-u[:, None] * lb[None, :])
    S0 = E.sum(axis=1); S1 = -(E * lb[None, :]).sum(axis=1); S2 = (E * lb[None, :]**2).sum(axis=1)
    w_ = float(Nn) + 1.0; lw = math.log(w_)
    W = np.exp(-u * lw); um1 = u - 1.0
    T0 = w_ / um1 * W; dT0 = -T0 * lw - T0 / um1
    d2T0 = W * (w_ * lw**2 / um1 + 2 * w_ * lw / um1**2 + 2 * w_ / um1**3)
    T1 = 0.5 * W; dT1 = -0.5 * lw * W; d2T1 = 0.5 * lw**2 * W
    Z = S0 + T0 + T1; Z1 = S1 + dT0 + dT1; Z2 = S2 + d2T0 + d2T1
    P = np.empty((len(u), K), np.complex128); Sd = np.empty((len(u), K), np.complex128)
    Sdd = np.empty((len(u), K), np.complex128)
    P[:, 0] = u; Sd[:, 0] = 1.0 / u; Sdd[:, 0] = -1.0 / u**2
    for k in range(2, K + 1):
        P[:, k-1] = P[:, k-2] * (u + (2*k-3)) * (u + (2*k-2))
        Sd[:, k-1] = Sd[:, k-2] + 1.0/(u + (2*k-3)) + 1.0/(u + (2*k-2))
        Sdd[:, k-1] = Sdd[:, k-2] - 1.0/(u + (2*k-3))**2 - 1.0/(u + (2*k-2))**2
    for k in range(1, K + 1):
        m2 = 2*k - 1
        Q = _BC[k-1] * P[:, k-1] * np.exp(-(u + m2) * lw)
        a = Sd[:, k-1] - lw; b = Sdd[:, k-1]
        Z += Q; Z1 += Q * a; Z2 += Q * (a*a + b)
    return Z, Z1, Z2

def zeta_val(u):
    return zeta_derivs(np.atleast_1d(np.asarray(u, dtype=np.complex128)))[0]

def Psi_vec(s_arr):
    Z, Z1, Z2 = zeta_derivs(np.atleast_1d(np.asarray(s_arr, dtype=np.complex128)))
    r = Z1 / Z
    return Z2 / Z - r * r

def zeta_from_hurwitz(w):
    """zeta(w), consistent with ncore._pieces' Zv = hurwitz_z_zd(w,[1.0])[0]."""
    return zeta_val(w)

def D_N_grid_fast(w_arr, N=None):
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w_arr)
    for m in range(1, len(LC.C_COEFF) + 1):
        c = LC.C_COEFF[m-1]
        if c == 0: continue
        out += c * Psi_vec(m * (1.0 + w_arr))
    return out - LC._rm_small_primes(w_arr, N)

# ------------------------------------------------------------------ p_N(w) cache
_PCACHE = {}
def _lPN_all(w):
    key = hashlib.md5(w.tobytes()).hexdigest()
    if key in _PCACHE: return _PCACHE[key]
    t0 = time.time()
    p = LC._PR_XP_o.astype(float); X = float(LC._XP)
    tot = np.zeros(len(w), dtype=np.complex128); step = 512
    for i0 in range(0, len(w), step):
        wc = w[i0:i0+step]; acc = np.zeros(len(wc), dtype=np.complex128)
        for j0 in range(0, len(p), 1024):
            pp = p[j0:j0+1024]
            acc += np.log1p(pp[None, :]**(-wc[:, None]) / (pp[None, :] - 2.0)).sum(axis=1)
        tot[i0:i0+step] = acc
    def tail(wc, V=40.0, npts=1200):
        v = np.linspace(0.0, V, npts)[None, :]
        f = np.exp(-wc[:, None] * v) / (math.log(X) + v)
        return X**(-wc) * np.trapezoid(f, v, axis=1)
    val = tot + tail(w) - 0.5 * tail(2*w)
    _PCACHE[key] = val
    return val

def pieces_fast(uw, N):
    """(D, PN, zeta) on the grid uw; same as ncore._pieces but fast."""
    Zv = zeta_val(uw)
    lPN = _lPN_all(uw).copy()
    # NB: ll_core._rm_small_primes subtracts the p=2 local term unconditionally, so
    # D_N_grid_fast(uw, None) = D_N with the p=2 term already removed.  For even N
    # (all our N) that is exactly what the definition D_N = sum_{(n,N)=1} wants,
    # so we must NOT subtract p=2 again (that was the r/n double-subtraction bug).
    D = D_N_grid_fast(uw, None)
    for q in NC.odd_primes_of(N):
        if int(q) == 2: continue
        qf = float(q)
        r = qf ** (-(1.0 + uw)); D -= math.log(qf)**2 * r / (1.0 - r)
        lPN -= np.log1p(qf ** (-uw) / (qf - 2.0))
    return D, np.exp(lPN), Zv

# ------------------------------------------------------------------ operator
def build_fast(N, alpha=None, beta=0.125, T=10.0, dt=0.2, gmode="auto", verbose=False):
    if alpha is None: alpha = 1.0 / math.log(N)
    t0 = time.time()
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j*ts, beta + 1j*ts]); n = len(s)
    SN = LC.S_ser(N); phiN = float(NC.totient(N))
    if gmode == "auto":
        gmode = "fft2p" if (N % 2 == 0 and LC.primes_upto(N//2)[-1] == N//2) else "direct"
    if gmode == "direct": g = NC.g_paper_grid(N, s)
    elif gmode == "fft2p":
        from ncore_fft import g_paper_2p_fft
        g = g_paper_2p_fft(N//2, s)
    else: raise ValueError(gmode)
    P = (2.0/phiN) * (g @ g.conj().T)
    t1 = time.time()
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j*np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = pieces_fast(uw, N)
    t2 = time.time()
    baseW = (N**(-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    D = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0/GAM(0.5 + s); C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1*(A1[:, None]*C1[None, :] + B1[:, None]*D1[None, :]) - g2*(A1[:, None]*D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
    M = 0.5 * (M + M.conj().T)
    t3 = time.time()
    if verbose:
        print("  N=%6d n=%4d nch=%5d phi=%6.0f | g %.1fs pieces %.1fs asm %.1fs | herm %.1e | tot %.1fs"
              % (N, n, g.shape[1], phiN, t1-t0, t2-t1, t3-t2, herm, t3-t0), flush=True)
    return dict(M=M, s=s, N=N, alpha=alpha, beta=beta, T=T, dt=dt, n=n, nt=nt, ts=ts,
                delta=NC.delta_N(N), SN=SN, herm=herm, gmode=gmode, nch=g.shape[1],
                t_g=t1-t0, t_pieces=t2-t1, t_asm=t3-t2, secs=t3-t0)