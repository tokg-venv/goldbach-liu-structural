"""advC/top.py -- ADV-C independent operator construction (task-61).

Builds the Li-Liu discrete residual operator T_N on the two boundary lines
  Gamma_N = { alpha + i t } U { beta + i t },  |t| <= T,  dt grid,
in the paper convention (g_chi with epsilon_chi, true mod-N Hurwitz contour),
and with the D_N convention REQUIRED by the task:
      D = LC.D_N_grid(uw, N)   (pass N directly; never w,None + manual subtraction)

Everything else (P_N via group-FFT g_chi, P_N(w)/zeta via pieces) reuses the
team's validated sprint/C/scan2p.py modules; the D term is recomputed from the
gold-standard ll_core implementation and cross-checked against the fast one.

Matrix convention: orthonormal-cell basis => T_ij = dt * K(s_i, conj(s_j)),
K = E_N/((1+s)(1+zbar)).  norm = max |eig| of the symmetrized matrix.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np
from scipy.special import gamma as GAM
import ll_core as LC
import scan2p as SC


def build_T(N, alpha=None, beta=0.125, T=10.0, dt=0.1, use_LC_D=True, verbose=False):
    """Return dict with M (symmetrized), ts, alpha, beta, norms of components, delta."""
    t_start = time.time()
    if alpha is None:
        alpha = 1.0 / math.log(N)
    ts = np.arange(-T, T + 1e-9, dt)
    nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    n = len(s)
    SN = LC.S_ser(N)
    ci = SC.char_data(N)
    t0 = time.time()
    g, phiN = SC.g_matrix(N, s, charinfo=ci)
    t_g = time.time() - t0
    P = (2.0 / phiN) * (g @ g.conj().T)
    del g
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    del W
    t1 = time.time()
    Dv_fast, PNv, Zv = SC.pieces_fast(uw, N)
    if use_LC_D:
        Dv = LC.D_N_grid(uw, N)          # <<< gold standard, N passed directly
        max_dD = float(np.abs(Dv - Dv_fast).max())
        rel_dD = max_dD / float(np.abs(Dv).max())
    else:
        Dv = Dv_fast
        max_dD, rel_dD = 0.0, 0.0
    t_D = time.time() - t1
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw)
    G2 = baseW / GAM(1.0 - uw)
    D = Dv[idx]
    g1 = G1[idx]
    g2 = G2[idx]
    del baseW, G1, G2
    A1 = GAM(0.5 - s)
    B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1)
    D1 = np.conj(A1)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
    M = 0.5 * (M + M.conj().T)
    ev = np.linalg.eigvalsh(M)
    order = np.argsort(-np.abs(ev))
    norm = float(abs(ev[order[0]]))
    # component operator norms (same discretization)
    def _nrm(Aop):
        Ah = 0.5 * (Aop + Aop.conj().T)
        return float(np.abs(np.linalg.eigvalsh(Ah)).max())
    nP = _nrm(dt * P / den)
    nD = _nrm(-dt * D / den)
    nK = _nrm(-dt * K / den)
    nDK = _nrm(-dt * (D + K) / den)
    delta = math.sqrt(SN / N) * math.log(N) ** 1.5
    out = dict(N=int(N), alpha=float(alpha), beta=float(beta), T=float(T), dt=float(dt),
               nt=int(nt), n=int(n), nch=int(phiN // 2), SN=float(SN), delta=float(delta),
               norm=norm, norm_P=nP, norm_D=nD, norm_K=nK, norm_DK=nDK,
               top_ev=[float(ev[i]) for i in order[:6]], herm=herm,
               D_LC_vs_fast_maxabs=max_dD, D_LC_vs_fast_rel=rel_dD,
               t_g=t_g, t_D=t_D, secs=time.time() - t_start)
    if verbose:
        print(json.dumps({k: v for k, v in out.items() if k != "top_ev"}, indent=1), flush=True)
    return dict(M=M, ts=ts, s=s, alpha=alpha, beta=beta, info=out)


# ---------------------------------------------------------------- delta_N
def C2_own(P=10_000_000):
    """Independent C_2 = prod_{p>2}(1-1/(p-1)^2) via sieve + explicit tail bound."""
    sieve = np.ones(P + 1, bool)
    sieve[:2] = False
    for i in range(2, int(P ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    pr = np.nonzero(sieve)[0]
    pr = pr[pr > 2].astype(np.float64)
    logC = float(np.sum(np.log1p(-1.0 / (pr - 1.0) ** 2)))
    tail_lo = 0.0
    tail_hi = 1.0 / (P - 1.0) + 1.0 / (P - 1.0) ** 2   # sum_{n>=P} 1/(n-1)^2 <= ...
    return math.exp(logC), math.exp(logC) - math.exp(logC) * tail_hi, math.exp(logC) + math.exp(logC) * tail_hi


def S_own(N, C2v):
    """Singular series S(N) = 2 C_2 prod_{p|N,p>2} (p-1)/(p-2), independent implementation."""
    n = int(N)
    out = 1.0
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            if d > 2:
                out *= (d - 1.0) / (d - 2.0)
        d += 1 if d == 2 else 2
    if n > 2:
        out *= (n - 1.0) / (n - 2.0)
    return 2.0 * C2v * out


def delta_own(N, C2v):
    return math.sqrt(S_own(N, C2v) / N) * math.log(N) ** 1.5


# ---------------------------------------------------------------- band-limit test
def bandlimit_test(M, ts, alpha, beta):
    """h/a/acceptance.py test 2: low-freq smooth symmetric mode, expect ~4.3e-4."""
    nt = len(ts)
    env = np.exp(-(ts / 0.6) ** 2)
    v = np.zeros(2 * nt, dtype=np.complex128)
    v[:nt] = env / math.sqrt(2.0)
    v[nt:] = env / math.sqrt(2.0)
    v /= np.linalg.norm(v)
    q = abs(np.vdot(v, M @ v))
    return float(q), v
