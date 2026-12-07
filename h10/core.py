"""h10/core.py -- shared loader/builder for the dyadic analysis of T_N.

口径 (task-55):
  * paper convention g_chi (mod-N Hurwitz route, via sprint/C/scan2p.py) -- reused from h9/ cache
  * D_N computed with ll_core.D_N_grid(w_arr, N) DIRECT (never D_N_grid(w, None) then hand subtraction)
  * P_N from the accepted Euler-product route (scan2p.pieces_fast == ll_core.log_P_N family)
  * no Dirichlet series for g_chi, no batch_PN
  * grid: s = [alpha + i t ; beta + i t], t in [-T,T] step dt, alpha = 1/log N, beta = 1/8
  * operator matrix M with dt weights absorbed: ||T_N|| = max|eig(M)| ; blocks use Euclidean norm
"""
import sys, os, math, json
from pathlib import Path
import numpy as np

ROOT = str(Path(__file__).resolve().parents[1])
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import ll_core as LC
import scan2p as SC
from scipy.special import gamma as GAM

H10 = os.path.join(ROOT, "h10")
DATA = os.path.join(H10, "data")
os.makedirs(DATA, exist_ok=True)


def build(N, T=10.0, dt=0.1, verbose=True):
    """Build T_N matrix (dt weights absorbed) with D_N via LC.D_N_grid(w, N) directly."""
    import time
    t0 = time.time()
    alpha = 1.0 / math.log(N)
    beta = SC.BETA
    ts = np.arange(-T, T + 1e-9, dt)
    nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    n = len(s)
    SN = LC.S_ser(N)
    ci = SC.char_data(N)
    g, phiN = SC.g_matrix(N, s, charinfo=ci)          # paper g_chi at complex contour points
    P = (2.0 / phiN) * (g @ g.conj().T)              # P_N (kernel, no den, no dt)
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dflat = LC.D_N_grid(uw, N)                        # <<< DIRECT, N passed
    Dm = Dflat[idx]
    lPN = SC._lPN_all(uw).copy()
    for q in SC.odd_primes_of(N):
        if int(q) == 2:
            continue
        qf = float(q)
        lPN -= np.log1p(qf ** (-uw) / (qf - 2.0))
    PNv = np.exp(lPN)
    Zv = SC.zeta_val(uw)
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    E = P - Dm - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    sym = lambda X: 0.5 * (X + X.conj().T)
    X = dt * E / den
    M = sym(X)
    MP = sym(dt * P / den); MD = -sym(dt * Dm / den); MK = -sym(dt * K / den)
    split_err = float(np.abs(MP + MD + MK - M).max())
    ev = np.linalg.eigvalsh(M)
    norm = float(np.abs(ev).max())
    delta = math.sqrt(SN / N) * math.log(N) ** 1.5
    rec = dict(N=N, T=T, dt=dt, nt=nt, s=s, ts=ts, alpha=alpha, beta=beta, SN=SN, delta=delta,
               M=M, MP=MP, MD=MD, MK=MK, Dflat=Dflat, uw=uw, norm=norm, split_err=split_err,
               herm=float(np.abs(M - M.conj().T).max()), secs=time.time() - t0,
               evs=np.sort(np.abs(ev))[::-1][:8])
    if verbose:
        print("[build] N=%d T=%g dt=%g n=%d nt=%d | ||T||=%.10f delta=%.10f c=%.6f | split=%.1e herm=%.1e | %.0fs"
              % (N, T, dt, n, nt, norm, delta, norm / delta, split_err, rec["herm"], rec["secs"]), flush=True)
    return rec


def tag(N, T, dt):
    return "op_N%d_T%g_dt%g" % (N, T, dt)


def save(rec):
    fn = os.path.join(DATA, tag(rec["N"], rec["T"], rec["dt"]) + ".npz")
    np.savez_compressed(fn, **{k: v for k, v in rec.items() if isinstance(v, (np.ndarray, float, int))})
    return fn


def load(N, T=10.0, dt=0.1):
    fn = os.path.join(DATA, tag(N, T, dt) + ".npz")
    d = np.load(fn)
    rec = {k: d[k] for k in d.files}
    for k in ("N", "nt"):
        rec[k] = int(rec[k])
    return rec


def adm_basis(alpha, beta, ts, dt=None):
    """admissible band-limited basis: one Euclidean-orthonormal vector per t-FFT bin.
    b_k = (e^{alpha xi} e^{i xi t}, e^{beta xi} e^{i xi t}) / ||.|| .
    Returns B (n x nt, B^H B = I) and xi (nt,)."""
    nt = len(ts)
    dt = float(ts[1] - ts[0]) if dt is None else dt
    xi = 2 * math.pi * np.fft.fftfreq(nt, d=dt)
    cols = []
    for k in range(nt):
        x = float(xi[k])
        b = np.concatenate([math.exp(alpha * x) * np.exp(1j * x * ts),
                            math.exp(beta * x) * np.exp(1j * x * ts)])
        cols.append(b / np.linalg.norm(b))
    return np.array(cols).T, xi
