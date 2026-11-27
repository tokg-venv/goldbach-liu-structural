"""s/b/sb_core.py -- paper-convention operator T_N with CORRECTED P_N and single-character residual norms.

Independent build for task-37 (s-b). Reuses:
  r/n/ncore.py            -- paper-convention g_chi routes (true contour: Hurwitz at complex s)
  r/n/ncore_fft.py        -- FFT route for N=2p (all odd chi)
  atk/c/build_n2.py       -- CORRECTED log P_N (logPN_A / logPN_B); D_refined
  ll_core.py              -- D_N_grid

Discipline:
  * g_chi is the paper (imprimitive) convention, computed at the complex contour points
    (never a Dirichlet series at a point);
  * P_N uses the corrected E_1 tail (atk/c/build_n2.logPN_A); NOT routeb/num_core.logPN_batch;
  * operator: (T h)(s) = int_{Gamma_N} E_N(s,zbar)/((1+s)(1+zbar)) h(z)|dz| on the two lines.
"""
import numpy as np, math, sys, os, json, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, 'r', 'n'), os.path.join(ROOT, 'atk', 'c'), os.path.join(ROOT, 'routeb')):
    if d not in sys.path:
        sys.path.insert(0, d)
import ll_core as LC
import ncore as NC
import build_n2 as B2
from scipy.special import gamma as GAM

OUT = os.path.join(ROOT, 's', 'b')


def pieces_A(w, N):
    """Pipeline A: log P_N from atk/c logPN_A; D from ll_core.D_N_grid; zeta from Hurwitz."""
    lPN = B2.logPN_A(w, N)
    D = LC.D_N_grid(w, None)
    Z = NC.hurwitz_z_zd(w, np.array([1.0]))[0][0, :]
    for q in NC.odd_primes_of(N):
        if q <= 2:
            continue
        qf = float(q)
        r = qf ** (-(1.0 + w))
        D -= math.log(qf) ** 2 * r / (1.0 - r)
    return D, np.exp(lPN), Z


def pieces_B(w, N):
    """Pipeline B: log P_N from atk/c logPN_B (Mobius prime-zeta tails); D from D_refined."""
    lPN = B2.logPN_B(w, N)
    D = B2.D_refined(w, N)
    Z = NC.hurwitz_z_zd(w, np.array([1.0]))[0][0, :]
    return D, np.exp(lPN), Z


def pieces_C(w, N):
    """Diagnostic ONLY: ncore._pieces-style D (subtracts p=2 local term a SECOND time).
    Used to reproduce/expose the r-n ncore bug; not a valid D_N."""
    D, PN, Z = pieces_A(w, N)
    r = 2.0 ** (-(1.0 + w))
    D = D - math.log(2.0) ** 2 * r / (1.0 - r)
    return D, PN, Z


def g_matrix(N, s, gmode='fft'):
    if gmode == 'fft':
        import ncore_fft as NF
        return NF.g_paper_2p_fft(N // 2, s)
    elif gmode == 'direct':
        return NC.g_paper_grid(N, s)
    raise ValueError(gmode)


def build_M(N, alpha=None, beta=0.125, T=10.0, dt=0.1, gmode='fft', pipeline='A',
            verbose=False):
    """Build discrete T_N matrix with dt weights absorbed (so ||T|| = max|eig M|)."""
    if alpha is None:
        alpha = 1.0 / math.log(N)
    t0 = time.time()
    ts = -T + dt * np.arange(int(round(2 * T / dt)) + 1)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    n = len(s)
    SN = LC.S_ser(N)
    phiN = float(NC.totient(N))
    g = g_matrix(N, s, gmode=gmode)                      # (ns, nch)
    A = g / (1.0 + s)[:, None]                           # a_chi grid values
    P = (2.0 / phiN) * (g @ g.conj().T)
    t1 = time.time()
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    pieces = {'A': pieces_A, 'B': pieces_B, 'C': pieces_C}[pipeline]
    Dv, PNv, Zv = pieces(uw, N)
    base = (N ** (-uw)) * SN * Zv * PNv
    G1 = base * GAM(uw)
    G2 = base / GAM(1.0 - uw)
    D = Dv[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = G1[idx] * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - G2[idx] * (A1[:, None] * D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
    M = 0.5 * (M + M.conj().T)
    out = dict(M=M, A=A, g=g, s=s, ts=ts, Mpts=len(ts), n=n, nch=g.shape[1], N=N, alpha=alpha,
               beta=beta, T=T, dt=dt, SN=SN, phiN=phiN, herm=herm, dt_units=dt,
               parts=dict(P=P, D=D, K=K), secs=time.time() - t0)
    if verbose:
        print(f"N={N} n={n} nch={out['nch']} alpha={alpha:.6f} herm={herm:.1e} build={out['secs']:.1f}s", flush=True)
    return out


def single_char_ratios(d, mat=None):
    """||T a_chi|| / ||a_chi|| for every odd chi (Euclidean norms; dt cancels)."""
    if mat is None:
        mat = d['M']
    A = d['A']
    F = mat @ A                                     # each column = T a_chi sampled
    na = np.linalg.norm(A, axis=0)
    nt = np.linalg.norm(F, axis=0)
    return nt / na, F


def components(d, j, F=None):
    """Component norms ||P a||, ||D a||, ||K a||, ||T a|| for character index j."""
    A = d['A']
    a = A[:, j]
    P, D, K = d['parts']['P'], d['parts']['D'], d['parts']['K']
    dt = d['dt']
    # careful: parts are the *kernel matrices without dt*; M = dt*(P-D-K)/den
    den = (1.0 + d['s'])
    # grid-vector norms: ||x||_L2^2 = dt * sum |x_i|^2
    Pa = dt * ((P @ a) / den)
    Da = dt * ((D @ a) / den)
    Ka = dt * ((K @ a) / den)
    # these are the (T h)(s_i) values (each already includes dt via the sum)
    return dict(P=float(np.linalg.norm(Pa)), D=float(np.linalg.norm(Da)),
                K=float(np.linalg.norm(Ka)), T=float(np.linalg.norm(Pa - Da - Ka)))
