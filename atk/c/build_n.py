"""atk/c/build_n.py -- build discrete Li-Liu operator T_N for general N=2p (see Op),
compute the 48/65/95-dim character-subspace compression, and save *certificate data*.

Two independent pipelines:
  P0 (primary)   : g_chi via g_prim + e_chi   (audit/a path (a))
                   D_N via nc.D_batch default, K_N with nc.logPN_batch tail (routeb defaults)
  P1 (variant)   : g_chi via direct mod-2p Hurwitz sum (audit/a path (b))
                   D_N via refined Euler-Maclaurin (Nn=112/56, K=26/20)
                   K_N with nc.logPN_analytic (mobius prime-zeta, distinct algorithm)
The difference P0-P1 is used as the implementation-error matrix E in the certificate.
"""
import sys, os, math, json, time
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'audit','a'), os.path.join(ROOT,'audit','b')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import num_core as nc
from toperator import Op
import g_imprim as gi

OUT = os.path.join(ROOT, 'atk', 'c')


def D_refined(w, N):
    """D_N(w) with higher-order Euler-Maclaurin than nc.D_batch."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    out = np.zeros_like(w)
    for m in range(1, len(lc.C_COEFF) + 1):
        c = lc.C_COEFF[m - 1]
        if c == 0:
            continue
        sv = m * (1.0 + w)
        if m == 1:
            z, zp, zpp = nc.zeta_derivs(sv, Nn=112, K=26, adaptive=False)
        else:
            z, zp, zpp = nc.zeta_derivs(sv, Nn=56, K=20, adaptive=False)
        out += c * (zpp / z - (zp / z) ** 2)
    return out - lc._rm_small_primes(w, N)


def Ksym_refined(w, SN, N):
    """K symbol S(N)(pi/N)^w P_N(w) zeta(1-w) with independent zeta and P_N algorithms."""
    zeta1 = nc.zeta_derivs(1.0 - w, Nn=96, K=24, adaptive=True)[0]
    lPN = nc.logPN_analytic(w, N)
    return SN * np.exp(w * math.log(math.pi / N)) * np.exp(lPN) * zeta1


def blocks(op, Dsym=None, Ksym=None):
    n, M = op.Mtot, op.M
    MD = np.zeros((n, n), np.complex128)
    MK = np.zeros((n, n), np.complex128)
    sd, sk = op.Dsym, op.Ksym
    if Dsym is not None: op.Dsym = Dsym
    if Ksym is not None: op.Ksym = Ksym
    for a in (0, 1):
        for b in (0, 1):
            sl = slice(a*M, (a+1)*M); sr = slice(b*M, (b+1)*M)
            MD[sl, sr] = op.D_block(a, b)
            MK[sl, sr] = op.K_block(a, b)
    op.Dsym, op.Ksym = sd, sk
    return MD, MK


def opnorm2_iter(E, niter=60, seed=7):
    """Power iteration upper estimate of ||E||_2 (||E||_2 <= sqrt(largest eigenvalue of E^H E))."""
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(E.shape[1]) + 1j*rng.standard_normal(E.shape[1])
    v /= np.linalg.norm(v)
    lam = 0.0
    for _ in range(niter):
        w = E @ v
        lam_new = float(np.vdot(w, w).real)
        if lam_new <= 0:
            return 0.0
        v = E.conj().T @ w
        nv = np.linalg.norm(v)
        if nv == 0:
            return 0.0
        v /= nv
        lam = lam_new
    return math.sqrt(lam)


def build(N, alpha=0.06, T=10.0, beta=0.125, tag=''):
    t0 = time.time()
    p = N // 2
    op = Op(N=N, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
    s = op.s_grid(); n = op.Mtot; M = op.M; dt = op.dt
    print(f'[{N}] op {time.time()-t0:.1f}s n={n} M={M} nch={op.nch} dt={dt}', flush=True)

    Aa = gi.g_imprim_grid(s, p=p, CHI=op.CHI) / (1.0 + s)[None, :]     # path (a)
    Ab = gi.g_imprim_direct(s, p=p, CHI=op.CHI) / (1.0 + s)[None, :]   # path (b)
    dA = float(np.max(np.abs(Aa - Ab) / np.maximum(np.abs(Aa), 1e-300)))
    dAabs = float(np.max(np.abs(Aa - Ab)))
    print(f'[{N}] A done {time.time()-t0:.1f}s  rel diff a/b = {dA:.2e}  abs = {dAabs:.2e}', flush=True)

    # ---- primary blocks
    MD0, MK0 = blocks(op)
    # ---- variant blocks
    Dv, Kv = {}, {}
    for key, rho in op.rhos.items():
        w = rho + 1j*op.lags*dt
        Dv[key] = D_refined(w, N)
    for key, rho in op.rhos.items():
        w = rho + 1j*op.lags*dt
        Kv[key] = Ksym_refined(w, op.SN, N)
    print(f'[{N}] symbols variant {time.time()-t0:.1f}s', flush=True)
    MDv, MKv = blocks(op, Dv, Kv)

    MP0 = op.P_part(Aa); MPv = op.P_part(Ab)
    MT0 = dt*(MP0 - MD0 - MK0)
    MTv = dt*(MPv - MDv - MKv)
    herm = float(np.linalg.norm(MT0 - MT0.conj().T) / np.linalg.norm(MT0))
    herm_v = float(np.linalg.norm(MTv - MTv.conj().T) / np.linalg.norm(MTv))
    E = MT0 - MTv
    EF = float(np.linalg.norm(E))
    E2 = opnorm2_iter(E)
    print(f'[{N}] matrices {time.time()-t0:.1f}s herm={herm:.1e}/{herm_v:.1e} ||E||_F={EF:.2e} ||E||_2~{E2:.2e}', flush=True)

    # ---- compression onto span{A_chi}
    At = Aa.conj()                      # (nch,n)
    B = Aa.T.copy()                     # (n,nch)
    G = At @ B                          # Gram
    F0 = MT0 @ B                        # (n,nch)  image of basis
    Fv = MTv @ Ab.T                     # (n,nch)
    S = At @ (MT0 @ B)                  # (nch,nch) = B^H MT0 B
    S2 = F0.conj().T @ F0               # = B^H T0^2 B
    phi = p - 1.0
    SP = dt * (2.0/phi) * (G @ G)       # exact P-compression
    SD = At @ (dt*MD0 @ B)
    SK = At @ (dt*MK0 @ B)
    from scipy.linalg import eigh
    ev, U = eigh(S2, G)
    c = U[:, -1]
    nrmc = math.sqrt(float(np.vdot(c, G @ c).real))
    c = c / nrmc                        # normalize in G-metric
    bound = math.sqrt(float(ev[-1].real))
    # rounded explicit vector (12 significant decimal digits, real+imag)
    cr = np.round(c.real, 12) + 1j*np.round(c.imag, 12)
    bound_r = float(np.linalg.norm(F0 @ cr) / math.sqrt(float(np.vdot(cr, G @ cr).real)))
    # full operator norm (numerical, for context)
    op2 = Op(N=N, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
    op2.setup(Aa)
    from toperator import lanczos_extreme
    normT, _, nit = lanczos_extreme(op2, niter=120)
    # Rayleigh decomposition of the certificate vector
    ray = float(np.vdot(c, S @ c).real)
    rayP = float(np.vdot(c, SP @ c).real)
    rayD = float(np.vdot(c, SD @ c).real)
    rayK = float(np.vdot(c, SK @ c).real)
    print(f'[{N}] bound={bound:.6f} (rounded {bound_r:.6f})  ||T||_full={normT:.6f}  '
          f'ray={ray:.4f} P={rayP:.4f} D={rayD:.4f} K={rayK:.4f}  time {time.time()-t0:.1f}s', flush=True)

    meta = dict(N=N, p=p, alpha=alpha, T=T, beta=beta, dt=dt, M=M, n=n, nch=int(op.nch),
                herm=herm, herm_v=herm_v, dA_rel=dA, dA_abs=dAabs, EF=EF, E2=E2,
                bound_proj=bound, bound_rounded=bound_r, normT_full=normT,
                ray=ray, rayP=rayP, rayD=rayD, rayK=rayK,
                S_ser=float(op.SN), secs=time.time()-t0, tag=tag)
    np.savez_compressed(os.path.join(OUT, f'cert_N{N}{tag}.npz'),
                        G=G, S=S, S2=S2, F0=F0, Fv=Fv, c=c, cr=cr, Aa=Aa, Ab=Ab,
                        SP=SP, SD=SD, SK=SK, meta=np.array(json.dumps(meta)))
    print(f'[{N}] saved -> cert_N{N}{tag}.npz', flush=True)
    return meta


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 194
    T = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
    tag = sys.argv[3] if len(sys.argv) > 3 else ''
    m = build(N, T=T, tag=tag)
    print(json.dumps(m, indent=1))
