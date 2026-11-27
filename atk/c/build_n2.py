"""atk/c/build_n2.py -- certificate builder v2 (corrected P_N!).

Fix relative to routeb/num_core.logPN_batch:
  log P_N(w) = sum_{p>2,p nmid N} log(1 + p^{-w}/(p-2))
  expansion over p>X:  sum_{m>=1} (-1)^{m+1}/m * sum_{k>=0} C(k+m-1,m-1) 2^k * E_1((k+m-1+m w) log X)
  (the legacy logPN_batch used tail(w) - 0.5*tail(2w) i.e. E_1(2w log X); the correct second-order
   argument is (1+2w) log X -- a genuine bug worth ~5e-3 in log P_N).
Two independent evaluators:
  A: exact Euler product p<=3e5 + analytic E_1 tail expansion (error <1e-4, verified vs exact sums)
  B: exact product p<=3000 + Mobius prime-zeta tails (error <1e-6)
"""
import sys, os, math, json, time
import numpy as np
from scipy.special import exp1
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'audit','a')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import num_core as nc
from toperator import Op, lanczos_extreme
import g_imprim as gi

OUT = os.path.join(ROOT, 'atk', 'c')
X1 = 3.0e5
_PR1 = lc.primes_upto(int(X1)).astype(float); _PR1 = _PR1[_PR1 > 2]
_L1 = math.log(X1)


def logPN_A(w, N):
    """Accurate log P_N: exact product p<=3e5 (p nmid N) + E_1 tail expansion."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    keep = (int(N) % _PR1.astype(np.int64)) != 0
    p = _PR1[keep]
    out = np.zeros(len(w), dtype=np.complex128)
    step = 128
    for i0 in range(0, len(w), step):
        wc = w[i0:i0+step]
        x = p[None, :]**(-wc[:, None])
        out[i0:i0+step] = np.log1p(x/(p[None, :] - 2.0)).sum(axis=1)
    # tail expansion
    for m in range(1, 6):
        sgn = (-1.0)**(m+1)/m
        for k in range(0, 10):
            coef = sgn*math.comb(k+m-1, m-1)*(2.0**k)
            d = k + m - 1 + m*w
            if np.all(d.real > 0.02):
                out += coef*exp1(d*_L1)
    return out


def _prime_factors(N):
    fs = []; n = int(N); d = 2
    while d*d <= n:
        if n % d == 0:
            while n % d == 0: n //= d
            fs.append(d)
        d += 1 if d == 2 else 2
    if n > 1: fs.append(n)
    return fs


_P0 = 3000.0
_PR0 = lc.primes_upto(int(_P0)).astype(float); _PR0 = _PR0[_PR0 > 2]


def logPN_B(w, N):
    """Independent accurate log P_N: exact product 2<p<=3000 (p nmid N) + Mobius prime-zeta tails.

    log P_N = sum_{2<p<=P0, p nmid N} log(1+x_p) + sum_{p>P0} sum_{m>=1} (-1)^{m+1}/m x_p^m,
    x_p = sum_{k>=0} 2^k p^{-k-1-w};  sum_{p>P0} p^{-1-d} = prime_zeta(1+d) - 2^{-1-d} - sum_{2<p<=P0} p^{-1-d}.
    Terms with Re(1+d) > 3.5 contribute <1e-11 and are skipped.
    """
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    keep = (int(N) % _PR0.astype(np.int64)) != 0
    p = _PR0[keep]
    out = np.zeros(len(w), dtype=np.complex128)
    step = 512
    for i0 in range(0, len(w), step):
        wc = w[i0:i0+step]
        x = p[None, :]**(-wc[:, None])
        out[i0:i0+step] = np.log1p(x/(p[None, :] - 2.0)).sum(axis=1)
    pall = _PR0                          # all primes 3..P0 (for the finite subtraction)

    def tail_sum(d):
        """sum_{p>P0} p^{-1-d}"""
        fin = np.zeros(len(w), dtype=np.complex128)
        for i0 in range(0, len(w), step):
            wc = d[i0:i0+step]
            fin[i0:i0+step] = (pall[None, :]**(-(1.0 + wc[:, None]))).sum(axis=1)
        return nc.prime_zeta(1.0 + d) - 2.0**(-(1.0 + d)) - fin

    for m in range(1, 6):
        sgn = (-1.0)**(m+1)/m
        for k in range(0, 10):
            d = k + m - 1 + m*w
            if np.all(d.real > 3.5):
                continue
            coef = sgn*math.comb(k+m-1, m-1)*(2.0**k)
            out += coef*tail_sum(d)
    return out


def D_refined(w, N):
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    out = np.zeros_like(w)
    for m in range(1, len(lc.C_COEFF) + 1):
        c = lc.C_COEFF[m-1]
        if c == 0: continue
        sv = m*(1.0 + w)
        if m == 1:
            z, zp, zpp = nc.zeta_derivs(sv, Nn=112, K=26, adaptive=False)
        else:
            z, zp, zpp = nc.zeta_derivs(sv, Nn=56, K=20, adaptive=False)
        out += c*(zpp/z - (zp/z)**2)
    return out - lc._rm_small_primes(w, N)


def blocks(op, Dsym=None, Ksym=None):
    n, M = op.Mtot, op.M
    MD = np.zeros((n, n), np.complex128); MK = np.zeros((n, n), np.complex128)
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
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(E.shape[1]) + 1j*rng.standard_normal(E.shape[1])
    v /= np.linalg.norm(v); lam = 0.0
    for _ in range(niter):
        wv = E @ v
        lam_new = float(np.vdot(wv, wv).real)
        if lam_new <= 0: return 0.0
        v = E.conj().T @ wv
        nv = np.linalg.norm(v)
        if nv == 0: return 0.0
        v /= nv; lam = lam_new
    return math.sqrt(lam)


def build(N, alpha=0.06, T=10.0, beta=0.125, legacy=True):
    t0 = time.time(); p = N//2
    op = Op(N=N, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
    s = op.s_grid(); n = op.Mtot; M = op.M; dt = op.dt
    print(f'[{N}] op {time.time()-t0:.1f}s n={n} nch={op.nch}', flush=True)
    Aa = gi.g_imprim_grid(s, p=p, CHI=op.CHI)/(1.0+s)[None, :]
    Ab = gi.g_imprim_direct(s, p=p, CHI=op.CHI)/(1.0+s)[None, :]
    dA_rel = float(np.max(np.abs(Aa-Ab)/np.maximum(np.abs(Aa), 1e-300)))
    # ---- symbols
    K0, K1, D1 = {}, {}, {}
    for key, rho in op.rhos.items():
        w = rho + 1j*op.lags*dt
        K0[key] = op.SN*np.exp(w*math.log(math.pi/N))*np.exp(logPN_A(w, N))*np.array([lc.zeta_c(1-ww) for ww in w])
    for key, rho in op.rhos.items():
        w = rho + 1j*op.lags*dt
        K1[key] = op.SN*np.exp(w*math.log(math.pi/N))*np.exp(logPN_B(w, N))*nc.zeta_derivs(1.0-w, Nn=96, K=24)[0]
        D1[key] = D_refined(w, N)
    print(f'[{N}] symbols {time.time()-t0:.1f}s', flush=True)
    MD0, _ = blocks(op)                       # legacy D (unchanged between pipelines)
    _, MK0 = blocks(op, Ksym=K0)              # K with corrected P_N (pipeline A)
    MDv, MKv = blocks(op, D1, K1)             # pipeline B
    dKPN = max(float(np.max(np.abs(K0[k]-op.Ksym[k])/np.maximum(np.abs(op.Ksym[k]),1e-300))) for k in K0)
    print(f'[{N}] max relative K-symbol change vs legacy logPN_batch = {dKPN:.2e}', flush=True)

    MP0 = op.P_part(Aa); MPv = op.P_part(Ab)
    MT0 = dt*(MP0 - MD0 - MK0)
    MTv = dt*(MPv - MDv - MKv)
    # legacy operator (legacy logPN_batch K block) for impact assessment
    MTleg = None
    if legacy:
        _, MKleg = blocks(op)          # op still holds the legacy Ksym
        MTleg = dt*(MP0 - MD0 - MKleg)
    herm = float(np.linalg.norm(MT0-MT0.conj().T)/np.linalg.norm(MT0))
    E = MT0 - MTv
    EF = float(np.linalg.norm(E)); E2 = opnorm2_iter(E)
    print(f'[{N}] matrices {time.time()-t0:.1f}s herm={herm:.1e} ||E||_F={EF:.2e} ||E||_2~{E2:.2e}', flush=True)

    At = Aa.conj(); B = Aa.T.copy()
    G = At @ B; F0 = MT0 @ B; Fv = MTv @ Ab.T
    S = At @ (MT0 @ B); S2 = F0.conj().T @ F0
    phi = p - 1.0
    SP = dt*(2.0/phi)*(G @ G)
    SD = At @ (dt*MD0 @ B); SK = At @ (dt*MK0 @ B)
    from scipy.linalg import eigh
    ev, U = eigh(S2, G); c = U[:, -1]
    c = c/math.sqrt(float(np.vdot(c, G @ c).real))
    bound = math.sqrt(float(ev[-1].real))
    cr = np.round(c.real, 12) + 1j*np.round(c.imag, 12)
    bound_r = float(np.linalg.norm(F0 @ cr)/math.sqrt(float(np.vdot(cr, G @ cr).real)))
    op2 = Op(N=N, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
    op2.setup(Aa)
    normT, _, _ = lanczos_extreme(op2, niter=120)
    ray = float(np.vdot(c, S @ c).real); rayP = float(np.vdot(c, SP @ c).real)
    rayD = float(np.vdot(c, SD @ c).real); rayK = float(np.vdot(c, SK @ c).real)
    # impact of the P_N bug on the full norm and on the bound
    impact = None
    if MTleg is not None:
        op3 = Op(N=N, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
        # matrix-free legacy needs op with legacy Ksym; rebuild symbols
        op3.setup(Aa)
        normT_leg, _, _ = lanczos_extreme(op3, niter=120)
        # legacy bound on the same subspace
        F_leg = MTleg @ B
        S2_leg = F_leg.conj().T @ F_leg
        evl, Ul = eigh(S2_leg, G); cl = Ul[:, -1]
        bound_leg = math.sqrt(float(evl[-1].real))
        impact = dict(normT_legacy=normT_leg, dnorm=normT-normT_leg,
                      bound_legacy=bound_leg, dbound=bound-bound_leg)
        print(f'[{N}] legacy (buggy logPN_batch): ||T||={normT_leg:.6f} bound={bound_leg:.6f}  '
              f'-> d||T||={normT-normT_leg:+.2e} dbound={bound-bound_leg:+.2e}', flush=True)
    meta = dict(N=N, p=p, alpha=alpha, T=T, beta=beta, dt=dt, M=M, n=n, nch=int(op.nch),
                herm=herm, dA_rel=dA_rel, dK_symbol_change=dKPN, EF=EF, E2=E2,
                bound_proj=bound, bound_rounded=bound_r, normT_full=normT,
                ray=ray, rayP=rayP, rayD=rayD, rayK=rayK, S_ser=float(op.SN),
                secs=time.time()-t0, impact=impact)
    print(f'[{N}] bound={bound:.6f} ||T||={normT:.6f} P={rayP:.4f} D={rayD:.4f} K={rayK:.4f} '
          f'({time.time()-t0:.1f}s)', flush=True)
    np.savez_compressed(os.path.join(OUT, f'cert2_N{N}.npz'),
                        G=G, S=S, S2=S2, F0=F0, Fv=Fv, c=c, cr=cr, Aa=Aa, Ab=Ab,
                        SP=SP, SD=SD, SK=SK, meta=np.array(json.dumps(meta)))
    print(f'[{N}] saved cert2_N{N}.npz', flush=True)
    return meta


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 194
    m = build(N)
    print(json.dumps(m, indent=1))
