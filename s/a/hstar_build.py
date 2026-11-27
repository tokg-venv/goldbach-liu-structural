
"""s/a/hstar_build.py -- h_* norm lower bound at paper normalization alpha=alpha_N=1/log N.
Builds the paper-caliber discrete operator T_N (ncore.build_M) and evaluates
  h_* = sum_{chi odd} g_chi(s)/(1+s),   ||T_N h_*||/||h_*||,  Rayleigh R,
plus P/D/K quadratic-form decomposition.  Writes s/a/hstar_big.json incrementally.
Usage: ./.venv/bin/python s/a/hstar_build.py N1 N2 ...
"""
import sys, os, json, math, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'r', 'n'))
import ll_core as LC
import ncore as NC

Ns = [int(x) for x in sys.argv[1:]] or [2986]
OUT = os.path.join(ROOT, 's', 'a', 'hstar_big.json')
res = json.load(open(OUT)) if os.path.exists(OUT) else {}

for N in Ns:
    alpha = 1.0 / math.log(N); beta = 0.125; T = 10.0; dt = alpha / 2.0
    t0 = time.time()
    p = N // 2
    mode = 'fft2p' if (N % 2 == 0 and N // 2 > 2 and bool(LC.primes_upto(p)[-1] == p)) else 'direct'
    d = NC.build_M(N, alpha=alpha, beta=beta, T=T, dt=dt, gmode=mode, verbose=True, return_parts=True)
    M, s, g, P, D, K = d['M'], d['s'], d['g'], d['P'], d['D'], d['K']
    n, nch = len(s), g.shape[1]
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    h = (g / (1.0 + s)[:, None]) @ np.ones(nch, dtype=complex)   # h_* grid values
    nh2 = float(np.vdot(h, h).real)
    Th = M @ h
    nTh2 = float(np.vdot(Th, Th).real)
    Po = dt * P / den; Do = dt * D / den; Ko = dt * K / den
    qP = float(np.vdot(h, Po @ h).real) / nh2
    qD = float(np.vdot(h, Do @ h).real) / nh2
    qK = float(np.vdot(h, Ko @ h).real) / nh2
    ev = np.linalg.eigvalsh(M)
    row = dict(N=N, p=p, mode=mode, alpha=alpha, beta=beta, T=T, dt=dt, n=n, nch=nch,
               S=float(LC.S_ser(N)), delta=float(NC.delta_N(N)),
               hthr=math.log(math.log(N)), S_thr=float(LC.S_ser(N) / (2 * math.log(math.log(N)))),
               normT=float(np.abs(ev).max()),
               norm_h2=nh2, norm_Th2=nTh2, ratio=float(math.sqrt(nTh2 / nh2)), R=float(np.vdot(h, Th).real) / nh2,
               qP=qP, qD=qD, qK=qK,
               qP_DK=qP - qD - qK,
               n_Ph2=float(np.vdot(Po @ h, Po @ h).real), n_Dh2=float(np.vdot(Do @ h, Do @ h).real),
               n_Kh2=float(np.vdot(Ko @ h, Ko @ h).real),
               herm=d['herm'], secs=time.time() - t0)
    # top eigenvector overlap (cost: eigh already done above)
    w, U = np.linalg.eigh(M); v = U[:, -1]
    row['overlap_top'] = float(abs(np.vdot(v, h))**2 / (float(np.vdot(v, v).real) * nh2))
    row['ev_top'] = [float(x) for x in w[::-1][:5]]
    res[f'N{N}'] = row
    json.dump(res, open(OUT, 'w'), indent=1)
    print('ROW', json.dumps(row), flush=True)
    np.savez(os.path.join(ROOT, 's', 'a', f'hstar_N{N}.npz'), h=h, Th=Th, s=s,
             ev_top=w[::-1][:20], dt=dt, alpha=alpha)
print('DONE')
