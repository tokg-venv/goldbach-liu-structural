
"""s/a/hstar_build2.py -- h_* norm lower bound, paper normalization alpha=alpha_N, with the
p=2 double-subtraction bug FIXED, plus the logPN second-tail parameter fixed (atk/c 4).

Fix (lead/s-b): ncore._pieces uses Dfull = LC.D_N_grid(w, None) which ALREADY removes every
p=2 local term; it then loops q in odd_primes_of(N) (which includes 2 for even N) and removes
p=2 a second time.  Corrected _pieces below skips q=2 in the D loop (Dfull already excludes 2),
so D = full_D - sum_{q|N, q>2} q-local terms  = D_N(w) with (n,N)=1.  P_N removal q>2 unchanged.
Second fix: P_N tail second order uses scale 1+2w (not 2w), cf atk/c/report.md 4.

Usage: ./.venv/bin/python s/a/hstar_build2.py N1 N2 ...
Writes s/a/hstar_big2.json incrementally (+ hstar2_N*.npz).
"""
import sys, os, json, math, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'r', 'n'))
import ll_core as LC
import ncore as NC

# ---------------- corrected _pieces (p=2 fix + P_N tail fix) ---------------
def _pieces_fixed(w, N):
    key = NC._cache_key(w)
    if key not in NC._CACHE:
        p = LC._PR_XP_o.astype(float); X = float(LC._XP)
        tot = np.zeros(len(w), dtype=np.complex128); step = 512
        for i0 in range(0, len(w), step):
            wc = w[i0:i0 + step]; acc = np.zeros(len(wc), dtype=np.complex128)
            for j0 in range(0, len(p), 1024):
                pp = p[j0:j0 + 1024]
                acc += np.log1p(pp[None, :] ** (-wc[:, None]) / (pp[None, :] - 2.0)).sum(axis=1)
            tot[i0:i0 + step] = acc
        def tail(wc, V=40.0, npts=2000):
            v = np.linspace(0.0, V, npts)[None, :]
            f = np.exp(-wc[:, None] * v) / (math.log(X) + v)
            return X ** (-wc) * np.trapezoid(f, v, axis=1)
        lPN_all = tot + tail(w) - 0.5 * tail(1.0 + 2.0 * w)      # <-- fixed 2w -> 1+2w
        Dfull = LC.D_N_grid(w, None)                             # excludes p=2 already
        Zv = NC.hurwitz_z_zd(w, np.array([1.0]))[0][0, :]
        NC._CACHE[key] = dict(lPN_all=lPN_all, Dfull=Dfull, Zv=Zv)
    c = NC._CACHE[key]
    D = c['Dfull'].copy(); lPN = c['lPN_all'].copy()
    for q in NC.odd_primes_of(N):
        if q == 2:            # <-- FIX: p=2 already removed inside Dfull
            continue
        qf = float(q); r = qf ** (-(1.0 + w))
        D -= math.log(qf) ** 2 * r / (1.0 - r)
        lPN -= np.log1p(qf ** (-w) / (qf - 2.0))
    return D, np.exp(lPN), c['Zv']

NC._pieces = _pieces_fixed

Ns = [int(x) for x in sys.argv[1:]] or [2986]
OUT = os.path.join(ROOT, 's', 'a', 'hstar_big2.json')
res = json.load(open(OUT)) if os.path.exists(OUT) else {}

for N in Ns:
    alpha = 1.0 / math.log(N); beta = 0.125; T = 10.0
    dt = float(os.environ.get('HSTAR_DT', alpha / 2.0))
    t0 = time.time()
    p = N // 2
    mode = 'fft2p' if (N % 2 == 0 and N // 2 > 2 and bool(LC.primes_upto(p)[-1] == p)) else 'direct'
    d = NC.build_M(N, alpha=alpha, beta=beta, T=T, dt=dt, gmode=mode, verbose=True, return_parts=True)
    M, s, g, P, D, K = d['M'], d['s'], d['g'], d['P'], d['D'], d['K']
    n, nch = len(s), g.shape[1]
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    h = (g / (1.0 + s)[:, None]) @ np.ones(nch, dtype=complex)
    nh2 = float(np.vdot(h, h).real)
    Th = M @ h
    nTh2 = float(np.vdot(Th, Th).real)
    Po = dt * P / den; Do = dt * D / den; Ko = dt * K / den
    qP = float(np.vdot(h, Po @ h).real) / nh2
    qD = float(np.vdot(h, Do @ h).real) / nh2
    qK = float(np.vdot(h, Ko @ h).real) / nh2
    ev = np.linalg.eigvalsh(M)
    w2, U = np.linalg.eigh(M); v = U[:, -1]
    row = dict(N=N, p=p, mode=mode, alpha=alpha, beta=beta, T=T, dt=dt, n=n, nch=nch,
               S=float(LC.S_ser(N)), delta=float(NC.delta_N(N)),
               h_loglog=math.log(math.log(N)),
               thr_S=float(LC.S_ser(N) / (2 * math.log(math.log(N)))),
               normT=float(np.abs(ev).max()), ev_top=[float(x) for x in ev[::-1][:5]],
               norm_h2=nh2, norm_Th2=nTh2, ratio=float(math.sqrt(nTh2 / nh2)),
               R=float(np.vdot(h, Th).real) / nh2,
               qP=qP, qD=qD, qK=qK, qP_DK=qP - qD - qK,
               n_Ph2=float(np.vdot(Po @ h, Po @ h).real),
               n_Dh2=float(np.vdot(Do @ h, Do @ h).real),
               n_Kh2=float(np.vdot(Ko @ h, Ko @ h).real),
               overlap_top=float(abs(np.vdot(v, h))**2 / (float(np.vdot(v, v).real) * nh2)),
               herm=d['herm'], secs=time.time() - t0)
    res[f'N{N}'] = row
    json.dump(res, open(OUT, 'w'), indent=1)
    print('ROW', json.dumps(row), flush=True)
    np.savez(os.path.join(ROOT, 's', 'a', f'hstar2_N{N}.npz'), h=h, Th=Th, s=s,
             ev_top=ev[::-1][:20], dt=dt, alpha=alpha)
print('DONE')