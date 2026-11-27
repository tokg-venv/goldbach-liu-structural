"""s/b/build_one.py N [pipeline] [alpha] [T] [dt] -- build T_N, all single-character residual norms.

Saves s/b/data/N{N}_{tag}.json (full per-chi table) and N{N}_{tag}.npz (M, F, nrmA).
"""
import sys, os, json, math, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 's', 'b'))
import sb_core as S
import ll_core as LC

OUT = os.path.join(ROOT, 's', 'b', 'data')
os.makedirs(OUT, exist_ok=True)

N = int(sys.argv[1])
pipeline = sys.argv[2] if len(sys.argv) > 2 else 'A'
alpha = float(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3] != 'auto' else None
T = float(sys.argv[4]) if len(sys.argv) > 4 else 10.0
dt = float(sys.argv[5]) if len(sys.argv) > 5 else 0.1
m = N // 2
def isprime(m):
    if m < 2: return False
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return True
gmode = 'fft' if (N % 4 == 2 and isprime(m)) else 'direct'
if len(sys.argv) > 6 and sys.argv[6] != 'auto':
    gmode = sys.argv[6]
a_str = f"a{alpha:.6f}" if alpha is not None else "aN"
tag = f"{a_str}_T{T:g}_dt{dt:g}_p{pipeline}_{gmode}"
print(f"[{N}] pipeline={pipeline} gmode={gmode} alpha={alpha if alpha else 1/math.log(N):.6f} T={T} dt={dt}", flush=True)
t0 = time.time()
d = S.build_M(N, alpha=alpha, T=T, dt=dt, gmode=gmode, pipeline=pipeline, verbose=True)
ratios, F = S.single_char_ratios(d)
# component norms, vectorised (columns of F are T a_chi)
s = d['s']; den = (1.0 + s)[:, None]; dtv = d['dt']
A = d['A']
P, D, K = d['parts']['P'], d['parts']['D'], d['parts']['K']
PA = dtv * (P @ A) / den
DA = dtv * (D @ A) / den
KA = dtv * (K @ A) / den
nPA = np.linalg.norm(PA, axis=0); nDA = np.linalg.norm(DA, axis=0); nKA = np.linalg.norm(KA, axis=0)
nA = np.linalg.norm(A, axis=0)
quad = np.array([float(np.vdot(A[:, j], F[:, j]).real / np.vdot(A[:, j], A[:, j]).real) for j in range(A.shape[1])])
ev = np.linalg.eigvalsh(d['M'])
normT = float(np.abs(ev).max())
order = np.argsort(ratios)[::-1]
res = dict(N=N, p=m, nch=int(A.shape[1]), n=int(d['n']), alpha=d['alpha'], beta=d['beta'], T=T, dt=dt,
           gmode=gmode, pipeline=pipeline, SN=d['SN'], herm=d['herm'], normT=normT,
           secs=time.time() - t0,
           ratios=ratios.tolist(), quad=quad.tolist(),
           nPA=nPA.tolist(), nDA=nDA.tolist(), nKA=nKA.tolist(), nA=nA.tolist(),
           top=[(int(j), float(ratios[j])) for j in order[:8]],
           stats=dict(rmin=float(ratios.min()), rmax=float(ratios.max()),
                      rmean=float(ratios.mean()), rmedian=float(np.median(ratios)),
                      qmin=float(quad.min()), qmax=float(quad.max()), qmean=float(quad.mean())))
json.dump(res, open(os.path.join(OUT, f'N{N}_{tag}.json'), 'w'))
np.savez_compressed(os.path.join(OUT, f'N{N}_{tag}.npz'), M=d['M'], F=F, nrmA=nA)
print(f"[{N}] DONE {tag}: ||T||={normT:.6f} ratio min={ratios.min():.4f} max={ratios.max():.4f} "
      f"mean={ratios.mean():.4f} | top={res['top'][:3]} | {time.time()-t0:.0f}s", flush=True)
