"""advC/arpack.py -- independent spectral-norm algorithm check (Lanczos/ARPACK vs dense QL).

For each saved operator matrix M (Hermitian): compute
  * dense  : max |eigvalsh(M)|
  * ARPACK : scipy.sparse.linalg.eigsh(M, k=8, which='LM')  (Lanczos)
  * power  : 200 iterations of x <- Mx/||Mx|| (crude, but independent)
and report agreement.
"""
import sys, os, json, glob
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
import numpy as np
from scipy.sparse.linalg import eigsh

OUT = os.path.join(ROOT, "advC", "data")
res = []
for mf in sorted(glob.glob(os.path.join(OUT, "M_N14002_T*.npz"))):
    z = np.load(mf)
    M = z["M"]; ts = z["ts"]
    T = float(ts[-1]); dt = float(ts[1] - ts[0])
    dense = float(np.abs(np.linalg.eigvalsh(M)).max())
    k = 8 if M.shape[0] > 16 else M.shape[0] - 1
    ev = eigsh(M, k=k, which="LM", return_eigenvectors=False, tol=1e-12, maxiter=100000)
    arp = float(np.abs(ev).max())
    x = np.random.RandomState(0).randn(M.shape[0]) + 0j
    x /= np.linalg.norm(x)
    lam = 0.0
    for _ in range(300):
        y = M @ x
        lam = float(np.vdot(x, y).real)
        ny = np.linalg.norm(y)
        if ny == 0:
            break
        x = y / ny
    out = dict(file=os.path.basename(mf), T=T, dt=dt, n=M.shape[0],
               norm_dense=dense, norm_arpack=arp, norm_power=abs(lam),
               rel_arpack=abs(arp - dense) / dense, rel_power=abs(abs(lam) - dense) / dense,
               top_eigs_dense=sorted([float(x) for x in ev], key=abs, reverse=True)[:8].__str__())
    print(json.dumps(out, indent=1), flush=True)
    res.append(out)
with open(os.path.join(OUT, "arpack.json"), "w") as f:
    json.dump(res, f, indent=1, ensure_ascii=False)
print("saved advC/data/arpack.json")
