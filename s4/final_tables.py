
"""s4/final_tables.py -- tables for the report: tau-envelope, spectral shape, six-point baseline."""
import sys, os, math, json, itertools
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data")
def gauss_smooth(x, r, sig):
    w = np.exp(-0.5*((x[None, :]-x[:, None])/sig)**2); w /= w.sum(1, keepdims=True)
    return w @ r
env = {}
lam = {}
for N in NS:
    e = np.load(os.path.join(OUT, "eig_N%d.npz"%N))
    xi = e['xi']; v = e['v1']; lam[N] = e['lam']
    y = -xi; o = np.argsort(y); y=y[o]; r=np.abs(v)**2; r=r/r.sum(); r=r[o]; m=y>0
    yy=y[m]; rr=r[m]; rr=rr/rr.sum()
    ee = gauss_smooth(yy, rr, 1.5); ee/=ee.sum()
    env[N] = (yy - math.log(N), ee)
print("===== tau-envelope table (tau = log n - log N; bins of 0.5; Gaussian sigma_y=1.5) =====")
tb = np.arange(-6.0, 6.01, 0.5)
print("tau    " + "".join("%8.1f"%x for x in tb[:-1]))
table = {}
for N in NS:
    u, e = env[N]
    vals = []
    for k in range(len(tb)-1):
        msk = (u>=tb[k])&(u<tb[k+1])
        vals.append(float(e[msk].sum()))
    vals = np.array(vals); vals = vals/vals.sum()
    table[N] = vals.tolist()
    print("N=%5d "%N + "".join("%8.3f"%x for x in vals))
# mean and spread
Mm = np.array([table[N] for N in NS])
print("mean   " + "".join("%8.3f"%x for x in Mm.mean(0)))
print("std    " + "".join("%8.3f"%x for x in Mm.std(0)))
json.dump({"tb":tb.tolist(), "table":table}, open(os.path.join(OUT,"tau_env.json"),"w"), indent=1)

print("\n===== spectral shape: sorted |lam|/lam1, quantiles =====")
qq = np.arange(0.05, 1.0, 0.05)
print("q      " + "".join("%7.2f"%q for q in qq))
for N in NS:
    a = np.sort(np.abs(lam[N]))[::-1]; a = a/a[0]
    v = np.quantile(a, qq)
    print("N=%5d "%N + "".join("%7.4f"%x for x in v))
# distances on top-k only
print("\nW1 (mean |diff| of sorted normalised |lam|) restricted to first k eigenvalues:")
w1k = {}
for k in [5,10,20,50,100,201]:
    ds = []
    for i,j in itertools.combinations(range(6),2):
        N,M=NS[i],NS[j]
        A = np.sort(np.abs(lam[N])/np.abs(lam[N][0]))[::-1][:k]
        Bm= np.sort(np.abs(lam[M])/np.abs(lam[M][0]))[::-1][:k]
        ds.append(float(np.mean(np.abs(A-Bm))))
    w1k[k]=float(np.mean(ds))
    print("  top-%3d: mean W1 = %.4f  (max %.4f)"%(k, np.mean(ds), np.max(ds)))
json.dump(w1k, open(os.path.join(OUT,"spec_w1k.json"),"w"), indent=1)

print("\n===== six-point baseline (from h9 kernels) =====")
print("  N      ||T_N||    delta_N     cbar    lam2/lam1   lam1/||Psi||")
for N in NS:
    e = np.load(os.path.join(OUT,"eig_N%d.npz"%N))
    z = np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt0.1_T10.npz"%N))
    a = np.sort(np.abs(e['lam']))[::-1]
    print("  %5d  %.6f  %.6f  %.4f   %.4f"%(N, a[0], float(z['delta']), a[0]/float(z['delta']), a[1]/a[0]))
