
import sys, os, time, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import numpy as np
import ncore as NC
import ll_core as LC

N = 2986
alpha = 1.0/math.log(N); beta = 0.125; T = 10.0; dt = 0.1
ts = np.arange(-T, T+1e-9, dt); nt = len(ts)
s = np.concatenate([alpha + 1j*ts, beta + 1j*ts]); n = len(s)
print("n =", n, "nt =", nt)

t0 = time.time(); g = NC.g_paper_grid(N, s); t1 = time.time()
print("g_paper_grid: %.2fs  shape=%s" % (t1-t0, g.shape))

phiN = float(NC.totient(N))
P = (2.0/phiN)*(g @ g.conj().T); t2 = time.time()
print("P gemm: %.2fs" % (t2-t1))

W = s[:,None] + s.conj()[None,:]
uw, inv = np.unique(np.round(W.real,9)+1j*np.round(W.imag,9), return_inverse=True)
idx = inv.reshape(W.shape)
print("unique w:", len(uw))

t3 = time.time()
p = LC._PR_XP_o.astype(float); X = float(LC._XP)
tot = np.zeros(len(uw), dtype=np.complex128); step = 512
for i0 in range(0, len(uw), step):
    wc = uw[i0:i0+step]; acc = np.zeros(len(wc), dtype=np.complex128)
    for j0 in range(0, len(p), 1024):
        pp = p[j0:j0+1024]
        acc += np.log1p(pp[None,:]**(-wc[:,None])/(pp[None,:]-2.0)).sum(axis=1)
    tot[i0:i0+step] = acc
t4 = time.time(); print("lPN euler sum: %.2fs" % (t4-t3))
def tail(wc, V=40.0, npts=2000):
    v = np.linspace(0.0, V, npts)[None,:]
    f = np.exp(-wc[:,None]*v)/(math.log(X)+v)
    return X**(-wc)*np.trapezoid(f, v, axis=1)
lPN_all = tot + tail(uw) - 0.5*tail(2*uw)
t5 = time.time(); print("lPN total: %.2fs" % (t5-t3))
Dfull = LC.D_N_grid(uw, None)
t6 = time.time(); print("D_N_grid: %.2fs" % (t6-t5))
Zv = NC.hurwitz_z_zd(uw, np.array([1.0]))[0][0,:]
t7 = time.time(); print("zeta: %.2fs" % (t7-t6))
print("_pieces total: %.2fs" % (t7-t3))
