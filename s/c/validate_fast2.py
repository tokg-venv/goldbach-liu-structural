
import sys, os, time, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "c"))
print("importing", flush=True)
import numpy as np
import ll_core as LC, ncore as NC, fastcore as FC
print("imported", flush=True)
N = 2986; alpha = 1.0/math.log(N); beta = 0.125; T=10.0; dt=0.1
ts = np.arange(-T, T+1e-9, dt)
s = np.concatenate([alpha+1j*ts, beta+1j*ts])
W = s[:,None] + s.conj()[None,:]
uw, inv = np.unique(np.round(W.real,9)+1j*np.round(W.imag,9), return_inverse=True)
print("uw:", len(uw), flush=True)
sub = uw[::30]
print("subset:", len(sub), flush=True)
t0=time.time(); Dfast = FC.D_N_grid_fast(sub, N); t1=time.time()
print("D_N_grid_fast(%d): %.3fs" % (len(sub), t1-t0), flush=True)
t0=time.time(); Dslow = LC.D_N_grid(sub, N); t1=time.time()
print("ll_core.D_N_grid(%d): %.2fs" % (len(sub), t1-t0), flush=True)
rr = np.abs(Dfast-Dslow)/np.maximum(np.abs(Dslow), 1e-300)
print("D relerr: max %.2e med %.2e" % (rr.max(), np.median(rr)), flush=True)
t0=time.time(); D2,PN2,Z2 = FC.pieces_fast(uw, N); t1=time.time()
print("pieces_fast(all %d): %.3fs" % (len(uw), t1-t0), flush=True)
