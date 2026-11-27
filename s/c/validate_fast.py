
import sys, os, time, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "c"))
import numpy as np
import ll_core as LC, ncore as NC, fastcore as FC
import mpmath as mp
mp.mp.dps = 25

N = 2986; alpha = 1.0/math.log(N); beta = 0.125; T=10.0; dt=0.1
ts = np.arange(-T, T+1e-9, dt)
s = np.concatenate([alpha+1j*ts, beta+1j*ts])
W = s[:,None] + s.conj()[None,:]
uw, inv = np.unique(np.round(W.real,9)+1j*np.round(W.imag,9), return_inverse=True)
print("uw:", len(uw))
t0=time.time(); Dfast = FC.D_N_grid_fast(uw, N); t1=time.time()
print("D_N_grid_fast: %.3fs" % (t1-t0))
t0=time.time(); Dslow = LC.D_N_grid(uw, N); t1=time.time()
print("ll_core.D_N_grid: %.2fs" % (t1-t0))
rel = np.abs(Dfast-Dslow)/np.maximum(np.abs(Dslow), 1e-300)
print("D rel err: max %.2e  median %.2e" % (rel.max(), np.median(rel)))
# spot-check Psi vs mpmath at a few points
idx = np.linspace(0, len(uw)-1, 8).astype(int)
for i in idx:
    wq = uw[i]; u = 1.0+wq
    z = mp.zeta(mp.mpc(u)); z1 = mp.zeta(mp.mpc(u), derivative=1); z2 = mp.zeta(mp.mpc(u), derivative=2)
    ps = complex(z2/z - (z1/z)**2)
    print("  w=%9.4f%+8.3fi  Psi diff %.1e" % (wq.real, wq.imag, abs(FC.Psi_vec(np.array([u]))[0]-ps)))
t0=time.time(); D2,PN2,Z2 = FC.pieces_fast(uw, N); t1=time.time()
print("pieces_fast: %.3fs" % (t1-t0))
# compare with ncore._pieces
t0=time.time(); Dn,PNn,Zn = NC._pieces(uw, N); t1=time.time()
print("ncore._pieces: %.2fs" % (t1-t0))
for name,a,b in [("D",D2,Dn),("PN",PN2,PNn),("zeta",Z2,Zn)]:
    rr = np.abs(a-b)/np.maximum(np.abs(b),1e-300)
    print("  %s relerr max %.2e med %.2e" % (name, rr.max(), np.median(rr)))
