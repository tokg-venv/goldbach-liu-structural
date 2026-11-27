
import sys, os, time, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "c"))
import numpy as np
import ll_core as LC, ncore as NC, fastcore as FC

# ---- validate corrected D against LC.D_N_grid(w, N) (correct once-only p=2 subtraction)
N = 2986; alpha = 1.0/math.log(N); T=10.0; dt=0.1
ts = np.arange(-T, T+1e-9, dt)
s = np.concatenate([alpha+1j*ts, 0.125+1j*ts])
W = s[:,None] + s.conj()[None,:]
uw, inv = np.unique(np.round(W.real,9)+1j*np.round(W.imag,9), return_inverse=True)
sub = uw[::40]
Dref = LC.D_N_grid(sub, N)          # correct definition (p=2 removed once, p|N removed)
Dmine = FC.D_N_grid_fast(sub, None)
for q in NC.odd_primes_of(N):
    if int(q)==2: continue
    qf=float(q); r=qf**(-(1.0+sub)); Dmine -= math.log(qf)**2*r/(1.0-r)
print("corrected D relerr: max %.2e med %.2e" % (np.abs(Dmine-Dref).max()/np.abs(Dref).max(),
      np.median(np.abs(Dmine-Dref)/np.abs(Dref))), flush=True)

# ---- full build at N=2986 dt=0.1, compare with s-b 0.621
d = FC.build_fast(N, alpha, beta=0.125, T=T, dt=dt, verbose=True)
ev = np.linalg.eigvalsh(d["M"]); print("N=2986 corrected ||T|| = %.5f   (s-b: 0.621)" % np.abs(ev).max(), flush=True)
H = 0.5*((d["M"]/dt)+(d["M"]/dt).conj().T)
nt = d["nt"]; ts = d["ts"]
w, V = np.linalg.eigh(H); order = np.argsort(np.abs(w))[::-1]
print("top ev:", np.round(np.abs(w[order[:8]]),4), flush=True)
for k in order[:5]:
    v=V[:,k]; prof=np.abs(v)**2; pa=prof[:nt]; pb=prof[nt:]
    fr=lambda tc: float((pa[np.abs(ts)<=tc].sum()+pb[np.abs(ts)<=tc].sum())/prof.sum())
    print("ev %+.4f frac|t|<=0.5,1,2,3,5: %s massA/B=%.2f" % (w[k], ["%.3f"%fr(t) for t in [0.5,1,2,3,5]], pa.sum()/pb.sum()), flush=True)
print("\n-- explicit Gaussian test functions (corrected T) --", flush=True)
best=[]
for tau in [0.2,0.3,0.5,0.7,1.0,1.5,2.0,3.0,5.0]:
    x=np.exp(-(ts/tau)**2).astype(np.complex128)
    for each in ["both","Aonly"]:
        v=np.concatenate([x, x if each=="both" else 0*x])
        q=float(np.real(np.conj(v)@H@v)/float(np.conj(v)@v))
        print("  tau=%.1f %-6s R=%+.5f" % (tau,each,q), flush=True); best.append((q,tau,each))
print("  best:", max(best), flush=True)
print("\n-- top eigenvector windowed --", flush=True)
v0=V[:,order[0]]
for tc in [0.4,0.8,1.2,2.0,3.0,5.0,10.0]:
    m=np.concatenate([np.abs(ts)<=tc,np.abs(ts)<=tc]); v=v0*m
    q=float(np.real(np.conj(v)@H@v)/float(np.conj(v)@v))
    print("  tc=%.1f kept=%.3f R=%+.5f" % (tc, float((np.abs(v0[m])**2).sum()/(np.abs(v0)**2).sum()), q), flush=True)
print("\n-- top eigenvalue of submatrix |t|<=tc --", flush=True)
for tc in [0.4,0.8,1.2,2.0,3.0,5.0]:
    m=np.concatenate([np.abs(ts)<=tc,np.abs(ts)<=tc]); e=np.linalg.eigvalsh(H[np.ix_(m,m)])
    print("  tc=%.1f dim=%3d top=%.5f" % (tc,int(m.sum()),float(np.abs(e).max())), flush=True)
np.save("s/c/eigvec_N2986.npy", np.vstack([V[:,order[0]].real, V[:,order[0]].imag]))
print("saved eigvec", flush=True)
