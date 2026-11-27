
import sys, os, time, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "c"))
import numpy as np
import fastcore as FC

N = 2986; alpha = 1.0/math.log(N); beta=0.125; T=10.0; dt=0.1
d = FC.build_fast(N, alpha, beta=beta, T=T, dt=dt, verbose=True)
H = 0.5*((d["M"]/dt) + (d["M"]/dt).conj().T)
w, V = np.linalg.eigh(H)
nt = d["nt"]; ts = d["ts"]
order = np.argsort(np.abs(w))[::-1]
print("top eigenvalues:", np.round(np.abs(w[order[:8]]),5), flush=True)
for k in order[:6]:
    v = V[:,k]; prof = np.abs(v)**2
    pa = prof[:nt]; pb = prof[nt:]
    def frac(tc):
        m = np.abs(ts)<=tc
        return float((pa[m].sum()+pb[m].sum())/prof.sum())
    print("ev %+.5f frac|t|<=0.5,1,2,3,5: %s massA/massB=%.2f" % (w[k], ["%.3f"%frac(tc) for tc in [0.5,1,2,3,5]], pa.sum()/pb.sum()), flush=True)
print("\n-- explicit Gaussian test functions --", flush=True)
for tau in [0.3,0.5,0.7,1.0,1.5,2.0,3.0,5.0]:
    x = np.exp(-(ts/tau)**2).astype(np.complex128)
    for each in ["both","Aonly"]:
        v = np.concatenate([x, x if each=="both" else 0*x])
        q = float(np.real(np.conj(v) @ H @ v)/float(np.conj(v) @ v))
        print("  tau=%.1f %-6s R=%+.5f" % (tau, each, q), flush=True)
print("\n-- top eigenvector windowed (both contours) --", flush=True)
v0 = V[:, order[0]]
for tc in [0.4,0.8,1.2,2.0,3.0,5.0,10.0]:
    m = np.concatenate([np.abs(ts)<=tc, np.abs(ts)<=tc])
    v = v0*m
    q = float(np.real(np.conj(v) @ H @ v)/float(np.conj(v) @ v))
    print("  tc=%.1f kept=%.3f R=%+.5f" % (tc, float((np.abs(v0[m])**2).sum()/(np.abs(v0)**2).sum()), q), flush=True)
print("\n-- top eigenvalue of submatrix |t|<=tc --", flush=True)
for tc in [0.4,0.8,1.2,2.0,3.0,5.0]:
    m = np.concatenate([np.abs(ts)<=tc, np.abs(ts)<=tc])
    e = np.linalg.eigvalsh(H[np.ix_(m,m)])
    print("  tc=%.1f dim=%3d top=%.5f" % (tc, int(m.sum()), float(np.abs(e).max())), flush=True)
# Gaussian-windowed eigenvector: v0 * exp(-(t/2)^2)
print("\n-- eigenvector times Gaussian window --", flush=True)
for tau in [1.0,2.0,3.0,5.0]:
    gw = np.concatenate([np.exp(-(ts/tau)**2), np.exp(-(ts/tau)**2)])
    v = v0*gw
    q = float(np.real(np.conj(v) @ H @ v)/float(np.conj(v) @ v))
    print("  tau=%.1f R=%+.5f" % (tau, q), flush=True)
