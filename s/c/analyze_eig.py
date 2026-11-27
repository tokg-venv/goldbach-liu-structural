
import sys, os, time, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "c"))
import numpy as np
import ncore as NC

N = 2986; alpha = 1.0/math.log(N); beta=0.125; T=10.0; dt=0.1
t0=time.time()
d = NC.build_M(N, alpha, beta=beta, T=T, dt=dt, verbose=True)
ev = np.linalg.eigvalsh(d["M"])
print("build %.1fs  ||T||=%.6f  top ev:" % (time.time()-t0, abs(ev).max()), np.sort(np.abs(ev))[::-1][:8], flush=True)
n = d["n"]; nt = d["nt"]; ts = d["ts"]
h = d["M"]/dt    # plain quadratic form: sum_ij conj(x_i) h_ij x_j / sum |x|^2
H = 0.5*(h + h.conj().T)
w, V = np.linalg.eigh(H)
order = np.argsort(np.abs(w))[::-1]
for k in order[:6]:
    v = V[:,k]
    prof = np.abs(v)**2
    pa = prof[:nt]; pb = prof[nt:]
    def frac(tc):
        m = np.abs(ts)<=tc
        return (pa[m].sum()+pb[m].sum())/prof.sum()
    print("ev %+.5f  frac|t|<=0.5,1,2,3,5: %s  massA/massB=%.2f  maxabspos|t|: A %.2f B %.2f" % (
        w[k], ["%.3f"%frac(tc) for tc in [0.5,1,2,3,5]], pa.sum()/pb.sum(),
        ts[np.argmax(pa)], ts[np.argmax(pb)]), flush=True)
# explicit smooth test functions
print("\n-- explicit Gaussian test functions h=A contour: exp(-(t/tau)^2) --", flush=True)
for tau in [0.3,0.5,0.7,1.0,1.5,2.0,3.0,5.0]:
    for each in ["both","alpha_only"]:
        x = np.exp(-(ts/tau)**2).astype(np.complex128)
        v = np.concatenate([x, x if each=="both" else 0*x])
        q = float(np.real(np.conj(v) @ H @ v)/float(np.conj(v) @ v))
        print("  tau=%.1f %-10s R=%.5f" % (tau, each, q), flush=True)
# windowed restriction of top eigenvector: keep |t|<=tc on both contours, renormalise
print("\n-- top eigenvector windowed --")
v0 = V[:, order[0]]
for tc in [0.4,0.8,1.2,2.0,3.0,5.0,10.0]:
    m = np.concatenate([np.abs(ts)<=tc, np.abs(ts)<=tc])
    v = v0*m
    if not v.any(): continue
    q = float(np.real(np.conj(v) @ H @ v)/float(np.conj(v) @ v))
    print("  tc=%.1f  weight kept %.3f  R=%.5f" % (tc, (np.abs(v0[m])**2).sum()/(np.abs(v0)**2).sum(), q), flush=True)
# restricted-submatrix top eigenvalue in |t|<=tc
print("\n-- top eigenvalue of submatrix |t|<=tc --")
for tc in [0.4,0.8,1.2,2.0,3.0,5.0]:
    m = np.concatenate([np.abs(ts)<=tc, np.abs(ts)<=tc])
    sub = H[np.ix_(m,m)]
    e = np.linalg.eigvalsh(sub)
    print("  tc=%.1f  dim=%3d  top=%.5f" % (tc, m.sum(), np.abs(e).max()), flush=True)
