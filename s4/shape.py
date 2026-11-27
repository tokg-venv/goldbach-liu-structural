
"""s4/shape.py -- signed frequency profile of top eigenvectors; ASCII views; save v1,v2, Psi."""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np

NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data")

def load(N, dt=0.1, T=10.0):
    z = np.load(os.path.join(ROOT, "h9", "data", "kern_N%d_dt%g_T%g.npz" % (N, dt, T)))
    return {k: z[k] for k in z.files}

def basis(ts, alpha, beta):
    nt = len(ts); L = nt*(ts[1]-ts[0]); k = np.arange(nt)
    xi = np.where(k <= (nt-1)//2, 2*np.pi*k/L, 2*np.pi*(k-nt)/L)
    Ea = np.exp(alpha*xi); Eb = np.exp(beta*xi)
    nrm = np.sqrt(nt*(Ea**2 + Eb**2))
    ph = np.exp(1j*np.outer(xi, ts))
    B = np.zeros((2*nt, nt), dtype=complex)
    B[:nt, :] = (ph*Ea[:, None]).T/nrm[None, :]
    B[nt:, :] = (ph*Eb[:, None]).T/nrm[None, :]
    return B, xi

def spark(vals, chars=" .:-=+*#%@"):
    m = np.max(vals) if np.max(vals) > 0 else 1.0
    out = ""
    for v in vals:
        i = int(round((len(chars)-1)*v/m))
        out += chars[max(0, min(len(chars)-1, i))]
    return out

store = {}
for N in NS:
    d = load(N); ts = d['ts']; nt = len(ts); dt = 0.1
    alpha = float(d['alpha']); beta = float(d['beta']); den = d['den']
    X0 = math.log(N/2.0); logN = math.log(N)
    B, xi = basis(ts, alpha, beta)
    M = dt*d['E']/den; Mh = 0.5*(M + M.conj().T)
    Psi = B.conj().T @ Mh @ B; Psi = 0.5*(Psi + Psi.conj().T)
    w, V = np.linalg.eigh(Psi)
    order = np.argsort(np.abs(w))[::-1]
    lam = w[order]; V = V[:, order]
    v1 = V[:, 0]; v2 = V[:, 1]
    r1 = np.abs(v1)**2; r1 /= r1.sum()
    r2 = np.abs(v2)**2; r2 /= r2.sum()
    rs = r1 + r2; rs /= rs.sum()
    store[N] = dict(xi=xi, v1=v1, v2=v2, lam=lam, Psi=Psi, r1=r1, r2=r2, rs=rs)
    np.savez(os.path.join(OUT, "eig_N%d.npz" % N), xi=xi, v1=v1, v2=v2, lam=lam, Psi=Psi)
    # signed table |xi|<=16
    idx = np.where(np.abs(xi) <= 16.0)[0]
    sel = idx[np.argsort(xi[idx])]
    print("\n==== N=%d logN=%.3f X0=%.3f lam1=%.5f lam2=%.5f lam3=%.5f" % (N, logN, X0, lam[0], lam[1], lam[2]))
    print("  signed xi:", " ".join("%6.2f" % xi[k] for k in sel))
    print("  rho(v1)  :", " ".join("%6.4f" % r1[k] for k in sel))
    print("  spark v1 :", spark(np.array([r1[k] for k in sel])))
    print("  spark v2 :", spark(np.array([r2[k] for k in sel])))
    print("  spark v1+2:", spark(np.array([rs[k] for k in sel])))
    # asymmetry measure on all modes and on high band
    amap = {}
    for k in range(nt):
        kp = int(np.argmin(np.abs(xi + xi[k])))
        if abs(xi[kp]+xi[k]) < 1e-9: amap[k] = kp
    A = np.array([[k, amap[k]] for k in amap])
    asym = float(np.abs(r1[A[:,0]]-r1[A[:,1]]).sum()/2)  # total variation between rho(xi) and rho(-xi)
    # u-space blind region: xi<0 corresponds to u>1 (blind); paper: top eigvec 43-63% mass in u>2-c i.e. xi<log(1/(2-c))
    # reproduce: mass in u>2-c  <=>  log u > log(2-c) <=> xi < -log(2-c); c in (0,1/2] -> 2-c in [1.5,2)
    print("  asym TV(rho(xi),rho(-xi)) = %.3f ; mass at xi<0: %.3f ; mass |xi|>16: %.3f" % (
        asym, float(r1[xi<0].sum()), float(r1[np.abs(xi)>16].sum())))
    # compare v1 vs v2 overlap in the near-degenerate case
    print("  |lam2/lam1|=%.4f |lam3/lam1|=%.4f  L1(v1,v2)=%.3f" % (abs(lam[1]/lam[0]), abs(lam[2]/lam[0]),
          float(np.abs(r1-r2).sum())))

np.savez(os.path.join(OUT, "all_eig.npz"), Ns=np.array(NS),
         **{("xi_%d"%N): store[N]['xi'] for N in NS},
         **{("r1_%d"%N): store[N]['r1'] for N in NS},
         **{("r2_%d"%N): store[N]['r2'] for N in NS})
print("\nsaved eig_N*.npz")
