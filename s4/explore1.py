
"""s4/explore1.py -- top eigenvector of T_N in the h9 frequency representation Psi = B^H M B.
Loads h9 validated kernels (D_N via LC.D_N_grid direct N). Prints profile diagnostics.
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np

NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data")
os.makedirs(OUT, exist_ok=True)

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

res = {}
for N in NS:
    d = load(N)
    ts = d['ts']; nt = len(ts); dt = 0.1
    alpha = float(d['alpha']); beta = float(d['beta']); den = d['den']
    X0 = math.log(N/2.0); logN = math.log(N)
    B, xi = basis(ts, alpha, beta)
    M = dt*d['E']/den; Mh = 0.5*(M + M.conj().T)
    evM = np.linalg.eigvalsh(Mh)
    ia = int(np.argmax(np.abs(evM))); nrmM = float(abs(evM[ia]))
    Psi = B.conj().T @ Mh @ B
    Psi = 0.5*(Psi + Psi.conj().T)
    w, V = np.linalg.eigh(Psi)
    order = np.argsort(np.abs(w))[::-1]
    lam = w[order]; V = V[:, order]
    v = V[:, 0]
    nrmPsi = float(abs(lam[0]))
    # check eigenvector of Mh and its B-projection
    x = V[:, 0]  # placeholder
    wM, VM = np.linalg.eigh(Mh)
    it = int(np.argmax(np.abs(wM)))
    xM = VM[:, it]
    coeff = B.conj().T @ xM
    res_proj = float(np.linalg.norm(xM - B@coeff)/np.linalg.norm(xM))
    # also check Bv is eigvec of Mh
    res_Bv = float(np.linalg.norm(Mh@(B@v) - lam[0]*(B@v))/np.linalg.norm(Mh@(B@v)))
    rho = np.abs(v)**2; rho = rho/rho.sum()
    # symmetry
    amap = {}
    for k in range(nt):
        kp = int(np.argmin(np.abs(xi + xi[k])))
        if abs(xi[kp]+xi[k]) < 1e-9: amap[k] = kp
    sym_err = max(abs(rho[k]-rho[amap[k]]) for k in amap)
    # moments over signed xi and |xi|
    mabs = float((rho*np.abs(xi)).sum())
    m2 = float((rho*xi**2).sum()); rms = math.sqrt(m2)
    # low/high band mass
    lowmass = float(rho[np.abs(xi) < X0].sum())
    # peak of |v|^2 (single mode) and smoothed 3-point
    pk = int(np.argmax(rho))
    sm = np.convolve(rho, np.ones(5)/5, mode='same')
    pks = int(np.argmax(sm))
    # bins of |xi|
    edges = np.array([0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,20,32.0])
    ix = np.clip(np.digitize(np.abs(xi), edges)-1, 0, len(edges)-2)
    bprof = [round(float(rho[ix==b].sum()), 4) for b in range(len(edges)-1)]
    # print mode table |xi|<=16
    tab = [(round(float(xi[k]),3), round(float(rho[k]),5)) for k in range(nt) if abs(xi[k]) <= 16.0]
    res[N] = dict(N=N, logN=logN, X0=X0, dxi=float(xi[1]-xi[0]), nrmM=nrmM,
                  nrmPsi=nrmPsi, lam=lam[:8].tolist(), res_proj=res_proj, res_Bv=res_Bv,
                  sym_err=float(sym_err), mabs=mabs, rms=rms, lowmass=lowmass,
                  peak_xi=float(xi[pk]), peak_rho=float(rho[pk]),
                  peak5_xi=float(xi[pks]), bins=edges.tolist(), bprof=bprof,
                  tab=tab)
    print("N=%d logN=%.4f X0=%.3f ||T||=%.6f ||Psi||=%.6f lam1=%.6f lam2=%.6f |lam2/lam1|=%.4f"%(
        N, logN, X0, nrmM, nrmPsi, lam[0], lam[1], abs(lam[1]/lam[0])))
    print("   res_proj(B-proj of M topvec)=%.2e  res_Bv(M Bv - lam Bv)=%.2e sym_err=%.1e"%(res_proj, res_Bv, sym_err))
    print("   mass |xi|<X0: %.4f   <|xi|>=%.3f rms=%.3f  peak_xi=%.3f peak5=%.3f"%(lowmass, mabs, rms, xi[pk], xi[pks]))
    print("   |xi| bins %s : %s"%(str(edges[:-1]), bprof))
    print("   spectrum top8: %s"%np.array2string(lam[:8], precision=4))
    np.savez(os.path.join(OUT, "prof_N%d.npz"%N), xi=xi, v=v, lam=lam, rho=rho, edges=edges, bprof=np.array(bprof))
    json.dump(res, open(os.path.join(OUT, "explore1.json"), "w"), indent=1, default=float)
print("\nsaved", os.path.join(OUT, "explore1.json"))
