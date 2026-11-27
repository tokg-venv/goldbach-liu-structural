
"""s4/onesided.py -- is the one-sided frequency profile basis-induced? compare B-basis vs plain DFT of the top eigenvector of M."""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data")

def load(N, dt=0.1, T=10.0):
    z = np.load(os.path.join(ROOT, "h9", "data", "kern_N%d_dt%g_T%g.npz" % (N, dt, T)))
    return {k: z[k] for k in z.files}

def xi_grid(nt, dt):
    L = nt*dt; k = np.arange(nt)
    return np.where(k <= (nt-1)//2, 2*np.pi*k/L, 2*np.pi*(k-nt)/L)

def dfc(x, ts, xi):
    # plain DFT coefficients c(xi) = sum_j x_j e^{-i xi t_j}
    return np.exp(-1j*np.outer(ts, xi)).T @ x

res = {}
for N in NS:
    d = load(N); ts = d['ts']; nt = len(ts); dt = 0.1
    alpha = float(d['alpha']); beta = float(d['beta']); den = d['den']
    xi = xi_grid(nt, dt)
    M = dt*d['E']/den; Mh = 0.5*(M + M.conj().T)
    wM, VM = np.linalg.eigh(Mh)
    it = int(np.argmax(np.abs(wM)))
    x = VM[:, it]
    x1 = x[:nt]; x2 = x[nt:]
    F1 = dfc(x1, ts, xi); F2 = dfc(x2, ts, xi)
    # B-basis coefficients
    Ea = np.exp(alpha*xi); Eb = np.exp(beta*xi)
    nrm = np.sqrt(nt*(Ea**2+Eb**2))
    c = (Ea*F1 + Eb*F2)/nrm
    r_f1 = np.abs(F1)**2; r_f1/=r_f1.sum()
    r_f2 = np.abs(F2)**2; r_f2/=r_f2.sum()
    r_c = np.abs(c)**2; r_c/=r_c.sum()
    # one-sidedness measures: mass at xi<0 and TV
    def ones(r):
        return float(r[xi<0].sum())
    # "two-sidedness" after taking absolute: correlation between r(xi) and r(-xi)
    def corr_sym(r):
        amap = {}
        for k in range(nt):
            kp = int(np.argmin(np.abs(xi + xi[k])))
            if abs(xi[kp]+xi[k])<1e-9: amap[k]=kp
        a = np.array([r[k] for k in amap]); b = np.array([r[amap[k]] for k in amap])
        return float(np.corrcoef(a,b)[0,1])
    print("N=%d lam=%.5f  mass(xi<0): F1=%.3f F2=%.3f c(B)=%.3f   corr[rho(xi),rho(-xi)]: F1=%.2f F2=%.2f c=%.2f  |x1|,|x2|=%.3f,%.3f"%(
        N, wM[it], ones(r_f1), ones(r_f2), ones(r_c), corr_sym(r_f1), corr_sym(r_f2), corr_sym(r_c),
        float(np.linalg.norm(x1)/np.linalg.norm(x)), float(np.linalg.norm(x2)/np.linalg.norm(x))))
    # also: does x have a real or "conjugate" symmetry? check x vs conj(x) overlap
    ov = abs(np.vdot(x, x.conj()))/ (np.linalg.norm(x)**2)
    print("   |<x,conj x>|/||x||^2 = %.3f   (1 => x is real up to phase)"%ov)
    res[N]=dict(lam=float(wM[it]), ones=dict(F1=ones(r_f1),F2=ones(r_f2),c=ones(r_c)),
                corr=dict(F1=corr_sym(r_f1),F2=corr_sym(r_f2),c=corr_sym(r_c),ov=ov))
json.dump(res, open(os.path.join(OUT,"onesided.json"),"w"), indent=1)
