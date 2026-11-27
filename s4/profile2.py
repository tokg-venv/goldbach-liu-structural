
"""s4/profile2.py -- careful profile-collapse protocol (corrected smoothing), with calibrated nulls.
Profile: rho(ξ)=|c_ξ|^2 of the top eigenvector in the L^2-normalised basis n^{-s} (n=e^{-ξ}).
Restrict to ξ<0 (blind side), y=-ξ=log n; tau=y-logN. Gaussian smoothing sigma_y=1.5 modes."""
import sys, os, math, json, itertools
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
NS = [2986, 4006, 10006, 14002, 22054, 30030]
OUT = os.path.join(ROOT, "s4", "data")

def gauss_smooth(x, r, sig):
    w = np.exp(-0.5*((x[None, :]-x[:, None])/sig)**2); w /= w.sum(1, keepdims=True)
    return w @ r

# load profiles (mode level, y>0)
mode = {}
for N in NS:
    e = np.load(os.path.join(OUT, "eig_N%d.npz" % N))
    xi = e['xi']; V = e['v1']
    y = -xi; o = np.argsort(y); y = y[o]; r = np.abs(V)**2; r = r[o]; r = r/r.sum()
    m = y > 0
    mode[N] = dict(y=y[m], r=r[m], logN=math.log(N))

def smoothed(N, sig=1.5):
    y = mode[N]['y']; r = mode[N]['r']
    env = gauss_smooth(y, r, sig); env /= env.sum()
    return y, env

def compare(y1, r1, y2, r2, s1, s2, ulo, uhi, du=0.05):
    """shift s applied: u = y - s"""
    u = np.arange(ulo, uhi+1e-9, du)
    q1 = np.interp(u, y1-s1, r1, left=0.0, right=0.0)
    q2 = np.interp(u, y2-s2, r2, left=0.0, right=0.0)
    if q1.sum() <= 0 or q2.sum() <= 0: return np.nan
    q1 = q1/q1.sum()/du; q2 = q2/q2.sum()/du
    return float(0.5*np.sum(np.abs(q1-q2))*du)

res = {}
# ---------------- scaling comparison, sigma=1.5, window [-6,6] ----------------
print("===== TV distances under different scalings (smoothed sigma=1.5; window [-6,6]) =====")
scal = {
 "absolute y (s=0)":      lambda N: 0.0,
 "tau=y-logN":            lambda N: math.log(N),
 "tau=y-X0":              lambda N: math.log(N/2.0),
 "y-logN-offset -0.5":    lambda N: math.log(N)-0.5,
 "y-logN-offset +0.5":    lambda N: math.log(N)+0.5,
 "y - 0.62*logN":         lambda N: 0.62*math.log(N),
}
envs = {N: smoothed(N, 1.5) for N in NS}
for name, sf in scal.items():
    ds = []
    for i, j in itertools.combinations(range(6), 2):
        N, M = NS[i], NS[j]
        y1, r1 = envs[N]; y2, r2 = envs[M]
        ds.append(compare(y1, r1, y2, r2, sf(N), sf(M), -6.0, 6.0))
    ds = np.array(ds)
    # high-N pairs only
    hi = np.array([d for (i,j), d in zip(itertools.combinations(range(6),2), ds) if NS[i]>=10006 and NS[j]>=10006])
    res.setdefault('scalings', {})[name] = dict(mean=float(ds.mean()), median=float(np.median(ds)),
        min=float(ds.min()), max=float(ds.max()), hi_mean=float(hi.mean()), hi_max=float(hi.max()))
    print("  %-22s all: mean=%.3f [%.3f,%.3f] | pairs N>=10006: mean=%.3f max=%.3f"%(
        name, ds.mean(), ds.min(), ds.max(), hi.mean(), hi.max()))

# per-pair table for tau=y-logN
print("\n  per-pair TV (tau=y-logN, sigma=1.5):")
per = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    y1, r1 = envs[N]; y2, r2 = envs[M]
    d = compare(y1, r1, y2, r2, math.log(N), math.log(M), -6.0, 6.0)
    per["%d_%d"%(N,M)] = float(d)
    print("    %5d - %5d : TV=%.3f"%(N, M, d))
res['per_pair_tau'] = per

# random shift null: shift by logN + delta, delta uniform [-3,3], 200 draws
print("\n  RANDOM-SHIFT null: true shift vs logN+delta (delta~U[-3,3]):")
rng = np.random.default_rng(7)
rs = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    y1, r1 = envs[N]; y2, r2 = envs[M]
    true = compare(y1, r1, y2, r2, math.log(N), math.log(M), -6.0, 6.0)
    null = []
    for t in range(120):
        d1 = rng.uniform(-3, 3); d2 = rng.uniform(-3, 3)
        null.append(compare(y1, r1, y2, r2, math.log(N)+d1, math.log(M)+d2, -6.0, 6.0))
    null = np.array(null)
    pct = float((null < true).mean())
    rs["%d_%d"%(N,M)] = dict(true=float(true), null_mean=float(null.mean()), pct_null_below=pct)
    if (N,M) in [(10006,14002),(10006,22054),(14002,22054),(22054,30030),(2986,4006),(2986,30030)]:
        print("    %5d-%5d: true TV=%.3f ; null mean=%.3f [5%%=%.3f] ; fraction null<true=%.2f"%(
            N, M, true, null.mean(), np.percentile(null,5), pct))
res['random_shift_null'] = rs

# ---------------- subspace densities and different-state null ----------------
print("\n  subspace densities (same protocol, sigma=1.5):")
def subsp(N, k):
    e = np.load(os.path.join(OUT, "eig_N%d.npz" % N))
    xi = e['xi']; V = np.stack([e['v1'], e['v2']], 1)[:, :k]
    r = (np.abs(V)**2).sum(1); r = r/r.sum()
    y = -xi; o = np.argsort(y); y=y[o]; r=r[o]; m=y>0
    y=y[m]; r=r[m]; r=r/r.sum()
    env = gauss_smooth(y, r, 1.5); env/=env.sum()
    return y, env
for k in [1,2,3,4]:
    sub = {N: subsp(N,k) for N in NS}
    ds = []
    for i, j in itertools.combinations(range(6), 2):
        N, M = NS[i], NS[j]
        ds.append(compare(sub[N][0], sub[N][1], sub[M][0], sub[M][1], math.log(N), math.log(M), -6.0, 6.0))
    ds = np.array(ds)
    hi = np.array([d for (i,j), d in zip(itertools.combinations(range(6),2), ds) if NS[i]>=10006 and NS[j]>=10006])
    res.setdefault('subspace', {})[k] = dict(mean=float(ds.mean()), max=float(ds.max()), hi_mean=float(hi.mean()), hi_max=float(hi.max()))
    print("    top-%d: all mean=%.3f max=%.3f | N>=10006 mean=%.3f max=%.3f"%(k, ds.mean(), ds.max(), hi.mean(), hi.max()))

# same-N "different state" null: v1 envelope vs v2 envelope
print("\n  same-N different-state null (TV between smoothed v1 and v2 densities):")
ds_null = {}
for N in NS:
    e = np.load(os.path.join(OUT, "eig_N%d.npz" % N))
    xi = e['xi']; y = -xi; o = np.argsort(y); y=y[o]
    def env_of(v):
        v = np.asarray(v).ravel(); r = np.abs(v)**2; r = r/r.sum(); r=r[o]; m=y>0
        yy=y[m]; rr=r[m]; rr=rr/rr.sum()
        ee = gauss_smooth(yy, rr, 1.5); return ee/ee.sum()
    yv = y[y>0]
    d = compare(yv, env_of(e['v1']), yv, env_of(e['v2']), math.log(N), math.log(N), -6.0, 6.0)
    ds_null[N]=float(d); print("    N=%5d TV(v1,v2)=%.3f"%(N,d))
res['null_v1v2'] = ds_null

# speckle-only null: two independent realisations with the same smooth envelope
print("\n  speckle-only null: two realisations sharing the same envelope (sigma=3 envelope), 200 pairs:")
rng = np.random.default_rng(99)
spn = {}
for N in NS:
    y = mode[N]['y']; r = mode[N]['r']
    env = gauss_smooth(y, r, 3.0); env/=env.sum()
    tv = []
    for t in range(100):
        g1 = rng.standard_normal(len(y))+1j*rng.standard_normal(len(y))
        g2 = rng.standard_normal(len(y))+1j*rng.standard_normal(len(y))
        rr1 = np.abs(g1)**2*env; rr1/=rr1.sum(); rr2=np.abs(g2)**2*env; rr2/=rr2.sum()
        e1 = gauss_smooth(y, rr1, 1.5); e1/=e1.sum(); e2=gauss_smooth(y,rr2,1.5); e2/=e2.sum()
        tv.append(compare(y, e1, y, e2, math.log(N), math.log(N), -6.0, 6.0))
    spn[N]=dict(mean=float(np.mean(tv)), p95=float(np.percentile(tv,95)))
    print("    N=%5d speckle-null TV mean=%.3f p95=%.3f (est of TV between two identical-envelope samples)"%(
        N, spn[N]['mean'], spn[N]['p95']))
res['speckle_null_pairs'] = spn

# control: N=2986 T=20 resolution, same protocol
print("\n  resolution control N=2986 T=20 (same protocol):")
d2 = np.load(os.path.join(ROOT,"h9","data","kern_N2986_dt0.05_T20.npz"))
ts = d2['ts']; nt = len(ts); dt = 0.05
alpha=float(d2['alpha']); beta=float(d2['beta'])
L = nt*dt; kk = np.arange(nt); xi2 = np.where(kk<=(nt-1)//2, 2*np.pi*kk/L, 2*np.pi*(kk-nt)/L)
Ea=np.exp(alpha*xi2); Eb=np.exp(beta*xi2); nrm=np.sqrt(nt*(Ea**2+Eb**2)); ph=np.exp(1j*np.outer(xi2,ts))
B2=np.zeros((2*nt,nt),dtype=complex); B2[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]; B2[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
M2=dt*d2['E']/d2['den']; M2=0.5*(M2+M2.conj().T); Psi2=B2.conj().T@M2@B2; Psi2=0.5*(Psi2+Psi2.conj().T)
w2,V2=np.linalg.eigh(Psi2); o2=np.argsort(np.abs(w2))[::-1]; V2=V2[:,o2]
print("    ||T||(T=20)=%.6f"%abs(w2[o2[0]]))
y2=-xi2; oo=np.argsort(y2); y2=y2[oo]; r2=np.abs(V2[:,0])**2; r2=r2/r2.sum(); r2=r2[oo]; mm=y2>0
y2=y2[mm]; r2=r2[mm]; r2/=r2.sum(); e2=gauss_smooth(y2,r2,1.5); e2/=e2.sum()
y1, r1 = envs[2986]
d = compare(y1, r1, y2, e2, math.log(2986), math.log(2986), -6.0, 6.0)
print("    TV(envelope T=10, envelope T=20, tau) = %.3f"%d)
res['resolution'] = dict(tv=float(d), norm_T20=float(abs(w2[o2[0]])), lam2_lam1=float(abs(w2[o2[1]]/w2[o2[0]])))

json.dump(res, open(os.path.join(OUT,"profile2.json"),"w"), indent=1, default=float)
print("\nsaved profile2.json")
