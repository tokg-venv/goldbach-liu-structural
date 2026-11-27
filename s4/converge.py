
"""s4/converge.py -- decisive tests: (I) profile collapse, (II) operator convergence, (III) attribution.
Pre-registered criteria in s4/prereg.md."""
import sys, os, math, json, itertools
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

def psifun(X, den, dt, B):
    M = dt*X/den; M = 0.5*(M + M.conj().T)
    P = B.conj().T @ M @ B
    return 0.5*(P + P.conj().T)

def gauss_smooth(x, r, sig):
    if sig <= 0: return r.copy()
    w = np.exp(-0.5*((x[None, :]-x[:, None])/sig)**2)
    w /= w.sum(1, keepdims=True)
    return w @ r

def profile_from_v(v, xi, smooth=0.0):
    r = np.abs(v)**2; r = r/r.sum()
    if smooth > 0:
        r = gauss_smooth(xi, r, smooth); r = r/r.sum()
    return r

def interp_on(u_src, p_src, u):
    q = np.interp(u, u_src, p_src, left=0.0, right=0.0)
    return q

def tv_under_scaling(y, r, a, w, ugrid_dy=0.05):
    u = (y - a)/w
    # density in u = w * r(y); normalize
    q = interp_on(u, w*r, ugrid_dy*np.arange(-150, 151))  # placeholder
    return None

def compare_profiles(y1, r1, y2, r2, a1, w1, a2, w2, ulo, uhi, du=0.1):
    u = np.arange(ulo, uhi+1e-9, du)
    q1 = np.interp(u, (y1-a1)/w1, w1*r1, left=0.0, right=0.0)
    q2 = np.interp(u, (y2-a2)/w2, w2*r2, left=0.0, right=0.0)
    if q1.sum() <= 0 or q2.sum() <= 0: return float('nan')
    q1 = q1/q1.sum()/du; q2 = q2/q2.sum()/du
    return float(0.5*np.sum(np.abs(q1-q2))*du)

# ---------------- load & build ----------------
D = {}
for N in NS:
    d = load(N); ts = d['ts']; nt = len(ts); dt = 0.1
    alpha = float(d['alpha']); beta = float(d['beta']); den = d['den']
    B, xi = basis(ts, alpha, beta)
    e = np.load(os.path.join(OUT, "eig_N%d.npz" % N))
    PsiT = e['Psi']
    w, V = np.linalg.eigh(PsiT); order = np.argsort(np.abs(w))[::-1]
    lam = w[order]; V = V[:, order]
    nrm = float(abs(lam[0]))
    Psis = {"T": PsiT}
    for tag, X in [("P", d['P']), ("D", d['Dm']), ("K", d['K'])]:
        Psis[tag] = psifun(X, den, dt, B)
    D[N] = dict(xi=xi, y=-xi, lam=lam, V=V, Psis=Psis, norm=nrm,
                delta=float(d['delta']), logN=math.log(N), X0=math.log(N/2.0), nt=nt)
    print("N=%d ||T||=%.6f  ||P||=%.4f ||D||=%.4f ||K||=%.4f  P/T=%.1f  lam2/lam1=%.3f"%(
        N, nrm, np.linalg.norm(Psis['P'],2), np.linalg.norm(Psis['D'],2), np.linalg.norm(Psis['K'],2),
        np.linalg.norm(Psis['P'],2)/nrm, abs(lam[1]/lam[0])))

res = {}

# ---------------- (II) operator convergence ----------------
print("\n===== (II) operator Hilbert-Schmidt distances on the COMMON xi grid =====")
def hs_metrics(A, Bm):
    na = np.linalg.norm(A, 'fro'); nb = np.linalg.norm(Bm, 'fro')
    Ahat = A/na; Bhat = Bm/nb
    dist = float(np.linalg.norm(Ahat-Bhat, 'fro'))
    corr = float(np.real(np.vdot(Ahat, Bhat)))  # Re<Ahat,Bhat>_HS
    return dist, corr, na, nb
op = {}
for tag in ["T", "P", "D", "K"]:
    print("  ---- block %s ----"%tag)
    rows = {}
    for i, j in itertools.combinations(range(6), 2):
        N, M = NS[i], NS[j]
        dist, corr, na, nb = hs_metrics(D[N]['Psis'][tag], D[M]['Psis'][tag])
        rows["%d_%d"%(N,M)] = dict(dist=dist, corr=corr, ratio=M/N)
        print("    N=%5d M=%5d ratio=%.2f  ||dA||_F=%.3f  corr=%.3f"%(N, M, M/N, dist, corr))
    op[tag] = rows
# PCA across the six normalized T matrices
X = np.array([(D[N]['Psis']['T']/np.linalg.norm(D[N]['Psis']['T'],'fro')).ravel() for N in NS])
G = np.real(X @ X.conj().T)
ev = np.linalg.eigvalsh(G)[::-1]
print("  T-matrix PCA eigenvalue shares:", np.round(ev/ev.sum(), 3))
op['pca_ev'] = (ev/ev.sum()).tolist()
# restricted high bands
for cut in [7.3, 8.5, 9.6]:
    print("  ---- T restricted to |xi|,|xi'| > %.1f ----"%cut)
    for i, j in [(0,1),(2,3),(4,5),(0,5)]:
        N, M = NS[i], NS[j]
        mN = np.abs(D[N]['xi']) > cut; mM = np.abs(D[M]['xi']) > cut
        # same physical cut but index sets identical (same xi grid) -> use common mask
        mm = mN & mM
        A = D[N]['Psis']['T'][np.ix_(mm,mm)]; Bm = D[M]['Psis']['T'][np.ix_(mm,mm)]
        dist, corr, na, nb = hs_metrics(A, Bm)
        op.setdefault('highband_%g'%cut, {})["%d_%d"%(N,M)] = dict(dist=dist, corr=corr, n=int(mm.sum()))
        print("    N=%5d M=%5d nmodes=%3d  ||dA||_F=%.3f  corr=%.3f"%(N, M, mm.sum(), dist, corr))

# ---------------- (I) profile collapse ----------------
print("\n===== (I) profile collapse (smoothed envelope, sigma_y=1.5) =====")
prof = {}
for N in NS:
    y = D[N]['y']; order = np.argsort(y)
    yy = y[order]
    r1 = profile_from_v(D[N]['V'][:,0], D[N]['xi'])
    r1 = r1[order]
    rs = np.abs(D[N]['V'][:,0])**2 + np.abs(D[N]['V'][:,1])**2; rs = rs/rs.sum(); rs = rs[order]
    # restrict y>0 then smooth, renormalize
    m = yy > 0
    ys = yy[m]; a1 = r1[m]; as_ = rs[m]
    a1 = a1/a1.sum(); as_ = as_/as_.sum()
    prof[N] = dict(y=ys, r1=a1, rs=as_)
    D[N]['ypos'] = ys

cands = {"none(a=0,w=1)": (lambda N: 0.0, lambda N: 1.0),
         "tau=y-logN": (lambda N: math.log(N), lambda N: 1.0),
         "tau=y-X0": (lambda N: math.log(N/2.0), lambda N: 1.0),
         "y/logN": (lambda N: 0.0, lambda N: math.log(N)),
         "(y-logN)/logN": (lambda N: math.log(N), lambda N: math.log(N)),
         "(y-logN)/(logN/8)": (lambda N: math.log(N), lambda N: math.log(N)/8.0)}
collapse = {}
for name, (af, wf) in cands.items():
    ds = []
    for i, j in itertools.combinations(range(6), 2):
        N, M = NS[i], NS[j]
        if name == "none(a=0,w=1)":
            ulo, uhi = 0.0, 16.0
        else:
            ulo, uhi = -7.0, 7.0
        d = compare_profiles(prof[N]['y'], prof[N]['r1'], prof[M]['y'], prof[M]['r1'],
                             af(N), wf(N), af(M), wf(M), ulo, uhi)
        ds.append((N, M, d))
    arr = np.array([d for _,_,d in ds])
    collapse[name] = dict(pairs=[(N,M,round(d,3)) for N,M,d in ds], mean=float(arr.mean()),
                          median=float(np.median(arr)), min=float(arr.min()), max=float(arr.max()))
    print("  scaling %-22s: TV mean=%.3f median=%.3f  range [%.3f, %.3f]"%(name, arr.mean(), np.median(arr), arr.min(), arr.max()))

# best single global (a,w) per pair for the tau family: a = c*logN, w fixed 1; scan c
print("\n  best-fit c in tau_c = y - c*logN (w=1, scan c in [0.4,2.2]):")
best = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    cs = np.arange(0.4, 2.21, 0.05); ds = []
    for c in cs:
        ds.append(compare_profiles(prof[N]['y'], prof[N]['r1'], prof[M]['y'], prof[M]['r1'],
                                   c*math.log(N), 1.0, c*math.log(M), 1.0, -7.0, 7.0))
    ds = np.array(ds); k = int(np.argmin(ds))
    best["%d_%d"%(N,M)] = dict(c=float(cs[k]), dmin=float(ds[k]))
    print("    N=%5d M=%5d: best c=%.2f TVmin=%.3f"%(N, M, cs[k], ds[k]))
collapse['best_c_pairs'] = best
# also scan w with c=1
print("\n  best-fit w in tau=(y-logN)/w (scan w in [0.5,3]):")
bestw = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    ws = np.arange(0.5, 3.01, 0.1); ds = []
    for wv in ws:
        ds.append(compare_profiles(prof[N]['y'], prof[N]['r1'], prof[M]['y'], prof[M]['r1'],
                                   math.log(N), wv, math.log(M), wv, -7.0, 7.0))
    ds = np.array(ds); k = int(np.argmin(ds))
    bestw["%d_%d"%(N,M)] = dict(w=float(ws[k]), dmin=float(ds[k]))
    print("    N=%5d M=%5d: best w=%.1f TVmin=%.3f"%(N, M, ws[k], ds[k]))
collapse['best_w_pairs'] = bestw

# null controls
print("\n  NULL controls:")
print("  (a) same N, v1 vs v2 profiles (different state, same operator):")
nulls = {}
for N in NS:
    y = prof[N]['y']
    r1 = prof[N]['r1']
    r2 = profile_from_v(D[N]['V'][:,1], D[N]['xi']); r2 = r2[np.argsort(D[N]['y'])]; m = D[N]['y'][np.argsort(D[N]['y'])] > 0
    r2 = r2[m]; r2 = r2/r2.sum()
    d = compare_profiles(y, r1, y, r2, 0.0, 1.0, 0.0, 1.0, 0.0, 16.0)
    nulls[N] = float(d); print("    N=%5d TV(v1,v2)=%.3f"%(N, d))
collapse['null_v1v2'] = nulls
print("  (b) random-vector surrogate (complex Gaussian in the same y>0 band), 300 draws:")
rng = np.random.default_rng(12345)
band = {}
for N in NS:
    y = D[N]['y']; m = (y > 0)
    env = prof[N]['r1']
    # random vector in band: |c|^2 exponential in modes with y in (0, 20), then smooth+normalize
    ypos = prof[N]['y']; nm = len(ypos)
    tvs = []
    for t in range(150):
        g = rng.standard_normal(nm) + 1j*rng.standard_normal(nm)
        rr = np.abs(g)**2
        rr = gauss_smooth(ypos, rr, 1.5); rr = rr/rr.sum()
        tv = 0.5*np.sum(np.abs(rr-env))*(ypos[1]-ypos[0])
        tvs.append(tv)
    band[N] = float(np.mean(tvs)); print("    N=%5d TV(actual, random-smoothed)=%.3f"%(N, band[N]))
collapse['null_random_smoothed'] = band

# resolution control N=2986 T=20 dt=0.05
print("\n===== resolution control N=2986 T=20, dt=0.05 =====")
d2 = load(2986, 0.05, 20.0); ts2 = d2['ts']; nt2 = len(ts2); dt2 = 0.05
B2, xi2 = basis(ts2, float(d2['alpha']), float(d2['beta']))
Psi2 = psifun(d2['E'], d2['den'], dt2, B2)
w2, V2 = np.linalg.eigh(Psi2); o2 = np.argsort(np.abs(w2))[::-1]; lam2 = w2[o2]; V2 = V2[:, o2]
nrm2 = float(abs(lam2[0])); print("  ||T||(T=20)=%.6f  (T=10: 0.638957 per h9; recompute T=10 %.6f)"%(nrm2, D[2986]['norm']))
print("  lam2/lam1=%.3f"%abs(lam2[1]/lam2[0]))
r2p = profile_from_v(V2[:,0], xi2); y2 = -xi2; o = np.argsort(y2); y2s = y2[o]; r2s = r2p[o]; m2 = y2s > 0
y2p = y2s[m2]; r2p_ = r2s[m2]; r2p_ = r2p_/r2p_.sum()
r2smooth = gauss_smooth(y2p, r2p_, 1.5); r2smooth/=r2smooth.sum()
r1s = prof[2986]['r1']; y1 = prof[2986]['y']
r1smooth = gauss_smooth(y1, r1s, 1.5); r1smooth/=r1smooth.sum()
dres = compare_profiles(y1, r1smooth, y2p, r2smooth, 0.0, 1.0, 0.0, 1.0, 0.0, 16.0)
print("  TV(envelope T=10, envelope T=20) = %.3f"%dres)
# operator HS distance at same physical modes: restrict T=20 matrix to even modes matching T=10 grid? 
# do profile-only comparison; also compare top eigenvalue
collapse['null_resolution'] = dict(tv=float(dres), norm_T10=D[2986]['norm'], norm_T20=float(nrm2),
                                   lam2_lam1=float(abs(lam2[1]/lam2[0])))

res['op'] = op; res['collapse'] = collapse
json.dump(res, open(os.path.join(OUT,"converge.json"),"w"), indent=1, default=float)
print("\nsaved converge.json")
