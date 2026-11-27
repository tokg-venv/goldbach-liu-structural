
"""s4/analysis2.py -- second-round decisive numbers: profile nulls / subspace / moments; operator attribution / spectra / edge shift."""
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
    P = B.conj().T @ M @ B; return 0.5*(P + P.conj().T)
def gauss_smooth(x, r, sig):
    w = np.exp(-0.5*((x[None, :]-x[:, None])/sig)**2); w /= w.sum(1, keepdims=True)
    return w @ r

D = {}
for N in NS:
    d = load(N); ts = d['ts']; nt = len(ts); dt = 0.1
    alpha = float(d['alpha']); beta = float(d['beta']); den = d['den']
    B, xi = basis(ts, alpha, beta)
    e = np.load(os.path.join(OUT, "eig_N%d.npz" % N))
    PsiT = e['Psi']; w, V = np.linalg.eigh(PsiT); order = np.argsort(np.abs(w))[::-1]
    lam = w[order]; V = V[:, order]
    Psis = {"T": PsiT}
    for tag, X in [("P", d['P']), ("D", d['Dm']), ("K", d['K'])]:
        Psis[tag] = psifun(X, den, dt, B)
    D[N] = dict(xi=xi, y=-xi, lam=lam, V=V, Psis=Psis, norm=float(abs(lam[0])), delta=float(d['delta']),
                logN=math.log(N), X0=math.log(N/2.0))
res = {}

# ---------- profiles: subspace densities, envelope correlation, null(exp with envelope) ----------
print("===== profiles: subspace densities (smoothed sigma_y=1.5) =====")
def subsp_dens(V, xi, k, smooth=1.5):
    r = np.zeros(len(xi))
    for j in range(k): r += np.abs(V[:, j])**2
    r = r/r.sum()
    y = -xi; o = np.argsort(y); y = y[o]; r = r[o]
    m = y > 0
    y = y[m]; r = r[m]; r = r/r.sum()
    rs = gauss_smooth(y, r, smooth); rs /= rs.sum()
    return y, rs
P = {}
for N in NS:
    for k in [1, 2, 3, 4]:
        P[(N,k)] = subsp_dens(D[N]['V'], D[N]['xi'], k)
    D[N]['prof1'] = P[(N,1)]
def compare(y1, r1, y2, r2, a1, w1, a2, w2, ulo=-7.0, uhi=7.0, du=0.1):
    u = np.arange(ulo, uhi+1e-9, du)
    q1 = np.interp(u, (y1-a1)/w1, w1*r1, left=0.0, right=0.0)
    q2 = np.interp(u, (y2-a2)/w2, w2*r2, left=0.0, right=0.0)
    q1 = q1/q1.sum()/du; q2 = q2/q2.sum()/du
    return float(0.5*np.sum(np.abs(q1-q2))*du)
sub = {}
for k in [1,2,3,4]:
    ds = []
    for i, j in itertools.combinations(range(6), 2):
        N, M = NS[i], NS[j]
        ds.append(compare(*P[(N,k)], *P[(M,k)], math.log(N), 1.0, math.log(M), 1.0))
    sub[k] = dict(mean=float(np.mean(ds)), median=float(np.median(ds)), min=float(np.min(ds)), max=float(np.max(ds)))
    print("  top-%d subspace density (tau=y-logN): TV mean=%.3f median=%.3f range [%.3f,%.3f]"%(
        k, sub[k]['mean'], sub[k]['median'], sub[k]['min'], sub[k]['max']))
res['subspace'] = sub

# envelope Pearson correlation across N in tau variable
u = np.arange(-7.0, 7.0, 0.1)
E = {}
for N in NS:
    y, r = D[N]['prof1']
    E[N] = np.interp(u, y-math.log(N), r, left=0.0, right=0.0); E[N]/=E[N].sum()
M = np.array([E[N] for N in NS])
C = np.corrcoef(M)
print("  envelope Pearson correlation matrix (tau, 6 N):")
for i in range(6):
    print("   %6d "%NS[i] + " ".join("%6.2f"%C[i,j] for j in range(6)))
res['envelope_corr'] = C.tolist()

# null: exponential speckle with the SAME envelope, 200 draws, then smoothed identically
rng = np.random.default_rng(2027)
null = {}
for N in NS:
    y, r = D[N]['prof1']
    # mode-level envelope: use heavily smoothed raw profile as mean intensity
    raw = np.abs(D[N]['V'][:, 0])**2; raw = raw/raw.sum()
    yy = -D[N]['xi']; o = np.argsort(yy); yy = yy[o]; raw = raw[o]; m = yy > 0; yy = yy[m]; raw = raw[m]
    env = gauss_smooth(yy, raw, 3.0); env/=env.sum()
    tvs = []
    for t in range(200):
        g = rng.standard_normal(len(env)) + 1j*rng.standard_normal(len(env))
        rr = np.abs(g)**2 * env; rr/=rr.sum()
        rr = gauss_smooth(yy, rr, 1.5); rr/=rr.sum()
        tvs.append(compare(yy, rr, yy, r, math.log(N), 1.0, math.log(N), 1.0))
    null[N] = dict(mean=float(np.mean(tvs)), p95=float(np.percentile(tvs, 95)))
    print("  N=%5d speckle-null TV (same envelope, exp speckle): mean=%.3f p95=%.3f"%(N, null[N]['mean'], null[N]['p95']))
res['speckle_null'] = null

# moment regression: center and width vs logN
print("\n===== profile moments (smoothed sigma_y=1.5, tau window [-7,7]) =====")
mom = {}
for N in NS:
    y, r = D[N]['prof1']
    lN = math.log(N)
    uu = np.arange(-7.0, 7.0, 0.05)
    q = np.interp(uu, y-lN, r, left=0.0, right=0.0); q/=q.sum()
    m1 = float((q*uu).sum()); m2 = float((q*uu**2).sum())
    mom[N] = dict(center_tau=m1, width=math.sqrt(max(m2-m1**2,0)), center_y=m1+lN)
    print("  N=%5d  <tau>=%+.2f  width(tau)=%.2f  <y>=<log n>=%.2f  logN=%.2f  X0=%.2f"%(N, m1, mom[N]['width'], m1+lN, lN, D[N]['X0']))
xs = np.array([math.log(N) for N in NS]); ys = np.array([mom[N]['center_y'] for N in NS])
sl, ic = np.polyfit(xs, ys, 1)
pred = sl*xs+ic; ss_res = np.sum((ys-pred)**2); ss_tot = np.sum((ys-ys.mean())**2)
print("  regression <y> = %.2f*logN %+.2f  R^2=%.2f"%(sl, ic, 1-ss_res/ss_tot))
res['moments'] = dict(mom=mom, slope=float(sl), intercept=float(ic), R2=float(1-ss_res/ss_tot))

# ---------- operator attribution ----------
print("\n===== operator attribution: raw cross-N differences vs ||T|| =====")
raw = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    nT = np.linalg.norm(D[N]['Psis']['T'], 'fro')
    d = {}
    for tag in ["T","P","D","K"]:
        d[tag] = float(np.linalg.norm(D[N]['Psis'][tag]-D[M]['Psis'][tag], 'fro')/nT)
    raw["%d_%d"%(N,M)] = d
    if (N,M) in [(2986,4006),(10006,14002),(22054,30030),(2986,30030)]:
        print("  N=%5d M=%5d: ||dT||/||T||=%.2f ||dP||/||T||=%.2f ||dD||/||T||=%.2f ||dK||/||T||=%.2f"%(
            N, M, d['T'], d['P'], d['D'], d['K']))
res['raw_diff'] = raw

# low/high band decomposition of ||dT||^2 (cut at fixed physical |xi|)
print("\n  band decomposition of ||dT||_F^2 shares (cut |xi|>c for both legs):")
band = {}
for cut in [7.3, 9.6]:
    mm = np.abs(D[NS[0]]['xi']) > cut
    out = {}
    for i, j in [(0,1),(2,3),(4,5)]:
        N, M = NS[i], NS[j]
        dT = D[N]['Psis']['T']-D[M]['Psis']['T']
        tot = np.linalg.norm(dT,'fro')**2
        hh = np.linalg.norm(dT[np.ix_(mm,mm)],'fro')**2
        ll = np.linalg.norm(dT[np.ix_(~mm,~mm)],'fro')**2
        out["%d_%d"%(N,M)] = dict(share_hh=hh/tot, share_ll=ll/tot)
        print("    cut=%.1f N=%5d M=%5d: high-high share=%.3f low-low share=%.3f"%(cut, N, M, hh/tot, ll/tot))
    band[str(cut)] = out
res['band_split'] = band

# edge-aligned shift test: shift spectrum index by dk = round((logN_M-logN_N)/dxi) and compare the
# T matrix restricted to a window around the negative-frequency centre xi=-logN.
print("\n  edge-aligned shift test: compare T in a window of 61 modes centred at xi=-logN after integer shift")
dxi = float(D[NS[0]]['xi'][1]-D[NS[0]]['xi'][0])
shiftres = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    k0N = int(np.argmin(np.abs(D[N]['xi'] + math.log(N))))
    k0M = int(np.argmin(np.abs(D[M]['xi'] + math.log(M))))
    dk = k0M - k0N
    W = 30
    iN = np.arange(k0N-W, k0N+W+1); iN = iN[(iN>=0)&(iN<len(D[N]['xi']))]
    iM = iN + dk; iM = iM[(iM>=0)&(iM<len(D[M]['xi']))]
    ok = np.isin(iN+dk, iM); iN = iN[ok]; iM = iM[ok]
    A = D[N]['Psis']['T'][np.ix_(iN,iN)]; Bm = D[M]['Psis']['T'][np.ix_(iM,iM)]
    a = A/np.linalg.norm(A,'fro'); b = Bm/np.linalg.norm(Bm,'fro')
    dist = float(np.linalg.norm(a-b,'fro')); corr = float(np.real(np.vdot(a,b)))
    # also unshifted same-size window at -logN of N (no shift)
    iM0 = iN; B0 = D[M]['Psis']['T'][np.ix_(iM0,iM0)]; b0 = B0/np.linalg.norm(B0,'fro')
    dist0 = float(np.linalg.norm(a-b0,'fro')); corr0 = float(np.real(np.vdot(a,b0)))
    shiftres["%d_%d"%(N,M)] = dict(dk=int(dk), dist_shifted=dist, corr_shifted=corr, dist_unshifted=dist0, corr_unshifted=corr0)
    if (N,M) in [(2986,4006),(10006,14002),(22054,30030),(2986,30030)]:
        print("    N=%5d M=%5d dk=%2d: shifted dist=%.3f corr=%.3f | unshifted dist=%.3f corr=%.3f"%(
            N, M, dk, dist, corr, dist0, corr0))
res['shift_test'] = shiftres

# eigenvalue spectra: normalized shape
print("\n===== eigenvalue spectra =====")
spec = {}
for N in NS:
    a = np.sort(np.abs(D[N]['lam']))[::-1]; an = a/a[0]
    qs = np.quantile(an, np.arange(0.05, 1.0, 0.05))
    spec[N] = dict(lam1=float(a[0]), n_gt=(int((a>0.1).sum()), int((a>0.05).sum()), int((a>0.02).sum())),
                   top5=[float(x) for x in a[:5]], q=qs.tolist(), mean_abs=float(a.mean()))
    print("  N=%5d lam1=%.4f |lam|: top5=%s  #|lam|>0.1/0.05/0.02 = %s"%(
        N, a[0], np.round(a[:5],3), spec[N]['n_gt']))
# W1 distance between normalized spectral shapes
print("  Wasserstein-1 distances between normalized spectral shapes |lam|/lam1:")
w1 = {}
for i, j in itertools.combinations(range(6), 2):
    N, M = NS[i], NS[j]
    A = np.sort(np.abs(D[N]['lam'])/np.abs(D[N]['lam'][0]))
    Bm = np.sort(np.abs(D[M]['lam'])/np.abs(D[M]['lam'][0]))
    w1["%d_%d"%(N,M)] = float(np.mean(np.abs(A-Bm)))
    if (N,M) in [(2986,4006),(10006,14002),(22054,30030),(2986,30030)]:
        print("    N=%5d M=%5d W1=%.3f"%(N, M, w1["%d_%d"%(N,M)]))
res['spectra'] = spec; res['spec_w1'] = w1

json.dump(res, open(os.path.join(OUT,"analysis2.json"),"w"), indent=1, default=float)
print("\nsaved analysis2.json")
