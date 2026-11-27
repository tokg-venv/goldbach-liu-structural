
"""s4/alpha_ctrl.py -- structural control: vary alpha at FIXED N=2986 (isolates the smooth alpha=1/logN drift),
then compare with the genuine cross-N difference. Attribution: parametric drift vs arithmetic."""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for dd in [ROOT, os.path.join(ROOT,"sprint","C"), os.path.join(ROOT,"s","c")]:
    sys.path.insert(0, dd)
import numpy as np
from scipy.special import gamma as GAM
import ll_core as LC
import scan2p as SC
OUT = os.path.join(ROOT, "s4", "data")

def build(N, alpha, dt=0.1, T=10.0, beta=SC.BETA):
    t0 = time.time()
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j*ts, beta + 1j*ts])
    SN = LC.S_ser(N)
    ci = SC.char_data(N)
    g, phiN = SC.g_matrix(N, s, charinfo=ci)
    P = (2.0/phiN) * (g @ g.conj().T)
    W = s[:,None] + s.conj()[None,:]
    uw, inv = np.unique(np.round(W.real,9) + 1j*np.round(W.imag,9), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = SC.pieces_fast(uw, N)
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    Dm = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0/GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1*(A1[:,None]*C1[None,:] + B1[:,None]*D1[None,:]) - g2*(A1[:,None]*D1[None,:])
    E = P - Dm - K
    den = (1.0+s)[:,None]*np.conj(1.0+s)[None,:]
    M = dt*E/den
    Mh = 0.5*(M + M.conj().T)
    ev = np.linalg.eigvalsh(Mh); ia = int(np.argmax(np.abs(ev))); nrm = float(abs(ev[ia]))
    delta = math.sqrt(SN/N)*math.log(N)**1.5
    print("  build N=%d alpha=%.6f done %.1fs  ||T||=%.6f" % (N, alpha, time.time()-t0, nrm), flush=True)
    return dict(N=N, dt=dt, T=T, alpha=alpha, beta=beta, ts=ts, s=s, P=P, Dm=Dm, K=K, E=E, den=den,
                norm=nrm, delta=delta, SN=SN)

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

def pack(d):
    B, xi = basis(d['ts'], d['alpha'], d['beta'])
    out = {}
    for tag, X in [("T", d['E']), ("P", d['P']), ("D", -1.0*d['Dm']), ("K", -1.0*d['K'])]:
        M = d['dt']*X/d['den']; M = 0.5*(M+M.conj().T)
        Ps = B.conj().T @ M @ B; out[tag] = 0.5*(Ps+Ps.conj().T)
    return out, xi

def hs(A, Bm):
    a = A/np.linalg.norm(A,'fro'); b = Bm/np.linalg.norm(Bm,'fro')
    return float(np.linalg.norm(a-b,'fro')), float(np.real(np.vdot(a,b)))

# alpha values: the six-N alpha range is [1/log 30030, 1/log 2986] = [0.09699, 0.12503]
a_true = 1.0/math.log(2986)
alphas = [a_true, 1.0/math.log(10006), 1.0/math.log(30030), 0.085]
variants = {}
print("building alpha-variants at fixed N=2986")
for a in alphas:
    d = build(2986, a)
    Ps, xi = pack(d)
    variants[a] = dict(Ps=Ps, xi=xi, norm=d['norm'], delta=d['delta'])
    np.savez(os.path.join(OUT, "alpha_%.6f.npz"%a), **{("Psi_"+k): v for k,v in Ps.items()},
             xi=xi, norm=d['norm'], delta=d['delta'])

res = {'alpha_true': a_true, 'variants': {}}
print("\n===== fixed N=2986, varying alpha: HS distances (unit Frobenius) =====")
base = variants[a_true]
for a in alphas[1:]:
    v = variants[a]
    d = {}
    for tag in ["T","P","D","K"]:
        dist, corr = hs(base['Ps'][tag], v['Ps'][tag])
        d[tag] = dict(dist=dist, corr=corr)
    res['variants']["alpha_%.6f"%a] = d
    print("  alpha %.6f -> %.6f :"% (a_true, a))
    for tag in ["T","P","D","K"]:
        print("    %s: HSdist=%.3f corr=%.3f"%(tag, d[tag]['dist'], d[tag]['corr']))
    print("    ||T|| ratio = %.3f"%(v['norm']/base['norm']))

# genuine cross-N reference (from converge.json)
cj = json.load(open(os.path.join(OUT,"converge.json")))
print("\ncross-N reference (from converge.json):")
for pair in ["2986_4006","2986_10006","2986_30030"]:
    print("  T %s: HSdist=%.3f corr=%.3f | P: %.3f | D: %.3f | K: %.3f"%(
        pair, cj['op']['T'][pair]['dist'], cj['op']['T'][pair]['corr'],
        cj['op']['P'][pair]['dist'], cj['op']['D'][pair]['dist'], cj['op']['K'][pair]['dist']))
res['crossN_ref'] = {p: {tag: cj['op'][tag][p]['dist'] for tag in ["T","P","D","K"]} for p in ["2986_4006","2986_10006","2986_30030"]}
# which alpha change corresponds to which N: a(10006) etc.
print("\n  NOTE: alpha(4006)=%.6f, alpha(10006)=%.6f, alpha(30030)=%.6f"%(
    1/math.log(4006), 1/math.log(10006), 1/math.log(30030)))
json.dump(res, open(os.path.join(OUT,"alpha_ctrl.json"),"w"), indent=1, default=float)
print("saved alpha_ctrl.json")
