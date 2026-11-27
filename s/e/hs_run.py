"""s/e/hs_run.py -- Hilbert-Schmidt norm, spectrum, effective rank of T_N (task-40).

Paper convention: uses r/n/ncore.py (direct mod-N Hurwitz for g_chi; ll_core for D,K;
NO Dirichlet series for L'/L, NO ll_kernel.batch_PN).

Discretisation (same as r/n, verified there):
   Gamma_N = {alpha+it} u {beta+it}, t=-T..T step dt, weight dt,
   M_ij = dt * E_N(s_i, conj(s_j)) / ((1+s_i)(1+conj(s_j))),  Hermitian-ised.
   ||T_N|| = max|eig(M)|, ||T_N||_HS = sqrt(sum eig^2) = Frobenius(M).
   r_eff (stable rank) = HS^2/||T||^2.
Usage: python hs_run.py 'N,alpha,beta,T,dt,gmode,tag;...'
"""
import sys, os, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import numpy as np, math
import ncore as NC
import ncore_fix; ncore_fix.patch(NC)   # p=2 double-removal fix (see ncore_fix.py)

OUT = os.path.join(ROOT, "s", "e", "data")

def one(N, alpha, beta=0.125, T=10.0, dt=0.1, gmode="direct", tag="", topk=25):
    t0 = time.time()
    d = NC.build_M(N, alpha, beta=beta, T=T, dt=dt, gmode=gmode, verbose=True,
                   return_parts=True)
    M = d["M"]; n = d["n"]; nt = d["nt"]
    ev = np.linalg.eigvalsh(M)                 # M already Hermitian
    ev_abs = np.sort(np.abs(ev))[::-1]
    hs = float(np.sqrt((ev ** 2).sum()))
    nrm = float(ev_abs[0])
    reff = hs ** 2 / nrm ** 2
    delta = d["delta"]
    # rank statistics
    stats = {}
    for thr_name, thr in [("delta", delta), ("0.3", 0.3), ("1.0", 1.0),
                          ("0.1*nrm", 0.1 * nrm), ("1e-4", 1e-4), ("1e-6", 1e-6)]:
        stats[thr_name] = int((ev_abs > thr).sum())
    # tail sums / spectral concentration
    ps = ev_abs ** 2
    ss = ps.sum()
    tail_frac = {f"k>{k}": float(ps[k:].sum() / ss) for k in (1, 2, 3, 4, 8, 16, 32)}
    # block decomposition of HS^2 by contour line
    ia = np.arange(nt); ib = np.arange(nt, 2 * nt)
    Fa = {}
    for nm, (r, c) in [("aa", (ia, ia)), ("ab", (ia, ib)), ("ba", (ib, ia)), ("bb", (ib, ib))]:
        Fa[nm] = float((np.abs(M[np.ix_(r, c)]) ** 2).sum())
    # P,D,K pieces (already n x n; note d["P"], d["D"], d["K"] are un-normalised E-parts;
    # M = dt*(P-D-K)/den and is Hermitian-ised, dirichlet-inner-product matrices)
    den = (1.0 + d["s"])[:, None] * np.conj(1.0 + d["s"])[None, :]
    MP = dt * d["P"] / den; MD = dt * d["D"] / den; MK = dt * d["K"] / den
    def fr(A): return float((np.abs(A) ** 2).sum())
    dec = dict(P=fr(MP), D=fr(MD), K=fr(MK),
               PD=float((MP * np.conj(MD)).real.sum()),
               PK=float((MP * np.conj(MK)).real.sum()),
               DK=float((MD * np.conj(MK)).real.sum()),
               T=float((np.abs(M) ** 2).sum()))
    # spectrum of P alone (exact low rank R_P=phi/2) -> HS(P), rank(P), lambda_max(P)
    Pp = dt * d["P"] / den; Pp = 0.5 * (Pp + Pp.conj().T)
    evP = np.linalg.eigvalsh(Pp)
    Pinfo = dict(lam_max=float(evP[-1]), hs=float(np.sqrt((evP ** 2).sum())),
                 rank_phi2=int(d["g"].shape[1]),
                 n_sig_1e_4=int((np.abs(evP) > 1e-4).sum()))
    # W = D+K piece
    MW = MD + MK; MW = 0.5 * (MW + MW.conj().T)
    evW = np.linalg.eigvalsh(MW)
    Winfo = dict(lam_max=float(evW[-1]), lam_min=float(evW[0]),
                 hs=float(np.sqrt((evW ** 2).sum())),
                 n_sig_1e_4=int((np.abs(evW) > 1e-4).sum()))
    # decay diagnostics of |lambda_k| for k>=1 (fit slope on log scale over k=2..K)
    kk = np.arange(1, len(ev_abs) + 1)
    nz = ev_abs > 1e-12
    sl = None
    if nz.sum() >= 8:
        sel = slice(1, min(20, len(ev_abs)))
        x = kk[sel][nz[sel]]; y = np.log(ev_abs[sel][nz[sel]])
        if len(x) >= 3: sl = float(np.polyfit(x, y, 1)[0])
    res = dict(tag=tag, N=int(N), alpha=float(alpha), beta=float(beta), T=float(T),
               dt=float(dt), gmode=gmode, n=int(n), nch=int(d["g"].shape[1]),
               S=float(d["SN"]), delta=float(delta), norm=nrm, HS=hs, r_eff=float(reff),
               herm=float(d["herm"]), stats=stats, tail_frac=tail_frac,
               blocks=Fa, dec=dec, P=Pinfo, W=Winfo,
               top_abs_ev=[float(x) for x in ev_abs[:topk]],
               neg_min=float(np.sort(ev)[0]), pos_max=float(np.sort(ev)[-1]),
               decay_slope_k2_20=sl,
               secs=round(time.time() - t0, 1))
    os.makedirs(OUT, exist_ok=True)
    np.savez_compressed(os.path.join(OUT, f"spec_{tag}.npz"),
                        ev=ev, s=evec_safe(d), alpha=alpha, beta=beta, T=T, dt=dt, N=N)
    print("JSON " + json.dumps(res), flush=True)
    return res

def evec_safe(d):
    return d["ts"]

if __name__ == "__main__":
    specs = []
    for part in sys.argv[1].split(";"):
        N, alpha, beta, T, dt, gmode, tag = part.split(",")
        specs.append((int(N), float(alpha), float(beta), float(T), float(dt), gmode, tag))
    for N, alpha, beta, T, dt, gmode, tag in specs:
        one(N, alpha, beta=beta, T=T, dt=dt, gmode=gmode, tag=tag)
