
import numpy as np, math, sys, os, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "audit", "b"))
import ll_core as LC
from scipy.special import gamma as GAM

C2 = LC.C2

# ---------- paper-convention g_chi = g_prim + e_chi (audit/b/audit_lib.py, task discipline (1)) ----------
def paper_g_grid(p, s_arr):
    CHI, js = LC.char_table(p)          # (p-1) x (p-1) char table, js = odd exponents
    u = 0.5 + np.asarray(s_arr, dtype=np.complex128)
    h = 2e-5
    av = np.arange(1, p) / p
    # batched Hurwitz on grid (ns x (p-1))
    def Lg(uu):
        Z = hurwitz_grid_rows(uu, av)
        return p ** (-uu[:, None]) * (Z @ CHI.T)
    L0, Lp, Lm = Lg(u), Lg(u + h), Lg(u - h)
    g_prim = (Lp - Lm) / (2 * h * L0)
    # e_chi(0.5+s) = chi(2)*log2/(2^u - chi(2)), chi(2) = CHI[:,1] (a=2 index 1)
    c2 = CHI[:, 1][None, :]
    e = c2 * math.log(2.0) / (2.0 ** u[:, None] - c2)
    return g_prim + e, len(js) + 1

def hurwitz_grid_rows(u, a, Nn=64, K=20):
    s = np.asarray(u, dtype=np.complex128)[:, None]
    a = np.asarray(a, dtype=np.complex128)[None, :]
    shape = (s.shape[0], a.shape[1])
    tot = np.zeros(shape, dtype=np.complex128)
    for n in range(Nn):
        tot += (a + n) ** (-s)
    w = a + Nn
    tot += w ** (1.0 - s) / (s - 1.0) + 0.5 * w ** (-s)
    rs = None
    for k in range(1, K + 1):
        m = 2 * k - 1
        if k == 1: rs = np.broadcast_to(s, shape).copy()
        else: rs = rs * (s + (m - 2)) * (s + (m - 1))
        tot += float(LC._B[2 * k]) / math.factorial(2 * k) * rs * w ** (-s - 2 * k + 1)
    return tot

def zeta_vec(w):
    return hurwitz_grid_rows(w, np.array([1.0]))[:, 0]

_PRB = None
def logPN_vec(w, N):
    global _PRB
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    if _PRB is None:
        _PRB = (LC._PR_XP_o.astype(float), np.log(LC._PR_XP_o.astype(float)), float(LC._XP))
    p, lp, X = _PRB
    keep = (N % p.astype(np.int64)) != 0
    p = p[keep]
    tot = np.zeros(len(w), dtype=np.complex128)
    step = 512
    for i0 in range(0, len(w), step):
        wc = w[i0:i0+step]
        acc = np.zeros(len(wc), dtype=np.complex128)
        for j0 in range(0, len(p), 1024):
            pp = p[j0:j0+1024]
            acc += np.log1p(pp[None, :] ** (-wc[:, None]) / (pp[None, :] - 2.0)).sum(axis=1)
        tot[i0:i0+step] = acc
    # PNT tail, same as ll_core._tail_int but vectorised
    def tail(wc, V=40.0, npts=2000):
        c = wc.real; t = wc.imag
        v = np.linspace(0.0, V, npts)[None, :]
        Vv = 40.0 / np.maximum(c, 1e-6)
        f = np.exp(-wc[:, None] * v) / (math.log(X) + v)
        return X ** (-wc) * np.trapezoid(f, v, axis=1)
    return tot + tail(w) - 0.5 * tail(2 * w)

def build_T(N, p, alpha, beta=0.125, T=40.0, dt=0.2, verbose=True):
    t0 = time.time()
    ts = np.arange(-T, T + 1e-9, dt)
    nt = len(ts)
    sig = np.concatenate([np.full(nt, alpha), np.full(nt, beta)])
    tt = np.concatenate([ts, ts])
    s = sig + 1j * tt
    n = 2 * nt
    SN = LC.S_ser(N)
    phiN = float(p - 1)          # phi(2p) = p-1
    g, nch = paper_g_grid(p, s)      # (n, nch)  paper g_chi(s_i)
    # P_N(s_i, conj(s_j)) = (2/phi(N)) sum_chi g(s_i) conj(g(s_j))
    P = (2.0 / phiN) * (g @ g.conj().T)
    # w_ij = s_i + conj(s_j)
    W = s[:, None] + s.conj()[None, :]
    # unique w values
    key = np.round(W.real, 10) + 1j * np.round(W.imag, 10)
    uw, inv = np.unique(key.ravel(), return_inverse=True)
    idx = inv.reshape(W.shape)
    if verbose: print(f"   n={n} unique w={len(uw)}  ({time.time()-t0:.1f}s)", flush=True)
    Dv = LC.D_N_grid(uw, N)
    Zv = zeta_vec(uw)
    Pv = np.exp(logPN_vec(uw, N))
    baseW = (N ** (-uw)) * SN * Zv * Pv
    G1 = baseW * GAM(uw)            # W(w) * Gamma(w)
    G2 = baseW / GAM(1.0 - uw)      # W(w) / Gamma(1-w)
    D = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)     # 1/Gamma(0.5+zbar), Gamma(0.5-zbar)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    asy = np.abs(M - M.conj().T).max() / np.abs(M).max()
    Mh = 0.5 * (M + M.conj().T)
    ev = np.linalg.eigvalsh(Mh)
    if verbose: print(f"   hermiticity err={asy:.2e}  elapsed {time.time()-t0:.1f}s", flush=True)
    return dict(s=s, M=Mh, ev=ev, SN=SN, delta=math.sqrt(SN / N) * math.log(N) ** 1.5,
                asym=asy, dt=dt, T=T, n=n, N=N, alpha=alpha)

def report(d, show=8):
    delta = d["delta"]; ev = d["ev"]
    amax = np.abs(ev).max()
    idx = np.argsort(-np.abs(ev))[:show]
    print(f"  N={d['N']} alpha={d['alpha']} dt={d['dt']} T={d['T']} n={d['n']}")
    print(f"  S(N)={d['SN']:.6f}  delta_N={delta:.6f}  ||T_N||={amax:.6f}  ratio ||T||/delta={amax/delta:.4f}")
    print(f"  HS norm={math.sqrt(float((ev**2).sum())):.4f}   top |mu|: " + ", ".join(f"{abs(ev[i]):.4f}" for i in idx))
    # exceptional eigenvalues (|mu|>delta) -> real zeros of X_N
    exc = np.sort(np.abs(ev))[::-1]
    exc = exc[exc > delta]
    print(f"  #exceptional (|mu|>delta) = {len(exc)}")
    zs = []
    for mu in exc:
        r = math.sqrt(max(0.0, 1.0 - (delta/mu)**2))
        zs += [(1 - r) / 2, (1 + r) / 2]
    if zs:
        zs = np.array(zs)
        print(f"  real zeros of X_N: q in [{zs.min():.6f}, {zs.max():.6f}]   (eta_actual = 1-q_max = {1-zs.max():.6f})")
    else:
        print("  no real zeros of X_N (all zeros on Re q = 1/2)")
    return dict(delta=delta, norm=float(amax), ratio=float(amax/delta), n_exc=int(len(exc)),
                qmax=float(np.max(zs)) if len(zs) else 0.5, hs=float(math.sqrt(float((ev**2).sum()))))

if __name__ == "__main__":
    out = {}
    for alpha in [0.10, 0.08, 0.06, 0.04]:
        d = build_T(194, 97, alpha)
        out[f"{alpha}"] = report(d)
    print(json.dumps(out, indent=1))
