"""s/e/hs_compress.py -- correct finite-dimensional use of the HS lower bound (task-40).

For ANY k-dim subspace V with orthonormal basis Q (coefficient metric = Euclidean,
because M = dt*K already absorbs the |ds| weight):
    ||T_N|| >= ||Pi_V T_N Pi_V|| >= ||Q^H M Q||_F / sqrt(k).
This is the non-circular form of "HS + rank control": the "rank" is bounded by
construction (k), and only k^2 matrix elements are needed.

We build M for a config, then greedily select an EXPLICIT dictionary of
Gaussian-modulated trigonometric modes on the two contour lines.
Also report the best possible k-dim bound (top-k eigenbasis, for reference).
"""
import sys, os, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import numpy as np, math
import ncore as NC
import ncore_fix; ncore_fix.patch(NC)   # p=2 double-removal fix (see ncore_fix.py)

OUT = os.path.join(ROOT, "s", "e", "data")

def build_dict(ts, alpha, beta, N, T):
    """Explicit dictionary: per contour line (alpha/beta), envelopes w, frequencies xi."""
    nt = len(ts)
    dicts = []
    ws = [0.6, 1.2, 2.5, 5.0, min(9.0, max(T, 2.0))]
    xis = sorted(set([0.0, 0.5, 1.0, 2.0, 4.0, round(math.log(N / 2.0), 3)]))
    for line, sigma in [("a", alpha), ("b", beta)]:
        for w in ws:
            env = np.exp(-(ts / w) ** 2)
            for xi in xis:
                u = env * np.exp(1j * xi * ts)
                v = np.zeros(2 * nt, dtype=np.complex128)
                if line == "a":
                    v[:nt] = u
                else:
                    v[nt:] = u
                dicts.append({"name": f"{line}_w{w}_xi{xi}", "v": v})
    # symmetric combos of the two lines (same profile on both)
    for w in ws:
        env = np.exp(-(ts / w) ** 2)
        for xi in xis:
            u = env * np.exp(1j * xi * ts)
            v = np.zeros(2 * nt, dtype=np.complex128)
            v[:nt] = u / math.sqrt(2); v[nt:] = u / math.sqrt(2)
            dicts.append({"name": f"sym_w{w}_xi{xi}", "v": v})
    return dicts

def greedy(M, dicts, KMAX=40):
    n = M.shape[0]
    Q = np.zeros((n, 0), dtype=np.complex128)
    used = []
    cand = list(range(len(dicts)))
    out = []
    for k in range(1, KMAX + 1):
        best = None
        for idx in cand:
            g = dicts[idx]["v"]
            # MGS against Q
            q = g.astype(np.complex128).copy()
            if Q.shape[1] > 0:
                for _ in range(2):
                    q -= Q @ (Q.conj().T @ q)
            nq = np.linalg.norm(q)
            if nq < 1e-10:
                continue
            q /= nq
            Q2 = np.column_stack([Q, q])
            A = Q2.conj().T @ (M @ Q2)
            hs = np.sqrt(np.sum(np.abs(A) ** 2))
            val = hs / math.sqrt(k)
            if best is None or val > best[0]:
                best = (val, idx, q, hs)
        if best is None:
            break
        val, idx, q, hs = best
        Q = np.column_stack([Q, q]); used.append(dicts[idx]["name"]); cand.remove(idx)
        out.append(dict(k=k, desc=dicts[idx]["name"], bound=float(val), hs_comp=float(hs)))
        print(f"  k={k:2d}  {dicts[idx]['name']:22s}  ||comp||_HS={hs:8.4f}  bound={val:8.4f}", flush=True)
    return out

def one(N, alpha, beta=0.125, T=10.0, dt=0.1, gmode="direct", tag="", KMAX=30):
    t0 = time.time()
    d = NC.build_M(N, alpha, beta=beta, T=T, dt=dt, gmode=gmode, verbose=True)
    M = d["M"]; ts = d["ts"]
    ev = np.linalg.eigvalsh(M); ev_abs = np.sort(np.abs(ev))[::-1]
    hs = float(np.sqrt((ev ** 2).sum())); nrm = float(ev_abs[0])
    print(f"[{tag}] N={N} alpha={alpha:.6f} ||T||={nrm:.6f} HS={hs:.6f} "
          f"r_eff={hs**2/nrm**2:.4f} herm={d['herm']:.1e}", flush=True)
    # optimal k-dim reference bound (top-k eigenbasis)
    opt = []
    for k in range(1, min(len(ev_abs), KMAX) + 1):
        opt.append(dict(k=k, bound=float(np.sqrt((ev_abs[:k] ** 2).sum() / k))))
    dicts = build_dict(ts, alpha, beta, N, T)
    print(f"  dictionary size = {len(dicts)}", flush=True)
    sel = greedy(M, dicts, KMAX=KMAX)
    os.makedirs(OUT, exist_ok=True)
    np.savez_compressed(os.path.join(OUT, f"M_{tag}.npz"), M=M, ts=ts,
                        alpha=alpha, beta=beta, T=T, dt=dt, N=N, ev=ev)
    res = dict(tag=tag, N=N, alpha=float(alpha), beta=float(beta), T=float(T), dt=float(dt),
               norm=nrm, HS=hs, r_eff=hs ** 2 / nrm ** 2, hermitian_err=float(d["herm"]),
               optimal_k=opt, greedy=sel, secs=round(time.time() - t0, 1))
    print("JSON " + json.dumps(res), flush=True)
    return res

if __name__ == "__main__":
    KMAX = int(os.environ.get("KMAX", "30"))
    for part in sys.argv[1].split(";"):
        N, alpha, beta, T, dt, gmode, tag = part.split(",")
        one(int(N), float(alpha), float(beta), float(T), float(dt), gmode, tag, KMAX=KMAX)
