"""s/e/bandedge_dict.py -- after the p=2 fix: try a BAND-EDGE dictionary for the compression HS bound
(the corrected operator is blind to |xi| < log(N/2) by the team's band-limited collapse theorem).
Loads the corrected saved M (no rebuild) and runs greedy selection.
"""
import os, sys, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "e"))
OUT = os.path.join(ROOT, "s", "e", "data")


def build_dict(ts, N, T):
    L = math.log(N / 2.0)
    ws = [1.0, 2.0, 4.0, 8.0, min(12.0, max(T, 2.0))]
    xis = [-L, -L + 0.7, -L + 1.5, -1.5, -0.7, 0.7, 1.5, L - 1.5, L - 0.7, L, L + 0.7, L + 1.5,
           math.log(N), math.log(N) + 1.0]
    xis = sorted(set(round(x, 6) for x in xis))
    nt = len(ts); dicts = []
    for line in ("a", "b", "sym"):
        for w in ws:
            env = np.exp(-(ts / w) ** 2)
            for xi in xis:
                u = env * np.exp(1j * xi * ts)
                v = np.zeros(2 * nt, dtype=np.complex128)
                if line == "a":
                    v[:nt] = u
                elif line == "b":
                    v[nt:] = u
                else:
                    v[:nt] = u / math.sqrt(2); v[nt:] = u / math.sqrt(2)
                dicts.append({"name": "%s_w%g_xi%.3f" % (line, w, xi), "v": v})
    return dicts


def greedy(M, dicts, KMAX=20):
    n = M.shape[0]; Q = np.zeros((n, 0), dtype=np.complex128); cand = list(range(len(dicts))); out = []
    for k in range(1, KMAX + 1):
        best = None
        for idx in cand:
            q = dicts[idx]["v"].astype(np.complex128).copy()
            if Q.shape[1]:
                for _ in range(2):
                    q -= Q @ (Q.conj().T @ q)
            nq = np.linalg.norm(q)
            if nq < 1e-10: continue
            q /= nq
            Q2 = np.column_stack([Q, q])
            A = Q2.conj().T @ (M @ Q2)
            val = np.sqrt(np.sum(np.abs(A) ** 2)) / math.sqrt(k)
            if best is None or val > best[0]:
                best = (val, idx, q)
        if best is None: break
        val, idx, q = best
        Q = np.column_stack([Q, q]); cand.remove(idx)
        out.append(dict(k=k, desc=dicts[idx]["name"], bound=float(val)))
        print("  k=%2d %-24s bound=%.4f" % (k, dicts[idx]["name"], val), flush=True)
    return out


if __name__ == "__main__":
    res = {}
    for tag, N in [("comp2986", 2986), ("comp194", 194)]:
        z = np.load(os.path.join(OUT, "Mfix_%s.npz" % tag))
        M = z["M"]; ts = z["ts"]; T = float(z["T"])
        ev = np.sort(np.abs(np.linalg.eigvalsh(M)))[::-1]
        print("[%s] N=%d ||T||=%.4f HS=%.4f  optimal_k=" % (tag, N, ev[0], math.sqrt((ev ** 2).sum())),
              [(k, round(float(np.sqrt((ev[:k] ** 2).sum() / k)), 3)) for k in (1, 2, 4, 8, 16, 32)])
        dicts = build_dict(ts, N, T)
        print("  dict size", len(dicts))
        sel = greedy(M, dicts, KMAX=20)
        res[tag] = dict(N=N, greedy=sel)
    json.dump(res, open(os.path.join(OUT, "bandedge_greedy.json"), "w"), indent=1)
    print("DONE")
