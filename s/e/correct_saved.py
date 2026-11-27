"""s/e/correct_saved.py -- apply the p=2 double-removal fix to already-saved M (no rebuild).

M_wrong = 0.5(M0+M0^H) with D_wrong = D_correct - term2(w), w=s_i+conj(s_j)
=> M_correct = M_wrong - dt * term2(w_ij) / ((1+s_i)(1+conj(s_j))).
Then recompute HS, spectrum, r_eff, stats and the explicit-compression greedy bound.
"""
import os, sys, json, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "s", "e"))
import ncore as NC
import ncore_fix; ncore_fix.patch(NC)
import hs_compress as HC

OUT = os.path.join(ROOT, "s", "e", "data")


def term2(w):
    r = 2.0 ** (-(1.0 + w))
    return math.log(2.0) ** 2 * r / (1.0 - r)


def correct_M(z):
    M = z["M"]; ts = z["ts"]; alpha = float(z["alpha"]); beta = float(z["beta"]); dt = float(z["dt"])
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    W = s[:, None] + s.conj()[None, :]
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    corr = dt * term2(W) / den
    return M - corr, s, ts, alpha, beta, dt


def stats(M, delta):
    ev = np.linalg.eigvalsh(M)
    a = np.sort(np.abs(ev))[::-1]
    hs = float(np.sqrt((ev ** 2).sum())); nrm = float(a[0])
    ps = a ** 2; S = ps.sum()
    return dict(norm=nrm, HS=hs, r_eff=hs ** 2 / nrm ** 2,
                top_abs_ev=[float(x) for x in a[:20]],
                rest2=float(S - a[0] ** 2),
                stats={">delta": int((a > delta).sum()), ">0.3": int((a > 0.3).sum()),
                       ">1.0": int((a > 1.0).sum()), ">1e-4": int((a > 1e-4).sum()),
                       ">1e-6": int((a > 1e-6).sum())},
                tail_frac={str(k): float(ps[k:].sum() / S) for k in (1, 2, 4, 8, 16, 32)})


if __name__ == "__main__":
    res = {}
    for tag, N in [("comp2986", 2986), ("comp194", 194)]:
        z = np.load(os.path.join(OUT, "M_%s.npz" % tag))
        M0 = z["M"]
        M, s, ts, alpha, beta, dt = correct_M(z)
        delta = NC.delta_N(N)
        st0 = stats(M0, delta); st1 = stats(M, delta)
        print("[%s] N=%d alpha=%.6f" % (tag, N, alpha))
        print("  WRONG : ||T||=%.6f HS=%.6f r_eff=%.4f" % (st0["norm"], st0["HS"], st0["r_eff"]))
        print("  FIXED : ||T||=%.6f HS=%.6f r_eff=%.4f" % (st1["norm"], st1["HS"], st1["r_eff"]))
        print("  FIXED top10:", np.round(st1["top_abs_ev"][:10], 4), " rest2=%.4f" % st1["rest2"])
        # explicit compression greedy on corrected M
        os.environ["KMAX"] = "16"
        dicts = HC.build_dict(ts, alpha, beta, N, float(z["T"]))
        sel = HC.greedy(M, dicts, KMAX=16)
        opt = [dict(k=k, bound=float(np.sqrt((np.sort(np.abs(np.linalg.eigvalsh(M)))[::-1][:k] ** 2).sum() / k)))
               for k in range(1, 17)]
        res[tag] = dict(N=N, alpha=alpha, wrong=st0, fixed=st1, greedy=sel, optimal_k=opt)
        np.savez_compressed(os.path.join(OUT, "Mfix_%s.npz" % tag), M=M, ts=ts,
                            alpha=alpha, beta=beta, T=float(z["T"]), dt=dt, N=N,
                            ev=np.linalg.eigvalsh(M))
        print("  greedy FIXED:", [(g["k"], round(g["bound"], 4)) for g in sel[:10]])
    json.dump(res, open(os.path.join(OUT, "corrected_saved.json"), "w"), indent=1)
    print("DONE")
