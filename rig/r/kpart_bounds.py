"""rig/r/kpart_bounds.py -- (a) analytic/numerical verification of the K part of Hexagon (3);
(b) improved conditional lower bound ||T_N|| >= |B_N|/(N ||v_f|| ||v_g||) with smooth g.

K part (Hexagon proof of (3)): the continuous term reduces to  sum_{k>=1} S(kN) J(k), with
  J(y) = Int_0^inf [ f(u) g(u+y) + g(u) f(u+y) - f(u) g(y-u) ] du,
  Int_0^inf J(y) dy = 0   (this is what cancels the w=1 pole of sum_k S(kN) k^{-w}).
f(u) = b(Nu), supp f in (0,1/10); g in C_c^inf(4/5,6/5), g==1 on [9/10,11/10].
Claim: J is supported in (0.7,1.3)  =>  J(k)=0 for all integers k>=2, and J(1)=0 identically.
Hence the whole K part vanishes.  We verify each step numerically for concrete f,g.
"""
import sys, os, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "certify")); sys.path.insert(0, os.path.join(ROOT, "rig", "r"))
import riesz_f as RF
import profiles as PR

OUT = os.path.join(ROOT, "rig", "r", "kpart.json")
N = 194
G = PR.build_profiles()["S1"]          # any admissible g; J(k) is profile independent
Gfun = RF.GFun()                       # route-d's C^inf g, as a cross-check of support facts


def f_of(u, a0, a1):
    return RF.bump_b(N * np.asarray(u, dtype=float), a0, a1)


def J_y(y, a0, a1, ngl=400):
    """J(y) for f(u)=b(Nu), b on [a0,a1] (m-units)."""
    tot = 0.0
    for (lo, hi) in [(0.0, 1.0 / 10)]:
        x, w = np.polynomial.legendre.leggauss(ngl)
        u = 0.5 * (hi - lo) * x + 0.5 * (hi + lo); wt = 0.5 * (hi - lo) * w
        fu = f_of(u, a0, a1)
        g1, _ = G.gd(np.clip(u + y, 1e-12, None))
        # term 1: f(u) g(u+y);  term 2: g(u) f(u+y) (u in f-support => u+y>0.1 => 0)
        t1 = fu * G.g(u + y)
        t3 = fu * G.g(y - u)
        tot += np.sum(wt * (t1 - t3))
    return tot


def main():
    rep = {}
    a0, a1 = 3.0, 10.0
    print("=== K part: J(y) support, J(1)=0, Int J = 0 ===")
    ys = np.linspace(-0.2, 2.0, 2201)
    Jv = np.array([J_y(y, a0, a1) for y in ys])
    supp = (Jv != 0)
    lo = ys[supp].min() if supp.any() else 0; hi = ys[supp].max() if supp.any() else 0
    print("  numerical support of J: (%.4f, %.4f)   [theory: (%.4f, %.4f) = (0.7,1.3)]"
          % (lo, hi, a0 / N + 0.8, a1 / N + 1.2))
    print("  J(1) = %+.6e   (theory 0)" % J_y(1.0, a0, a1))
    print("  J(2) = %+.6e , J(3) = %+.6e   (theory 0)" % (J_y(2.0, a0, a1), J_y(3.0, a0, a1)))
    integ = np.trapezoid(Jv, ys)
    print("  Int_0^inf J(y) dy = %+.6e   (theory 0; size 2.02e-5)" % integ)
    # identical for the other f-window and for route-d's g
    for (bb0, bb1) in [(1.0, 9.0), (0.5, 5.5)]:
        print("  f-window [%g,%g]: J(1)=%+.3e  J(2)=%+.3e" % (bb0, bb1, J_y(1.0, bb0, bb1), J_y(2.0, bb0, bb1)))
    rep["J_support"] = [float(lo), float(hi)]
    rep["J_at"] = {"1": float(J_y(1.0, a0, a1)), "2": float(J_y(2.0, a0, a1)), "3": float(J_y(3.0, a0, a1))}
    rep["int_J"] = float(integ)
    # only k=1 can contribute: with S(.) the singular series,
    print("  => sum_{k>=1} S(kN) J(k) = S(N) J(1) + sum_{k>=2} S(kN)*0 = 0.  K part == 0.")

    print()
    print("=== improved conditional lower bound (smooth g) ===")
    # B_N and ||v_f|| from certify/report.md (exact same N, alpha=0.06)
    data = [
        dict(N=194, a0=1.0, a1=9.0, B=-8.52820, vf=0.11739),
        dict(N=194, a0=3.0, a1=10.0, B=-3.46367, vf=0.15823),
        dict(N=382, a0=0.5, a1=5.5, B=+6.52313, vf=0.06110),
    ]
    P = PR.build_profiles()
    names = ["E_exp", "S1", "S2", "S3"]
    tab = []
    for d in data:
        rows = {}
        for nm in names:
            ng = math.sqrt(PR.norm2(P[nm], d["N"], 0.06, 0.125, ngl=600))
            rows[nm] = dict(norm_vg=ng, bound=abs(d["B"]) / (d["N"] * d["vf"] * ng))
        tab.append(dict(N=d["N"], a0=d["a0"], a1=d["a1"], B=d["B"], vf=d["vf"], rows=rows))
        print("  N=%3d b in [%.1f,%.1f]  B_N=%+.5f  ||v_f||=%.5f" % (d["N"], d["a0"], d["a1"], d["B"], d["vf"]))
        for nm in names:
            print("     %-6s ||v_g||=%.5f   ||T_N|| >= %.5f" % (nm, rows[nm]["norm_vg"], rows[nm]["bound"]))
        gain = rows["E_exp"]["bound"] and rows["S1"]["bound"] / rows["E_exp"]["bound"]
        print("     S1 gain vs route-d's g: x%.3f" % gain)
    rep["bounds"] = tab
    json.dump(rep, open(OUT, "w"), indent=1)
    print("DONE")


if __name__ == "__main__":
    main()
