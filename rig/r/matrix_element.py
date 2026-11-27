"""rig/r/matrix_element.py -- Hexagon (3) matrix element with SMOOTHED g profiles.

<T_N v_g, v_f>  vs  -B_N(b)/N,  N=194, alpha=0.06, beta=0.125, b on [3,10] (B_N=-3.4637).
Uses route-b's validated discrete operator (toperator.Op) and explicit Riesz vectors.
Profiles compared: 'E_exp' (route-d's C^inf exp step, ||v_g||=5.17) and 'S1' (smoothstep,
||v_g||=2.23, 83% of ||v_g||^2 mass inside |t|<40 vs 14% for E_exp).
"""
import sys, os, math, json, time
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "routeb"))
sys.path.insert(0, os.path.join(ROOT, "certify")); sys.path.insert(0, os.path.join(ROOT, "rig", "r"))
import toperator as TO
import riesz_f as RF
import profiles as PR

N, alpha, beta = 194, 0.06, 0.125
res = []
for (pname, Tlist) in [("S1", (20.0, 40.0, 80.0)), ("E_exp", (20.0,))]:
    P = PR.build_profiles(); prof = P[pname]
    for T in Tlist:
        dt = 0.05
        t0 = time.time()
        try:
            op = TO.Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt)
            op.A = op.A_matrix()
        except Exception as e:
            print("BUILD FAIL", pname, T, repr(e), flush=True); continue
        tbuild = time.time() - t0
        s = op.s_grid()
        F = RF.FFun(N, 3.0, 10.0)
        vf = RF.v_fun(F, s, N, alpha, beta, ngl=600)
        vg = PR.vg_of_s(prof, s, N, alpha, beta, ngl=400)
        lhs = dt * np.sum(op.matvec(vg) * np.conj(vf))
        rhs = -RF.B_N_F(N, F) / N
        nf2 = RF.norm_formula(F, N, alpha, beta); ng2 = PR.norm2(prof, N, alpha, beta)
        # truncated norms inside |t|<=T
        tt = np.abs(s.imag)
        tr = np.sum(np.abs(vg) ** 2 * np.isclose(0, 0))  # placeholder
        dt_ = 0
        frac_g = np.sum(np.abs(vg) ** 2 * (tt <= T)) / np.sum(np.abs(vg) ** 2) if np.any(tt > T) else None
        row = dict(profile=pname, T=T, dt=dt, tbuild=tbuild,
                   lhs=float(lhs.real), lhs_im=float(lhs.imag), rhs=float(rhs),
                   ratio=float(lhs.real / rhs), norm_vf=float(math.sqrt(nf2)), norm_vg=float(math.sqrt(ng2)),
                   bound=float(abs(rhs) / math.sqrt(nf2 * ng2)))
        res.append(row)
        print(json.dumps(row), flush=True)
        json.dump(res, open(os.path.join(ROOT, "rig", "r", "matrix_element.json"), "w"), indent=1)
print("DONE")
