"""audit/b/part2b.py -- light-weight Delta-P(T) for Hexagon (3) at high T (no operator build).

Delta_P(T) = P_paper(T) - P_prim(T), where P(T) is the same P-part formula as
rig/r/matrix_element.py (profile S1, b on [3,10], N=194, alpha=0.06, beta=0.125, dt=0.05).
Analytically Delta_P(inf) = 0 exactly (see part2.py); this script measures its finite-T size.
"""
import sys, os, json, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "ref", "misc"))
import audit_lib as AA
import riesz_f as RF
import profiles as PR

N, P, alpha, beta, dt = 194, 97, 0.06, 0.125, 0.05
rhs = 0.01785395222039943   # -B_N/N from rig/r/matrix_element.json

def main():
    CHI, js = AA.chars()
    F = RF.FFun(N, 3.0, 10.0)
    prof = PR.build_profiles()["S1"]
    out = dict(rhs=rhs, runs=[])
    for T in (160.0, 320.0, 640.0):
        t0 = time.time()
        M = int(round(2 * T / dt)) + 1
        t = -T + dt * np.arange(M)
        s = np.concatenate([alpha + 1j * t, beta + 1j * t])
        Gp = AA.g_prim_grid(s, CHI) / (1.0 + s)[:, None]     # (npts, 48)
        E = AA.e_chi_grid(0.5 + s, CHI) / (1.0 + s)[:, None]
        vg = PR.vg_of_s(prof, s, N, alpha, beta, ngl=400)
        vf = RF.v_fun(F, s, N, alpha, beta, ngl=600)
        ph = P - 1
        Upr = Gp.T @ np.conj(vf); Wpr = np.conj(Gp).T @ vg
        Uim = Upr + E.T @ np.conj(vf); Wim = Wpr + np.conj(E).T @ vg
        Ppr = float(dt * dt * (2.0 / ph) * np.real(np.sum(Upr * Wpr)))
        Pim = float(dt * dt * (2.0 / ph) * np.real(np.sum(Uim * Wim)))
        row = dict(T=T, dt=dt, npts=len(s), P_prim=Ppr, P_paper=Pim,
                   delta_P=Pim - Ppr, delta_P_over_rhs=(Pim - Ppr) / rhs,
                   sec=time.time() - t0)
        out["runs"].append(row)
        print(json.dumps(row), flush=True)
        json.dump(out, open(os.path.join(HERE, "part2b.json"), "w"), indent=1)
    print("DONE")

if __name__ == "__main__":
    main()
