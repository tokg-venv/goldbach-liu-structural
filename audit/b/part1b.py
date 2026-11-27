"""audit/b/part1b.py -- Theorem 7.1 P-part: larger T and dt-halving checks (paper convention)."""
import sys, os, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "ref", "routea"))
import audit_lib as A
import verify_thm71 as V
from riesz import v_eval

def main():
    N, alpha, beta, kind = 194, 0.06, 0.125, "sin4"
    CHI, js = A.chars()
    ar = V.arithmetic(N, kind)
    Pp, Pr = A.Pchi_vectors(CHI, A.phi_sin4, N, A.P)
    out = dict(runs=[])
    for T, dt in [(80.0, 0.04), (40.0, 0.01)]:
        t0 = time.time()
        tg = np.arange(-T, T + 1e-9, dt)
        b_pr = np.zeros(len(js), complex); b_im = np.zeros(len(js), complex)
        for sig in (alpha, beta):
            s = sig + 1j * tg
            v = v_eval(s, N, alpha, beta, kind, n=220)
            w = np.conj(v) / (1.0 + s)
            Gp = A.g_prim_grid(s, CHI); E = A.e_chi_grid(0.5 + s, CHI)
            b_pr += dt * np.sum(w[:, None] * Gp, axis=0)
            b_im += dt * np.sum(w[:, None] * (Gp + E), axis=0)
        ph = A.P - 1
        row = dict(T=T, dt=dt, npts=len(tg),
                   P_paper=float(2.0 / ph * np.sum(np.abs(b_im) ** 2)),
                   P_prim=float(2.0 / ph * np.sum(np.abs(b_pr) ** 2)),
                   b_paper_vs_minus_Pchi_absmax=float(np.max(np.abs(b_im + Pp))),
                   b_prim_vs_minus_Pchi_prim_absmax=float(np.max(np.abs(b_pr + Pr))),
                   P_paper_minus_PN=float(2.0 / ph * np.sum(np.abs(b_im) ** 2) - ar["P"]),
                   P_prim_minus_PN=float(2.0 / ph * np.sum(np.abs(b_pr) ** 2) - ar["P"]),
                   P_paper_minus_Pprim=float(2.0 / ph * (np.sum(np.abs(b_im) ** 2) - np.sum(np.abs(b_pr) ** 2))),
                   sec=time.time() - t0)
        out["runs"].append(row)
        print(json.dumps(row), flush=True)
        json.dump(out, open(os.path.join(HERE, "part1b.json"), "w"), indent=1)
    print("DONE")

if __name__ == "__main__":
    main()
