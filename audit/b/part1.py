"""audit/b/part1.py -- Theorem 7.1 audit under the PAPER g_chi convention (N=194).

Question:  with g_chi^paper = g_chi^prim + e_chi(1/2+s), does
   (i)  <P_N v_N, v_N> = P(N) = 0.3182579706          (the exact Riesz reduction), and
   (ii) <D_N v_N, v_N> + <K_N v_N, v_N> = D(N) - c_phi S(N) = 0.2002791026 ?
also compare digit-by-digit with the old project value (primitive convention).

b_chi := sum_{sigma in {alpha,beta}} int dt  g_chi(sigma+it)/(1+sigma+it) * conj(v_N(sigma+it))
(the two-boundary-line pairing, same |ds| = dt convention as the operator quadratic form).
Then <P v,v> = (2/phi) sum_chi |b_chi|^2.  Riesz + Mellin inversion predicts b_chi = P_chi,
with P_chi the character polynomial built from the SAME Dirichlet series (paper: (n,N)=1;
primitive: (n,p)=1, which wrongly includes even n).
"""
import sys, os, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "ref", "routea"))
import audit_lib as A
import verify_thm71 as V
from riesz import v_eval

def main():
    N, alpha, beta, kind, dt = 194, 0.06, 0.125, "sin4", 0.02
    CHI, js = A.chars()
    ar = V.arithmetic(N, kind)
    Pp, Pr = A.Pchi_vectors(CHI, A.phi_sin4, N, A.P)
    P_paper = A.P_of(Pp)
    P_prim = A.P_of(Pr)
    out = dict(arithmetic={k: float(v) for k, v in ar.items()},
               P_of_paper_arithmetic=P_paper, P_of_primitive_arithmetic=P_prim,
               delta_P_of_primitive_minus_paper=P_prim - P_paper,
               delta_chi_max_abs=float(np.max(np.abs(Pr - Pp))),
               delta_chi_note="only even n with Lambda != 0 inside (N/3, 2N/3): n=128",
               runs=[])
    print(json.dumps({k: v for k, v in out.items() if k != "runs"}, indent=1), flush=True)
    print("target D(N)-c_phi S(N) = %.12f ; c_phi S-G = %.12f" % (ar["DminuscS"], ar["target"]), flush=True)

    for T, dtt in [(20.0, 0.02), (40.0, 0.02), (80.0, 0.04)]:
        t0 = time.time()
        tgrid = np.arange(-T, T + 1e-9, dtt)
        b_prim = np.zeros(len(js), dtype=np.complex128)
        b_imp = np.zeros(len(js), dtype=np.complex128)
        per_line = {}
        for sig in (alpha, beta):
            s = sig + 1j * tgrid
            v = v_eval(s, N, alpha, beta, kind, n=220)
            w = np.conj(v) / (1.0 + s)
            Gp = A.g_prim_grid(s, CHI)          # (nt, 48)
            E = A.e_chi_grid(0.5 + s, CHI)      # (nt, 48)
            b_prim += dtt * np.sum(w[:, None] * Gp, axis=0)
            b_imp += dtt * np.sum(w[:, None] * (Gp + E), axis=0)
            per_line[sig] = dict(b_prim=float(np.abs(dtt * np.sum(w[:, None] * Gp, axis=0)).max()),
                                 b_imp=float(np.abs(dtt * np.sum(w[:, None] * (Gp + E), axis=0)).max()))
        # old route-a quad_form-style estimator (squares per line, sums over x too)
        P_ra_style = None
        try:
            from toperator import g_matrix
            bb = {}
            for sig in (alpha, beta):
                s = sig + 1j * tgrid
                v = v_eval(s, N, alpha, beta, kind, n=220)
                G = g_matrix(tgrid, sig, A.P, CHI)
                bb[sig] = dtt * np.sum((G / (1.0 + s)[:, None]) * np.conj(v)[:, None], axis=0)
            P_ra_style = float(4.0 / (A.P - 1) * (np.sum(np.abs(bb[alpha]) ** 2) + np.sum(np.abs(bb[beta]) ** 2)))
        except Exception as e:
            print("route-a style estimator failed:", repr(e), flush=True)
        row = dict(T=T, dt=dtt, npts=len(tgrid),
                   P_paper=float(2.0 / (A.P - 1) * np.sum(np.abs(b_imp) ** 2)),
                   P_prim=float(2.0 / (A.P - 1) * np.sum(np.abs(b_prim) ** 2)),
                   b_paper_vs_Pchi_absmax=float(np.max(np.abs(b_imp - Pp))),
                   b_prim_vs_Pchi_prim_absmax=float(np.max(np.abs(b_prim - Pr))),
                   b_paper_vs_minus_Pchi_absmax=float(np.max(np.abs(b_imp + Pp))),
                   b_prim_vs_minus_Pchi_prim_absmax=float(np.max(np.abs(b_prim + Pr))),
                   P_paper_minus_PN=float(2.0 / (A.P - 1) * np.sum(np.abs(b_imp) ** 2) - ar["P"]),
                   P_prim_minus_PN=float(2.0 / (A.P - 1) * np.sum(np.abs(b_prim) ** 2) - ar["P"]),
                   P_routea_style_prim=P_ra_style,
                   sec=time.time() - t0)
        out["runs"].append(row)
        print(json.dumps(row), flush=True)
        json.dump(out, open(os.path.join(HERE, "part1.json"), "w"), indent=1)

    # tail decay of |v| and |b_chi| convergence diagnostics
    print("DONE")

if __name__ == "__main__":
    main()
