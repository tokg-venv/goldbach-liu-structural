"""audit/b/verify_imprim.py -- independent verification of the paper-convention g_chi.

Checks
  V1  L_modN(u) = L_prim(u) * (1 - chi(2) 2^{-u})   in the strip   (paper line 898).
  V2  g_imprim (route A: g_prim + e_chi) == g_imprim (route B: finite difference of L_modN).
  V3  g_imprim (fast Hurwitz path) == high-precision mpmath path (mp.zeta) for one character.
  V4  e_chi closed form == geometric series log2 sum_k chi(2)^k 2^{-ku}.
  V5  [sanity] project g_chi (ll_core, primitive convention) == our g_prim.
      => measures exactly the e_chi size that the audit is about.
Run:  ./.venv/bin/python audit/b/verify_imprim.py
"""
import numpy as np, math, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_lib as A
import ll_core as LC
import mpmath as mp
mp.mp.dps = 40

def main():
    N, P = A.N, A.P
    CHI, js = A.chars()
    out = {}
    # ---------- V1: factor identity in the strip
    us = [0.5 + s for s in (0.06 + 2.0j, 0.125 - 1.3j, 0.06 + 0.37j, 0.125 + 0.2j,
                            0.09 + 8.0j, 0.09 - 5.5j)]
    c2 = A.chi2_vec(CHI)
    errs = []
    for u in us:
        lhs = A.L_modN_vec(u, CHI)
        rhs = A.L_prim_vec(u, CHI) * (1.0 - c2 * 2.0 ** (-u))
        errs.append(float(np.max(np.abs(lhs - rhs) / np.abs(lhs))))
    out["V1_factor_identity_max_rel_err"] = max(errs)

    # ---------- V2: two routes for g_imprim
    ss = [0.06 + 2.0j, 0.125 - 1.3j, 0.06 + 0.37j, 0.09 + 8.0j]
    errs = []
    for s in ss:
        gA = A.g_imprim_vec(s, CHI)
        gB = A.g_imprim_direct_vec(s, CHI, h=1e-5)
        errs.append(float(np.max(np.abs(gA - gB) / np.abs(gB))))
    out["V2_two_routes_g_imprim_max_rel_err"] = max(errs)

    # ---------- V3: mpmath independent path (one character, index i0)
    i0 = 0
    def L_prim_mp(u):
        av = [mp.mpf(a) / P for a in range(1, P)]
        tot = mp.mpf(0)
        for k in range(len(av)):
            tot += CHI[i0, k] * mp.zeta(u, av[k])
        return mp.power(P, -u) * tot
    def L_modN_mp(u):
        tot = mp.mpf(0)
        for a in range(1, N, 2):
            r = a % P
            if r == 0: continue
            tot += CHI[i0, r - 1] * mp.zeta(u, mp.mpf(a) / N)
        return mp.power(N, -u) * tot
    def g_mp(Lfun, u, h=mp.mpf("1e-12")):
        return (Lfun(u + h) - Lfun(u - h)) / (2 * h * Lfun(u))
    errs = []
    for s in (0.06 + 2.0j, 0.09 + 8.0j):
        u = mp.mpc(0.5 + s.real, s.imag)
        gm = g_mp(L_modN_mp, u)
        gp = A.g_imprim_vec(s, CHI)[i0]
        errs.append(float(abs(complex(gm) - gp) / abs(complex(gm))))
    out["V3_mpmath_vs_hurwitz_g_imprim_max_rel_err"] = max(errs)

    # ---------- V4: e_chi series
    u = mp.mpc(0.5 + 0.06 + 2.0j)
    for i0b in (0, 1, 5, 17):
        c = complex(CHI[i0b, 1])
        ser = sum(c ** k * 2.0 ** (-k * complex(u)) for k in range(1, 400))
        ser *= math.log(2.0)
        clo = c * math.log(2.0) / (2.0 ** complex(u) - c)
        out.setdefault("V4_e_chi_series_absdiff", []).append(abs(ser - clo))
    out["V4_e_chi_series_absdiff"] = float(max(out["V4_e_chi_series_absdiff"]))

    # ---------- V5: project ll_core.g_chi == our g_prim ?
    errs = []
    for s in (0.06 + 2.0j, 0.125 - 1.3j, 0.09 + 8.0j):
        gproj = np.array([LC.g_chi(s, P, CHI[i:i+1])[0] for i in range(len(CHI))])
        gmine = A.g_prim_vec(s, CHI)
        errs.append(float(np.max(np.abs(gproj - gmine) / np.abs(gmine))))
    out["V5_llcore_g_chi_vs_our_g_prim_max_rel_err"] = max(errs)

    # size of the e_chi correction
    s = 0.06 + 2.0j
    e = A.e_chi_vec(0.5 + s, CHI)
    gpr = A.g_prim_vec(s, CHI)
    out["e_chi_sample_abs_max"] = float(np.max(np.abs(e)))
    out["g_prim_sample_abs_median"] = float(np.median(np.abs(gpr)))
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, "verify_imprim.json"), "w"), indent=1)
    ok = (out["V1_factor_identity_max_rel_err"] < 1e-10 and
          out["V2_two_routes_g_imprim_max_rel_err"] < 1e-7 and
          out["V3_mpmath_vs_hurwitz_g_imprim_max_rel_err"] < 1e-8 and
          out["V4_e_chi_series_absdiff"] < 1e-12 and
          out["V5_llcore_g_chi_vs_our_g_prim_max_rel_err"] < 1e-7)
    print("VERDICT:", "PASS" if ok else "FAIL")
    return ok

if __name__ == "__main__":
    main()
