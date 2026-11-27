"""audit/b/part1_dk.py -- reproduce the route-a <D>+<K> identity (g_chi-independent).

The kernels D_N(w) and K_N(s,zbar) do NOT contain g_chi: they are fixed arithmetic /
Beta-model objects.  Therefore the route-a number

    <D_N v_N, v_N> + <K_N v_N, v_N>  vs  D(N) - c_phi S(N) = 0.200279102558

is unaffected by the primitive/imprimitive convention issue, and re-running the
validated stable implementation is a direct reproducibility check.

Uses audit/b/ref/routea/{verify_thm71, riesz, fastzeta, toperator}.py (read-only copies).
"""
import sys, os, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(HERE, "ref", "routea"))
import verify_thm71 as V

if __name__ == "__main__":
    Ts = [float(x) for x in (sys.argv[1:] or ["40", "60"])]
    ar = V.arithmetic(194, "sin4")
    out = dict(arithmetic={k: float(v) for k, v in ar.items()}, runs=[])
    print("arithmetic:", json.dumps(out["arithmetic"], indent=1), flush=True)
    for T in Ts:
        t0 = time.time()
        r = V.run_Kdirect(N=194, alpha=0.06, beta=0.125, kind="sin4", T=T, dt=0.02)
        row = dict(T=T, dt=r["dt"], Nt=r["Nt"], D=r["D"], K=r["K"], DK=r["DK"],
                   target=ar["DminuscS"], reldev=(r["DK"] - ar["DminuscS"]) / ar["DminuscS"],
                   sec=time.time() - t0)
        out["runs"].append(row)
        print(json.dumps(row), flush=True)
        json.dump(out, open(os.path.join(HERE, "part1_dk.json"), "w"), indent=1)
    print("DONE")
