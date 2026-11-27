"""h10/build.py -- rebuild the T_N operators (T=10/20, dt=0.1) for N = 2986/14002/30030.

口径 (task-55): paper g_chi via sprint/C pipeline; D_N = LC.D_N_grid(w_arr, N) DIRECT;
P_N Euler product; K_N in the validated (2.11) form; operator M = dt*sym(E/den).

Usage:
    ./.venv/bin/python h10/build.py                 # T=10, all three N
    ./.venv/bin/python h10/build.py --T 20          # T=20
    ./.venv/bin/python h10/build.py --Ns 2986 --T 10
"""
import sys, os, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import core

ap = argparse.ArgumentParser()
ap.add_argument("--Ns", default="2986,14002,30030")
ap.add_argument("--T", type=float, default=10.0)
ap.add_argument("--dt", type=float, default=0.1)
a = ap.parse_args()
for N in [int(x) for x in a.Ns.split(",") if x.strip()]:
    rec = core.build(N, T=a.T, dt=a.dt)
    fn = core.save(rec)
    np.save(os.path.join(core.DATA, "Ddirect_N%d.npy" % N), rec["Dflat"])
    print("saved", fn, flush=True)
