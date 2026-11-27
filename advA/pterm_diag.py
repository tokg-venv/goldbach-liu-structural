"""advA/pterm_diag.py -- P-term discretisation floor: P(dt,T=80) vs Theta_P (exact combinatorial).
If P-TP decreases with decreasing dt at fixed T, the identity residual is operator discretisation,
not a formula mismatch.
"""
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_adv as A

N = 194; alpha, beta = 0.06, 0.125
CONFIGS = {
    "main":   (0.10, 0.40, 0.50, 2.50),
    "b201":   (0.20, 0.50, 0.60, 1.51),
    "b250":   (0.30, 0.60, 0.80, 1.90),
    "b360":   (0.30, 0.60, 1.50, 3.00),
}
T = 80.0
Lam = A.sieve_lam(int(3.1 * N) + 10 * N + 10)
TP = {}
for name, (af, bf, ag, bg) in CONFIGS.items():
    f = A.Bump(N, af, bf); g = A.Bump(N, ag, bg)
    TP[name] = A.rhs(f, g, N, Lam=Lam, return_parts=True)["TP"]
    print("config %-6s TP=%+.10e" % (name, TP[name]), flush=True)

for dt in (0.05, 0.025):
    s, ts, M = A.make_grid(alpha, beta, T, dt)
    t0 = time.time()
    gmat, phiN = A.gmat(N, s)
    d = 1.0 / (1.0 + s)
    B = gmat * d[:, None]
    print("--- dt=%.4f M=%d gmat %.1fs ---" % (dt, M, time.time() - t0), flush=True)
    for name, (af, bf, ag, bg) in CONFIGS.items():
        f = A.Bump(N, af, bf); g = A.Bump(N, ag, bg)
        for np_ in (400, 900):
            vf = A.riesz_vec(f, N, alpha, beta, ts, npanel=np_)
            vg = A.riesz_vec(g, N, alpha, beta, ts, npanel=np_)
            X = B.T @ np.conj(vf.ravel()); Y = B.conj().T @ vg.ravel()
            P = (dt * dt) * ((2.0 / phiN) * np.sum(X * Y)).real
            if np_ == 400:
                line = "  %-6s P(400)-TP=%+.3e" % (name, P - TP[name])
            else:
                line += "   P(900)-TP=%+.3e" % (P - TP[name])
        print(line, flush=True)
print("DONE", flush=True)
