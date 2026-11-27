"""Scan of the optimal band-limited Rayleigh quotient  lambda = <K h,h>/||h||^2
over N in {194,262,382} and alpha in {0.04,0.06,0.08,0.10}, plus T/dt stability."""
import sys, os, math, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import opt_l2 as OL

def best_lam(N, alpha, beta=0.125, T=8.0, dt=0.025, nxi=240):
    r = OL.run(N=N, alpha=alpha, beta=beta, T=T, dt=dt, nxi=nxi, verbose=False)
    j = r['order'][0]
    lam = float(r['ev'][j].real)
    psi = r['evec'][:, j] / r['w']
    p2 = np.abs(psi) ** 2 * r['w']
    mean = float(np.sum(r['xi'] * p2) / np.sum(p2))
    var = float(np.sum((r['xi'] - mean) ** 2 * p2) / np.sum(p2))
    return dict(N=N, alpha=alpha, T=T, dt=dt, lam=lam, mean=mean, rms=math.sqrt(var),
                Xi=float(r['Xi']), psi=psi, xi=r['xi'], w=r['w'], beta=beta)

if __name__ == "__main__":
    out = []
    print("=== N x alpha scan (T=8, dt=0.025, nxi=240) ===", flush=True)
    for N in (194, 262, 382):
        for alpha in (0.04, 0.06, 0.08, 0.10):
            r = best_lam(N, alpha)
            out.append({k: r[k] for k in ('N', 'alpha', 'T', 'dt', 'lam', 'mean', 'rms', 'Xi')})
            print(f"  N={N:4d} alpha={alpha:.2f}  lambda={r['lam']:+.5f}  |psi|^2 mean xi={r['mean']:+.4f} rms={r['rms']:.3f}  Xi={r['Xi']:.4f}", flush=True)
    print("=== stability (N=194, alpha=0.06) ===", flush=True)
    for (T, dt) in [(6.0, 0.03), (8.0, 0.025), (10.0, 0.02), (12.0, 0.017)]:
        r = best_lam(194, 0.06, T=T, dt=dt)
        out.append({k: r[k] for k in ('N', 'alpha', 'T', 'dt', 'lam', 'mean', 'rms', 'Xi')})
        print(f"  T={T:4.1f} dt={dt:.3f}  lambda={r['lam']:+.5f}  mean xi={r['mean']:+.4f}", flush=True)
    # save best psi for N=194
    r = best_lam(194, 0.06)
    np.savez("r/a/opt_l2_best_194.npz", xi=r['xi'], psi=r['psi'], lam=r['lam'], N=194,
             alpha=0.06, beta=0.125, T=r['T'], dt=r['dt'], Xi=r['Xi'])
    json.dump(out, open("r/a/scan.json", "w"), indent=1)
    print("saved r/a/scan.json")
