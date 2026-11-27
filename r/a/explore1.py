"""Quick scan: <K h,h>/||h||^2 for modulated Gaussians h_c(t)=e^{c*xi} e^{i xi t} e^{-(t/w)^2}.
Checks the resonance picture: the K_N symbol carries a phase exp(i(t-u) log(pi/N))."""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K

def build_symbols(rhos, lags, N):
    out = {}
    for rho in rhos:
        out[round(rho, 12)] = K.ksymbol(rho, lags, N)
    return out

def quadK_lines(h_lines, sigs, ts, syms, keys):
    dt = ts[1] - ts[0]; M = len(ts)
    lags = ts[:, None] - ts[None, :]
    Q = 0.0 + 0j
    for a, sa in enumerate(sigs):
        for b, sb in enumerate(sigs):
            rho = sa + sb
            src = syms[keys[rho]]
            Hb = src[(np.arange(M)[:, None] - np.arange(M)[None, :]) + (M - 1)]
            Dc = K.X1(sa + 1j * ts) / (1.0 + sa + 1j * ts)
            Dz = K.X1(sb + 1j * ts) / (1.0 + sb + 1j * ts)
            Q += dt * dt * (np.conj(h_lines[a]) * Dc) @ Hb @ (h_lines[b] * np.conj(Dz))
    return Q

def main():
    N = 194; alpha, beta = 0.06, 0.125
    T, dt = 10.0, 0.02
    ts = np.arange(-T, T + dt / 2, dt)
    sigs = (alpha, beta)
    keys = {2*alpha: 2*alpha, alpha+beta: alpha+beta, 2*beta: 2*beta}
    lags = np.arange(-(len(ts)-1), len(ts)) * dt
    print("building symbols ...", flush=True)
    syms = build_symbols((2*alpha, alpha+beta, 2*beta), lags, N)
    L = math.log(math.pi / N)
    print(f"N={N} alpha={alpha} beta={beta} T={T} dt={dt}  log(pi/N)={L:.4f}  log(N/2)={math.log(N/2):.4f}")

    def run(xi, w, tag=""):
        hs = [np.exp(sig * xi) * np.exp(1j * xi * ts) * np.exp(-(ts / w) ** 2) for sig in sigs]
        nrm2 = dt * sum(np.sum(np.abs(h) ** 2) for h in hs)
        Q = quadK_lines(hs, sigs, ts, syms, keys)
        lam = Q.real / nrm2
        print(f"  {tag:10s} xi={xi:7.3f} w={w:4.1f}  <K>={Q.real:+.6e} (imag {Q.imag:+.1e})  ||h||^2={nrm2:.4f}  lambda={lam:+.6e}", flush=True)
        return lam

    print("=== reference: width-1 Gaussian, xi=0 (compare rig/s -5.8e-5) ===")
    run(0.0, 1.0, "ref")
    print("=== frequency scan (w=2.5) ===")
    for xi in [0.0, -1.0, -2.0, -3.0, -3.5, -4.0, -4.12, -4.5]:
        run(xi, 2.5, "xfreq")
    print("=== width scan at xi=log(pi/N) ===")
    for w in [0.8, 1.2, 1.6, 2.0, 2.5, 3.0, 4.0, 6.0]:
        run(L, w, "width")

if __name__ == "__main__":
    main()
