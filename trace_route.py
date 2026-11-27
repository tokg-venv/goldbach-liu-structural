
"""Trace route: build the 48x48 Gram matrix G of h_chi = g_chi/(1+s) (PAPER convention),
   then test the weighted-average criterion  (2/phi)*tr(G^2)/tr(G) >= c."""
import numpy as np, math, json
import ll_core as L

N, p = 194, 97
alpha, beta = 0.06, 0.125

def build(T, dt):
    ts = np.arange(-T, T+dt/2, dt)
    CHI, js = L.char_table(p)
    c2 = CHI[:, 1]
    G = np.zeros((len(CHI), len(CHI)), dtype=complex)
    for sig in (alpha, beta):
        w = dt/((1+sig)**2 + ts**2)                  # 1/|1+s|^2
        for kk, t in enumerate(ts):
            s = sig + 1j*t
            g = L.g_chi(s, p, CHI) + c2*math.log(2.0)/(2.0**s - c2)   # paper convention
            G += w[kk]*np.outer(g, np.conj(g))
    return G

def report(G, tag):
    d = np.real(np.diag(G))
    tr = float(np.sum(d))
    tr2 = float(np.sum(np.abs(G)**2))
    lam = np.linalg.eigvalsh(G)
    lam = lam[::-1]
    print(f"[{tag}] tr(G)={tr:12.4f}  ||G||_HS^2={tr2:14.4f}  ratio=tr2/tr={tr2/tr:10.4f}  "
          f"needed=134.9  ok={tr2/tr>=134.9}  lam_max={lam[0]:10.3f}  |P|=(2/phi)lam_max={2/96*lam[0]:.4f}", flush=True)
    print(f"        diag: min={d.min():.3f} med={np.median(d):.3f} max={d.max():.3f}", flush=True)
    return dict(tr=tr, tr2=tr2, ratio=tr2/tr, lam_max=float(lam[0]), diag=d.tolist())

if __name__ == "__main__":
    out = {}
    for T, dt in [(10.0, 0.03), (20.0, 0.02)]:
        G = build(T, dt)
        out[f"T{T}_dt{dt}"] = report(G, f"T={T} dt={dt}")
    json.dump(out, open("trace_route.json","w"), indent=1)
