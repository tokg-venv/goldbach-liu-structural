
"""Probe: spectrum of the Gram matrix G_{chi psi} = <u_chi,u_psi>,
   u_chi(s) = (L'/L)(1/2+s,chi)/(1+s), on the two lines of a strip.

Question: is ||P_N|| = (2/phi) lambda_max(G) much smaller than the paper's
trace bound (2/phi) tr G ?   (tr G = sum_chi ||u_chi||^2.)
"""
import numpy as np, math, json, sys
from hurwitz import hurwitz, hurwitz_d

def primitive_root(p):
    def order(g):
        o, x = 1, g
        while x != 1:
            x = (x * g) % p; o += 1
        return o
    for g in range(2, p):
        if order(g) == p - 1:
            return g
    raise RuntimeError

def char_matrix(p):
    g = primitive_root(p)
    logt = np.zeros(p, dtype=np.int64)
    x = 1
    for k in range(p - 1):
        logt[x] = k; x = (x * g) % p
    js = [j for j in range(p - 1) if j % 2 == 1]      # odd characters
    a = np.arange(1, p)
    CHI = np.exp(2j * np.pi * np.outer(js, logt[a]) / (p - 1))
    return CHI, js

def gram(p, sigmas=(0.06, 0.125), T=30.0, dt=0.02):
    CHI, js = char_matrix(p)
    nch = len(js)
    av = np.arange(1, p) / p
    nsig = len(sigmas)
    nt = int(round(2 * T / dt)) + 1
    ts = np.linspace(-T, T, nt)
    U = np.zeros((nch, nsig * nt), dtype=np.complex128)
    col = 0
    for sig in sigmas:
        for t in ts:
            s = complex(0.5 + sig, t)
            Z = hurwitz(s, av)
            Zd = hurwitz_d(s, av)
            L = (p ** (-s)) * (CHI @ Z)
            Lp = (p ** (-s)) * (CHI @ Zd) - math.log(p) * L
            U[:, col] = (Lp / L) / (1 + 0.5 + sig + 1j * t)
            col += 1
    w = np.full(U.shape[1], dt)
    G = (U * w) @ U.conj().T
    ev = np.linalg.eigvalsh(G)[::-1]
    return dict(p=p, nch=nch, tr=float(np.trace(G).real), lmax=float(ev[0].real),
                evs=[float(x.real) for x in ev[:20]],
                effrank=float((ev.sum() ** 2) / (ev ** 2).sum()),
                diag_mean=float(np.mean(np.diag(G)).real),
                offdiag_rms=float(np.sqrt((np.abs(G) ** 2).sum() - (np.abs(np.diag(G)) ** 2).sum()) / (nch * (nch - 1))))

if __name__ == "__main__":
    out = []
    for p in [97, 199]:
        r = gram(p)
        phi = p - 1
        print(f"p={p} N=2p={2*p} chars={r['nch']}  trG={r['tr']:.3f}  lmax={r['lmax']:.3f} "
              f"lmax/tr={r['lmax']/r['tr']:.4f}  effrank={r['effrank']:.1f}/{r['nch']}  "
              f"diag={r['diag_mean']:.2f} offrms={r['offdiag_rms']:.2f}")
        print(f"   ||P||={(2/phi)*r['lmax']:.3f}  tr-bound={(2/phi)*r['tr']:.3f}   top evs={['%.2f'%x for x in r['evs'][:5]]}")
        out.append(r)
    json.dump(out, open('gram_probe.json', 'w'))
