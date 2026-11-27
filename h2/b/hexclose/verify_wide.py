"""h2/b/hexclose/verify_wide.py -- independent verification of the variational Q_max for WIDE b supports.

Constructs the optimal g from the Green representers, then recomputes
  A = (1/N) sum_{(m,N)=1} Lam(m) b(m) [g(1+m/N)Lam(N+m) - g(1-m/N)Lam(N-m)]
and ||v_g|| by finite differences, giving Q_constructed = |A|/(||v_f|| ||v_g||).
Compares with the Green-kernel formula Q_formula.  (Generalises h2/d/opt_acc, which hardcoded b in [M,2M].)
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'h2', 'd'))
import opt_g as OG
from certify.riesz_f import FFun, bump_b, norm_formula


def check(N, a_g, b_g, blo, bhi, Lam):
    alpha = 1.0 / math.log(N)
    o = OG.q_opt(N, 0.5 * (blo + bhi), alpha, 0.125, a_g, b_g, Lam, blo=blo, bhi=bhi)
    G, P, C, Qp, Cq = o['G'], o['P'], o['C'], o['Qp'], o['Cq']
    aa = C * np.sqrt(P); bb = Cq * np.sqrt(Qp); c = o['cross'] / o['jj']

    def psi(u):
        u = np.atleast_1d(np.asarray(u, float))
        return G.K(u, P) @ aa - c * (G.K(u, Qp) @ bb)

    uu = np.linspace(a_g, b_g, 20001)
    gv = np.sqrt(uu) * psi(uu)
    # direct arithmetic sum over m in the b support
    m_lo, m_hi = int(math.ceil(blo)), int(math.floor(bhi))
    ms = np.arange(m_lo, m_hi + 1)
    ms = ms[(np.gcd(ms, N) == 1)]
    bv = bump_b(ms.astype(float), blo, bhi)
    keep = bv > 0; ms, bv = ms[keep], bv[keep]
    u1 = 1.0 + ms / N; u2 = 1.0 - ms / N
    g1 = np.interp(u1, uu, gv); g2 = np.interp(u2, uu, gv)
    A = float(np.sum(Lam[ms] * bv * (g1 * Lam[N + ms] - g2 * Lam[N - ms])) / N)
    h = uu[1] - uu[0]
    dpsi = np.gradient(psi(uu), h)
    W = OG.Wfun(N, alpha, 0.125)
    E = float(np.trapezoid(W(uu) * dpsi ** 2, uu) / (2 * math.pi))
    Qc = abs(A) / (o['nf'] * math.sqrt(E))
    return dict(N=N, blo=blo, bhi=bhi, atoms=int(len(ms)), Q_formula=o['Q'], Q_constructed=Qc,
                ratio=Qc / o['Q'] if o['Q'] else None, nf=o['nf'], ng=math.sqrt(E), A=A)


if __name__ == '__main__':
    cases = [(30030, 0.1005, 1.8995, 3.0, 3003.0), (30030, 0.1005, 1.8995, 300.3, 3003.0),
             (30030, 0.8, 1.2, 3.0, 3003.0), (2986, 0.1005, 1.8995, 3.0, 298.6),
             (22054, 0.1005, 1.8995, 3.0, 2205.4)]
    out = []
    for N, ag, bg, blo, bhi in cases:
        Lam, _ = OG.sieve_Lambda(int(1.2 * N) + 10)
        r = check(N, ag, bg, blo, bhi, Lam)
        out.append(r)
        print(f"N={N:6d} b=[{blo:.1f},{bhi:.1f}] g=({ag},{bg}) atoms={r['atoms']:4d} "
              f"Q_formula={r['Q_formula']:.6f} Q_constructed={r['Q_constructed']:.6f} ratio={r['ratio']:.5f}", flush=True)
    op = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'verify_wide.json')
    os.makedirs(os.path.dirname(op), exist_ok=True)
    json.dump(out, open(op, 'w'), indent=1, default=float)
    print('saved', op)
