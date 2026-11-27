"""r/b/stability.py -- numerical-stability check of B_N at the reported optima:
variation of the finite-difference step h in g_chi, of the D_N evaluator, and of the P_N evaluator."""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT, "r", "b")):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import lib_ptval as L


def B_at(N, alpha, s, z, h=2e-5, Dmode='nc', Pmode='A', beta=0.125):
    p = N // 2
    CHI, _ = lc.char_table(p)
    SN = lc.S_ser(N)
    Delta = beta - alpha
    gs = L.g_paper(np.array([s]), p, CHI, h=h)[0]
    gz = L.g_paper(np.array([z]), p, CHI, h=h)[0]
    P = (2.0 / (p - 1.0)) * complex(np.dot(gs, np.conj(gz)))
    w = complex(s + np.conj(z))
    if Dmode == 'nc':
        D = complex(L.D_vec(np.array([w]), N)[0])
    else:
        D = lc.D_N(w, N)
    K = complex(L.K_split(np.array([s]), np.array([z]), SN, N, np.array([[w]]), use_B=(Pmode == 'B'))[0, 0])
    E = P - D - K
    fac = 4.0 * Delta * math.sqrt(max(math.sin(math.pi * (s.real - alpha) / Delta) *
                                      math.sin(math.pi * (z.real - alpha) / Delta), 0.0))
    return abs(E) * fac / (abs(1 + s) * abs(1 + z.conjugate())), dict(P=P, D=D, K=K, E=E)


if __name__ == '__main__':
    cases = [(194, 0.04, 0.065 + 0.10j, 0.065 + 0.10j),
             (1594, 0.04, 0.065 - 0.40j, 0.065 + 0.40j),
             (262, 0.04, 0.065 + 0.0j, 0.065 + 0.0j)]
    for N, al, s, z in cases:
        print(f"--- N={N} alpha={al} s={s:.3f} z={z:.3f}")
        base = None
        for tag, kw in [('default h=2e-5, D=nc, P=A', dict()),
                        ('h=1e-5', dict(h=1e-5)), ('h=4e-5', dict(h=4e-5)),
                        ('D=ll_core.D_N_grid', dict(Dmode='ll')),
                        ('P=independent logPN_B', dict(Pmode='B'))]:
            b, d = B_at(N, al, s, z, **kw)
            if base is None: base = b
            print(f"   {tag:26s}: B={b:.6f}  (rel dev {abs(b-base)/base:.2e})  |E|={abs(d['E']):.4f}  |P|={abs(d['P']):.4f} |D|={abs(d['D']):.4f} |K|={abs(d['K']):.4f}")
