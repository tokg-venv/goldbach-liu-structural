"""atk/a/trace_scan.py -- 48-dim Gram trace test for the weighted-average route (paper caliber).

Computes, for the paper-caliber g_chi = g_prim + e_chi (audit/a implementation):
  G_{psi chi} = dt * sum_i a_psi(s_i) conj(a_chi(s_i)),  a_chi = g_chi/(1+s)
  tr(G), tr(G^2), ratio tr(G^2)/tr(G), (2/phi)*ratio, diagonal-only ratio,
  per-chi row ratios r_chi=(G^2)_{chi chi}/G_{chi chi}.

Sufficient condition (weighted average, exact algebra):
  exists chi: (2/phi)(G^2)_{chi chi}/G_{chi chi} >= (2/phi) tr(G^2)/tr(G).
So if (2/phi)tr(G^2)/tr(G) >= c, the P-part target P_chi >= c is met for some chi.

Run:  ./.venv/bin/python atk/a/trace_scan.py
"""
import sys, os, json, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in (ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'audit','a'), os.path.join(ROOT,'audit','b')):
    sys.path.insert(0, p)
from toperator import Op
import g_imprim as gi

OUT = os.path.join(ROOT, 'atk', 'a')
PHI = 96.0  # p-1 for N=194

def build_A(alpha=0.06, T=10.0, beta=0.125):
    op = Op(N=194, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
    s = op.s_grid()
    t0 = time.time()
    Gg = gi.g_imprim_grid(s)             # (48, n)  paper caliber
    A = Gg/(1.0+s)[None, :]
    print('[build_A] alpha=%g T=%g n=%d  g_imprim_grid %.1fs' % (alpha, T, len(s), time.time()-t0), flush=True)
    return A, op

def traces(A, dt, phi=PHI):
    G = dt*(A@A.conj().T)
    Dg = np.diag(G).real.copy()
    tr = float(np.trace(G).real)
    G2 = G@G
    tr2 = float(np.trace(G2).real)
    r = np.diag(G2).real/Dg
    diag_sum = float((Dg**2).sum())
    d = dict(tr=tr, tr2=tr2,
             ratio=tr2/tr, weighted=(2.0/phi)*tr2/tr,
             diagonly_ratio=diag_sum/tr,
             offdiag_ratio=(tr2-diag_sum)/tr,
             r_max=float(r.max()), r_min=float(r.min()), chi_rmax=int(r.argmax()),
             P_max=(2.0/phi)*float(r.max()), P_min=(2.0/phi)*float(r.min()),
             G_diag_min=float(Dg.min()), G_diag_max=float(Dg.max()),
             G_eig_top=[float(x) for x in np.linalg.eigvalsh(G)[::-1][:6]])
    return G, d

if __name__ == '__main__':
    configs = [(0.06, 10.0), (0.10, 10.0), (0.06, 20.0)]
    res = {}
    for alpha, T in configs:
        key = 'alpha%g_T%g' % (alpha, T)
        t0 = time.time()
        A, op = build_A(alpha, T)
        G, d = traces(A, float(op.dt))
        res[key] = d
        np.save(os.path.join(OUT, 'G_%s.npy' % key), G)
        print(key, json.dumps({k: (round(v, 4) if isinstance(v, float) else v) for k, v in d.items() if k != 'G_eig_top'}), flush=True)
        print('   top G eigs:', np.round(d['G_eig_top'], 2), ' (%.1fs)' % (time.time()-t0), flush=True)
    json.dump(res, open(os.path.join(OUT, 'trace_scan.json'), 'w'), indent=1)
    print('SAVED trace_scan.json', flush=True)
