"""atk/c/verify_cert.py -- independent re-derivation of the certificate bound via matrix-free matvec.

Rebuilds the corrected discrete operator (pipeline A: g_prim+e_chi, corrected log P_N, default D_N)
and evaluates ||M x||/||x|| for the explicit vector x = sum_chi cr[chi] a_chi stored in the
certificate, using Op.matvec (a completely different code path from the F0 = M A^T product).
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for d in (ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'audit','a'), os.path.join(ROOT,'atk','c')):
    if d not in sys.path: sys.path.insert(0, d)
import ll_core as lc
import num_core as nc
from toperator import Op
import g_imprim as gi
from build_n2 import logPN_A

N = int(sys.argv[1]) if len(sys.argv) > 1 else 194
alpha = 0.06; T = 10.0
Z = np.load(os.path.join(ROOT, 'atk', 'c', f'cert2_N{N}.npz'), allow_pickle=False)
meta = json.loads(str(Z['meta'])); cr = Z['cr']; G = Z['G']; Aa_saved = Z['Aa']
op = Op(N=N, alpha=alpha, beta=0.125, T=T, dt=alpha/2.0)
s = op.s_grid()
Aa = gi.g_imprim_grid(s, p=N//2, CHI=op.CHI)/(1.0+s)[None, :]
K0 = {}
for key, rho in op.rhos.items():
    w = rho + 1j*op.lags*op.dt
    K0[key] = op.SN*np.exp(w*math.log(math.pi/N))*np.exp(logPN_A(w, N))*np.array([lc.zeta_c(1-ww) for ww in w])
op.Ksym = K0
op.setup(Aa)
print(f'[{N}] rebuilt operator; ||Aa-Aa_saved||_max={np.max(np.abs(Aa-Aa_saved)):.2e}', flush=True)
G2 = Aa.conj() @ Aa.T
x = Aa.T @ cr
nx = float(np.linalg.norm(x)); nx_G = math.sqrt(float(np.vdot(cr, G2 @ cr).real))
y = op.matvec(x); ny = float(np.linalg.norm(y))
bnd = ny/nx
print(f'[{N}] explicit vector x (from cr) : ||x||={nx:.12f} (Gram {nx_G:.12f})', flush=True)
print(f'[{N}] ||M x||/||x|| = {bnd:.12f}   (certificate table value {meta["bound_rounded"]:.12f})', flush=True)
print(f'[{N}] relative deviation = {abs(bnd-meta["bound_rounded"])/bnd:.2e}', flush=True)
# single-character check
j = 15 if N == 194 else (19 if N == 262 else 18)
e = np.zeros(G.shape[0], dtype=np.complex128); e[j] = 1.0
xs = Aa.T @ e; ys = op.matvec(xs)
bs = float(np.linalg.norm(ys)/np.linalg.norm(xs))
print(f'[{N}] single-character direction chi_index={j}: ||M x||/||x|| = {bs:.6f}', flush=True)
cert = bnd - meta['EF'] - 3e-11
print(f'[{N}] CERTIFIED (re-derived) ||T_N||_disc >= {cert:.9f}', flush=True)
out = dict(N=N, bound_recomputed=bnd, bound_table=meta['bound_rounded'],
           rel_dev=abs(bnd-meta['bound_rounded'])/bnd, single_char=bs, certified=cert,
           EF=meta['EF'], E2=meta['E2'])
json.dump(out, open(os.path.join(ROOT,'atk','c',f'verify_N{N}.json'),'w'), indent=1)
print('saved verify_N%d.json' % N)
