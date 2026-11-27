"""atk/a/route_check.py -- 全部报告数字的复现脚本 (task-23).

读 rig/s3/op.npz (N=194, alpha=0.06, T=10, dt=0.03, 论文口径 g_imprim)。
输出: atk/a/route_check.json
  1) G = dt * A A^H, tr(G), tr(G^2), (2/phi)tr(G^2)/tr(G), 对角项下界
  2) 每个 chi 的 P,D,K,R 与 sup_chi(D+K)
  3) 48 维压缩 M48 = A^* M A^T 的广义谱 (P,D,K,T,D+K)
  4) Gershgorin / all-ones 测试向量 / 迹平均
"""
import numpy as np, json, os
from scipy.linalg import eigh
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
A = Z['A']; dt = float(Z['dt']); phi = 96.0
MP, MD, MK, MT = Z['MP'], Z['MD'], Z['MK'], Z['MT']
res = {}

# ---------- 1) Gram traces ----------
G = dt*(A@A.conj().T)
tr = float(np.trace(G).real); tr2 = float(np.trace(G@G).real)
Dg = np.diag(G).real
diag_sum = float((Dg**2).sum())
res['gram'] = dict(tr=tr, tr2=tr2, ratio=tr2/tr,
                   weighted=(2.0/phi)*tr2/tr, thr_p=2.81, thr_ratio=2.81*phi/2.0,
                   diagonal_only_ratio=diag_sum/tr,
                   diagonal_only_weighted=(2.0/phi)*diag_sum/tr,
                   offdiag_ratio=(tr2-diag_sum)/tr,
                   margin_P=(2.0/phi)*tr2/tr/2.81,
                   G_eig_top=[float(x) for x in np.linalg.eigvalsh(G)[::-1][:6]])

# ---------- 2) per-chi decomposition ----------
rows = []
for c in range(48):
    v = A[c]; nv = float(np.vdot(v,v).real)
    p = float(np.vdot(v,MP@v).real)/nv
    d = float(np.vdot(v,MD@v).real)/nv
    k = float(np.vdot(v,MK@v).real)/nv
    rows.append(dict(chi=c, P=p, D=d, K=k, T=p-d-k, norm2=float(Dg[c]), rch=(2.0/phi)*(G@G)[c,c].real/Dg[c]))
supDK = max(r['D']+r['K'] for r in rows)
w = Dg
res['perchi'] = dict(rows=rows,
    P_min=min(r['P'] for r in rows), P_max=max(r['P'] for r in rows),
    DK_sup=supDK, DK_chi=int(np.argmax([r['D']+r['K'] for r in rows])),
    R_min=min(r['T'] for r in rows), R_max=max(r['T'] for r in rows),
    R_chi_max=int(np.argmax([r['T'] for r in rows])),
    all_R_positive=bool(min(r['T'] for r in rows) > 0),
    weighted_P=float((w*np.array([r['P'] for r in rows])).sum()/w.sum()),
    weighted_DK=float((w*np.array([r['D']+r['K'] for r in rows])).sum()/w.sum()),
    weighted_R=float((w*np.array([r['T'] for r in rows])).sum()/w.sum()),
    gap_avg_minus_supDK=float((2.0/phi)*tr2/tr - supDK))
assert abs(res['perchi']['weighted_P'] - res['gram']['weighted']) < 1e-8

# ---------- 3) 48-dim compression ----------
Gp = A.conj()@A.T
M48 = {n: (A.conj()@Mx@A.T) for n, Mx in (('T',MT),('P',MP),('D',MD),('K',MK))}
spec = {}
for n in ('P','D','K','T'):
    lam = eigh(M48[n], Gp, eigvals_only=True)
    spec[n] = dict(top=[float(x) for x in lam[::-1][:6]], bot=[float(x) for x in lam[:3]])
lamDK = eigh(M48['D']+M48['K'], Gp, eigvals_only=True)
res['gen'] = dict(spec=spec, DK_top=[float(x) for x in lamDK[::-1][:6]],
                  DK_max=float(lamDK[-1]),
                  unit_avg=float(np.trace(M48['T']).real/np.trace(Gp).real),
                  unit_Pavg=float(np.trace(M48['P']).real/np.trace(Gp).real),
                  unit_DKavg=float(np.trace(M48['D']+M48['K']).real/np.trace(Gp).real))

def R_of(c):
    return float((c.conj()@M48['T']@c).real/(c.conj()@Gp@c).real)
def comp(c):
    den = float((c.conj()@Gp@c).real)
    return {n: float((c.conj()@M48[n]@c).real/den) for n in M48}
ones = np.ones(48, dtype=complex)
lam, U = eigh(M48['T'], Gp)
res['tests'] = dict(R_ones=R_of(ones), comp_ones=comp(ones),
                    R_topeig=R_of(U[:,-1]),
                    unit_trace_avg=float(np.trace(M48['T']).real/np.trace(Gp).real),
                    genlam_top=[float(x) for x in lam[::-1][:6]])
# Gershgorin on whitened form
wg, Vg = np.linalg.eigh(Gp)
Gis = Vg@np.diag(wg**-0.5)
Mstd = Gis.conj().T@M48['T']@Gis
dg = np.diag(Mstd).real; off = np.abs(Mstd-np.diag(np.diag(Mstd))).sum(axis=1)
res['gersh'] = dict(lower=float((dg-off).max()), upper=float((dg+off).max()),
                    diag_min=float(dg.min()), diag_max=float(dg.max()))
json.dump(res, open(os.path.join(ROOT,'atk','a','route_check.json'),'w'), indent=1)
print(json.dumps({k: (v if k!='perchi' else 'saved') for k,v in res.items()}, indent=1)[:200])
print('SAVED atk/a/route_check.json')
