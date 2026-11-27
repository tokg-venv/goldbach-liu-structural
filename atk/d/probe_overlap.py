"""atk/d/probe_overlap.py -- W = D+K spectrum, and eigen-alignment (why the reverse triangle is hard)."""
import sys, os
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
z = np.load(os.path.join(ROOT,"rig","s3","op.npz"))
MP, MD, MK, MT = z["MP"], z["MD"], z["MK"], z["MT"]
def herm(A): return (A+A.conj().T)/2
def top(A, k=3):
    ev, V = np.linalg.eigh(herm(A))
    idx = np.argsort(-ev)[:k]
    return ev[idx], V[:, idx]
MW = MD + MK
print("W = D+K: ||W|| =", float(np.max(np.abs(np.linalg.eigvalsh(herm(MW))))),
      " lambda_max =", float(np.max(np.linalg.eigvalsh(herm(MW)))),
      " lambda_min =", float(np.min(np.linalg.eigvalsh(herm(MW)))),
      " tr =", float(np.trace(herm(MW)).real))
evP, VP = top(MP); evW, VW = top(MW); evT, VT = top(MT)
print("||P||=%.4f  ||W||=%.4f  ||P||-||W||=%.4f   ||T||=%.4f" % (evP[0], np.max(np.abs(np.linalg.eigvalsh(herm(MW)))), evP[0]-np.max(np.abs(np.linalg.eigvalsh(herm(MW)))), evT[0]))
print("top-3 eigenvalues of P :", np.round(evP,4))
print("top-3 eigenvalues of W :", np.round(evW,4))
print("top-3 eigenvalues of T :", np.round(evT,4))
def ov(a,b): return float(abs(np.vdot(a,b))/(np.linalg.norm(a)*np.linalg.norm(b)))
print("|<vP1,vW1>| =", ov(VP[:,0],VW[:,0]), " |<vP1,vT1>| =", ov(VP[:,0],VT[:,0]), " |<vW1,vT1>| =", ov(VW[:,0],VT[:,0]))
# Rayleigh of T on top P and top W eigenvectors
for nm, V in [("topP",VP[:,0]),("topW",VW[:,0]),("topT",VT[:,0])]:
    r = float(np.vdot(V, MT@V).real/np.vdot(V,V).real)
    p = float(np.vdot(V, MP@V).real/np.vdot(V,V).real)
    w = float(np.vdot(V, MW@V).real/np.vdot(V,V).real)
    print(f"  {nm}: <T>={r:+.4f} <P>={p:+.4f} <W>={w:+.4f}  <P>-<W>={p-w:+.4f}")
