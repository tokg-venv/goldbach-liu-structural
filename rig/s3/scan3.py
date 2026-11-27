
"""rig/s3/scan3.py -- best directions in the span of the 48 character vectors A_chi; P/D/K eigenvectors."""
import sys, os, json, math
import numpy as np
from scipy.linalg import eigh
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT,'rig','s3')
Z = np.load(os.path.join(OUT,'op.npz'))
MT,MP,MD,MK = Z['MT'],Z['MP'],Z['MD'],Z['MK']; A=Z['A']; ts=Z['ts']; dt=float(Z['dt'])
M=len(ts); n=MT.shape[0]
def ray(v):
    nv=float(np.vdot(v,v).real)
    return dict(ray=float(np.vdot(v,MT@v).real/nv),P=float(np.vdot(v,MP@v).real/nv),
                D=float(np.vdot(v,MD@v).real/nv),K=float(np.vdot(v,MK@v).real/nv),nrm2=nv)
res={}
# --- best direction inside span(A) (collective character combination) ---
G = A.conj() @ A.T            # (48,48) Gram of the A_chi  (h^H h)
At = A.conj()                 # (48,n), rows
S = At @ MT @ A.T             # (48,48)
ev, U = eigh(S, G)
print('== best R inside span{A_chi} (collective character combinations) ==', flush=True)
for j in range(1,6):
    c = U[:,-j]; v = c @ A
    d = ray(v); d['eig']=float(ev[-j])
    print(f'  j={j}: R={d["ray"]:+.4f}  P={d["P"]:.4f} D={d["D"]:.4f} K={d["K"]:+.3e}', flush=True)
    res.setdefault('spanA',[]).append(d)
# --- decomposition quality: how much of ||T|| lives in span(A) ---
evT,V = eigh(MT, subset_by_index=[n-3,n-1])
Q,_ = np.linalg.qr(A.T)     # orthonormal basis of span(A) (n,48)
print('\n== fraction of top T-eigenvector energy inside span{A_chi} ==', flush=True)
for j in range(3):
    v = V[:,j]; inside = np.linalg.norm(Q.conj().T @ v)**2
    d = ray(v); d['eig']=float(evT[j]); d['inside_spanA']=float(inside)
    print(f'  eig {evT[j]:+.4f}: ||P_A v||^2/||v||^2 = {inside:.3f}', flush=True)
    res.setdefault('eigvec_span',[]).append(d)
# --- P and D top eigenvectors: R of T ---
for nm, Mx in (('P',MP),('D',MD),('K',MK)):
    e,Vx = eigh(Mx, subset_by_index=[n-3,n-1])
    print(f'\n== eigenvectors of {nm} (top eigenvalues) ==', flush=True)
    for j in range(3):
        v=Vx[:,j]; d=ray(v); d['eig']=float(e[j])
        print(f'  {nm}-eig {e[j]:+.4f}:  T-ray={d["ray"]:+.4f} P={d["P"]:.4f} D={d["D"]:.4f} K={d["K"]:+.3e}', flush=True)
        res.setdefault('eig_'+nm,[]).append(d)
json.dump(res, open(os.path.join(OUT,'scan3.json'),'w'), indent=1)
print('\nSAVED scan3.json', flush=True)
