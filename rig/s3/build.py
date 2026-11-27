
"""rig/s3/build.py -- build paper-caliber discrete Li-Liu operator (N=194) and save it.

Paper caliber (audit A): g_chi = g_prim + e_chi(1/2+s),  e_chi(u)=chi(2)log2/(2^u-chi(2)).
Uses routeb/toperator.py for the D/K blocks and the P low-rank part; only A is replaced.
"""
import sys, os, math, json, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'audit','a')); sys.path.insert(0, os.path.join(ROOT,'audit','b'))
import ll_core as lc
import num_core as nc
from toperator import Op
import g_imprim as gi
import audit_lib as al

OUT = os.path.join(ROOT,'rig','s3')

def build(alpha=0.06, T=10.0, beta=0.125):
    t0 = time.time()
    op = Op(N=194, alpha=alpha, beta=beta, T=T, dt=alpha/2.0)
    s = op.s_grid(); n = op.Mtot; M = op.M
    print(f'op built {time.time()-t0:.1f}s  n={n} M={M} dt={op.dt}', flush=True)
    # --- paper-caliber g_chi on the grid (vectorised analytic-derivative Hurwitz)
    t0 = time.time()
    G = gi.g_imprim_grid(s)              # (48,n)
    A = G/(1.0+s)[None,:]                # A[chi,i] = g_chi(s_i)/(1+s_i)
    print(f'g_imprim_grid {time.time()-t0:.1f}s', flush=True)
    # --- cross-check caliber at a few grid points (3 independent paths)
    idx = [0, M//3, 2*M//3, n-1]
    chk = []
    CHI = op.CHI
    for i in idx:
        gp = al.g_imprim_vec(s[i], CHI)[:4]          # finite-difference path
        gd = gi.g_imprim_direct(np.array([s[i]]))[0][:4]  # mod-194 Hurwitz path
        gg = G[:4,i]
        chk.append(dict(i=int(i), s=[float(s[i].real),float(s[i].imag)],
                        reldiff_fd=float(np.max(np.abs(gg-gp)/np.abs(gp))),
                        reldiff_direct=float(np.max(np.abs(gg-gd)/np.abs(gd)))))
    print('caliber checks:', json.dumps(chk), flush=True)
    # --- blocks
    t0 = time.time()
    MP = op.P_part(A)
    MD = np.zeros((n,n), np.complex128); MK = np.zeros((n,n), np.complex128)
    for a in (0,1):
        for b in (0,1):
            sl = slice(a*M,(a+1)*M); sr = slice(b*M,(b+1)*M)
            MD[sl,sr] = op.D_block(a,b)
            MK[sl,sr] = op.K_block(a,b)
    print(f'blocks {time.time()-t0:.1f}s', flush=True)
    dt = op.dt
    MT  = dt*(MP - MD - MK)
    MP  = dt*MP; MD = dt*MD; MK = dt*MK
    herm = float(np.linalg.norm(MT-MT.conj().T)/np.linalg.norm(MT))
    print(f'hermiticity ||T-T^H||/||T|| = {herm:.2e}', flush=True)
    np.savez_compressed(os.path.join(OUT,'op.npz'), MT=MT, MP=MP, MD=MD, MK=MK, A=A,
                        ts=op.t, sig=np.array([alpha,beta]), dt=dt, alpha=alpha, T=T)
    meta = dict(alpha=alpha, T=T, dt=dt, M=M, n=n, herm=herm, checks=chk)
    json.dump(meta, open(os.path.join(OUT,'op_meta.json'),'w'), indent=1)
    print('saved', flush=True)

if __name__ == '__main__':
    build()
