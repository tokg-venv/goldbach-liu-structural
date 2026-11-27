
import sys, os, json, math, time
import numpy as np
ROOT = os.getcwd()
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT, MP, MD, MK = Z['MT'], Z['MP'], Z['MD'], Z['MK']
ts = Z['ts']; dt = float(Z['dt']); alpha=float(Z['alpha']); T=float(Z['T'])
n = MT.shape[0]; M = len(ts)
print('n,M,dt,T,alpha=',n,M,dt,T,alpha, 't range', ts[0], ts[-1])

def make_basis(taus, w=3.0):
    phi = np.exp(-(ts/w)**2)
    U = np.zeros((n, len(taus)), dtype=complex)
    for k,tau in enumerate(taus):
        g = phi*np.exp(1j*tau*ts)
        U[:,k] = np.concatenate([g,g])
    return U

def whiten(U, tol=1e-7):
    G = U.conj().T @ U
    ev, V = np.linalg.eigh(G)
    keep = ev > tol*ev.max()
    print('gram eig range', ev.min(), ev.max(), 'keep', keep.sum(), 'of', len(ev))
    Winv = V[:,keep] @ np.diag(ev[keep]**-0.5) @ V[:,keep].conj().T
    Phi = U @ Winv
    return Phi, G, ev

for w in (3.0,):
    taus = np.arange(-6.0, 6.0001, 0.25)
    U = make_basis(taus, w)
    Phi, G, ev = whiten(U)
    print('basis built', Phi.shape)
    mats = {}
    for name,Mx in (('T',MT),('P',MP),('D',MD),('K',MK)):
        mats[name] = Phi.conj().T @ Mx @ Phi
    # aggregate by Delta = tau_k - tau_l
    kk = np.array(taus)
    Dmat = kk[:,None]-kk[None,:]
    print()
    print('=== aggregate |Xhat| vs Delta (max over pairs, and count) ===')
    print('Delta   max|T|   max|P|   max|D|   max|K|')
    for d in np.arange(-6,6.001,0.25):
        sel = np.abs(Dmat-d) < 1e-9
        if sel.sum()==0: continue
        vals = {nm: np.abs(mats[nm][sel]).max() for nm in mats}
        print(f'{d:+.2f}  {vals["T"]:.4e} {vals["P"]:.4e} {vals["D"]:.4e} {vals["K"]:.4e}  n={sel.sum()}')
    np.savez(os.path.join(ROOT,'r','hex','b','freq_map_w3.npz'), taus=taus, **{k:mats[k] for k in mats})
