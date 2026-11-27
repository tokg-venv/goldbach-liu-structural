
import sys, os, json, math
import numpy as np
ROOT = os.getcwd()
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT, MP, MD, MK = Z['MT'], Z['MP'], Z['MD'], Z['MK']
ts = Z['ts']; dt=float(Z['dt']); T=float(Z['T'])
n = MT.shape[0]; M = len(ts)
print('n,M,dt,T=',n,M,dt,T)

# smooth Hann^2 window on full [-T,T]
win = np.cos(np.pi*ts/(2*T))**2
taus = np.arange(-6.5, 6.5001, 0.15)
U = np.zeros((n,len(taus)),complex)
for k,tau in enumerate(taus):
    g = win*np.exp(1j*tau*ts)
    U[:,k]=np.concatenate([g,g])
G = U.conj().T@U
ev,V = np.linalg.eigh(G)
keep = ev>1e-8*ev.max()
print('gram ev min/max',ev.min(),ev.max(),'rank',keep.sum(),'/',len(ev))
W = V[:,keep]@np.diag(ev[keep]**-0.5)@V[:,keep].conj().T
Phi = U@W
mats={}
for nm,Mx in (('T',MT),('P',MP),('D',MD),('K',MK)):
    mats[nm]=Phi.conj().T@Mx@Phi
np.savez(os.path.join(ROOT,'r','hex','b','freq_map_hann.npz'), taus=taus, **mats)
tn = taus
print()
print('=== diagonal responses  |X^[tau,tau]| ===')
print('tau     |T|       |P|       |D|       |K|      argK(deg)')
for i in range(0,len(taus),4):
    print(f'{taus[i]:+.2f}  {abs(mats["T"][i,i]):.4e} {abs(mats["P"][i,i]):.4e} {abs(mats["D"][i,i]):.4e} {abs(mats["K"][i,i]):.4e}  {np.degrees(np.angle(mats["K"][i,i])):.0f}')
print()
for tau1 in (-5.27,-4.5,-4.13,-3.0,-2.0,-1.0,0.0):
    i = int(np.argmin(abs(taus-tau1)))
    print(f'=== tau1={taus[i]:+.2f}: top-6 partners tau2 by |K^|, |P^|, |D^|, |T^| ===')
    for nm in ('K','P','D','T'):
        row = np.abs(mats[nm][i,:]); idx=np.argsort(-row)[:6]
        print(f'  {nm}: '+'  '.join(f'{taus[j]:+.2f}({row[j]:.3e})' for j in idx))
