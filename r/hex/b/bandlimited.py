
import sys, os, json, math
import numpy as np
ROOT = os.getcwd()
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT, MP, MD, MK = Z['MT'], Z['MP'], Z['MD'], Z['MK']
ts = Z['ts']; dt=float(Z['dt']); T=float(Z['T'])
n = MT.shape[0]; M=len(ts); sig=Z['sig']
Xi = 4.4
def raised_cos(x,a): return np.where(np.abs(x)<a, 0.5*(1+np.cos(np.pi*x/a)), 0.0)
tq = np.linspace(-0.6,0.6,241); dtau = tq[1]-tq[0]
taus0 = np.arange(-3.6,3.61,1.2)
tests=[]
for t0 in taus0:
    psi = raised_cos(tq,0.6); tau_loc = t0+tq
    assert np.abs(tau_loc[psi>0]).max() <= Xi+1e-12
    tests.append((psi,tau_loc))
print('number of bumps',len(tests),' max |tau| used', max(np.abs(tl[ps>0]).max() for ps,tl in tests))
U = np.zeros((n,len(tests)),complex)
for k,(psi,tl) in enumerate(tests):
    w = psi*dtau
    ha = np.exp(1j*np.outer(ts,tl)) @ (w*np.exp(sig[0]*tl))
    hb = np.exp(1j*np.outer(ts,tl)) @ (w*np.exp(sig[1]*tl))
    U[:,k]=np.concatenate([ha,hb])
G=U.conj().T@U; ev,V=np.linalg.eigh(G); keep=ev>1e-12*ev.max()
W=V[:,keep]@np.diag(ev[keep]**-0.5)@V[:,keep].conj().T; Phi=U@W
print('gram eig range',ev.min(),ev.max(),'rank',keep.sum(),'/',len(ev))
mats={nm: Phi.conj().T@Mx@Phi for nm,Mx in (('T',MT),('P',MP),('D',MD),('K',MK))}
Pd=mats['P']-mats['D']
print('||P_b-D_b||/||D_b|| = %.3e'%(np.linalg.norm(Pd)/np.linalg.norm(mats['D'])))
print('||T_b+K_b||/||K_b|| = %.3e'%(np.linalg.norm(mats['T']+mats['K'])/np.linalg.norm(mats['K'])))
for nm in ('P','D','K','T'):
    e=np.linalg.eigvalsh(mats[nm]); print('  %s_b eig [%+.3e, %+.3e]'%(nm,e.min(),e.max()))
np.savez(os.path.join(ROOT,'r','hex','b','bandlimited.npz'), taus0=taus0, **mats)
