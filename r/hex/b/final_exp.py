
import sys, os, math, json
import numpy as np
ROOT=os.getcwd()
Z=np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT,MP,MD,MK=Z['MT'],Z['MP'],Z['MD'],Z['MK']
ts=Z['ts']; dt=float(Z['dt']); T=float(Z['T']); n=MT.shape[0]; sig=Z['sig']

# ---------- (A) finer exactly-band-limited basis ----------
Xi=4.4
def raised_cos(x,a): return np.where(np.abs(x)<a,0.5*(1+np.cos(np.pi*x/a)),0.0)
tq=np.linspace(-0.3,0.3,121); dtau=tq[1]-tq[0]
centers=np.arange(-4.2,4.2001,0.3)
tests=[]
for c in centers:
    psi=raised_cos(tq,0.3); tl=c+tq
    if np.abs(tl[psi>0]).max()<=Xi+1e-12: tests.append((psi,tl))
print('fine band-limited bumps:',len(tests),' max|tau|=%.2f'%max(np.abs(tl[ps>0]).max() for ps,tl in tests))
U=np.zeros((n,len(tests)),complex)
for k,(psi,tl) in enumerate(tests):
    w=psi*dtau
    U[:,k]=np.concatenate([np.exp(1j*np.outer(ts,tl))@(w*np.exp(sig[0]*tl)),
                           np.exp(1j*np.outer(ts,tl))@(w*np.exp(sig[1]*tl))])
G=U.conj().T@U; ev,V=np.linalg.eigh(G); keep=ev>1e-12*ev.max()
W=V[:,keep]@np.diag(ev[keep]**-0.5)@V[:,keep].conj().T; Phi=U@W
print('rank',keep.sum(),'/',len(ev))
mats={nm:Phi.conj().T@Mx@Phi for nm,Mx in (('T',MT),('P',MP),('D',MD),('K',MK))}
print('collapse ||P-D||/||D|| = %.2e'%(np.linalg.norm(mats['P']-mats['D'])/np.linalg.norm(mats['D'])))
for nm in ('K','T'):
    e=np.linalg.eigvalsh(mats[nm]); print('  %s_b eig [%+.3e, %+.3e]'%(nm,e.min(),e.max()))
np.savez(os.path.join(ROOT,'r','hex','b','bandlimited_fine.npz'),centers=centers,**mats)

# ---------- (B) explicit model-cancelled pairs in L2, gaussian windows ----------
def vec(tau,ww):
    g=np.exp(-(ts/ww)**2+1j*tau*ts); return np.concatenate([g,g])
def bil(u,Mx,v):
    return (u.conj()@(Mx@v))/math.sqrt((u.conj()@u).real*(v.conj()@v).real)
print()
print('=== candidate model-cancelled pairs (gaussian windows, L2 norm) ===')
print('tau1   tau2   w    ReT      P        D        K       |K|/|P|')
out=[]
for w in (1.5,2.0,3.0,4.0):
  for t1 in np.arange(-6.6,-2.9,0.1):
    u=vec(t1,w)
    for t2 in np.arange(-5.6,1.0,0.1):
      if t1-t2<0.6: continue
      v=vec(t2,w)
      Tv=bil(u,MT,v).real; Pv=bil(u,MP,v).real; Dv=bil(u,MD,v).real; Kv=bil(u,MK,v).real
      out.append((abs(Tv),t1,t2,w,Tv,Pv,Dv,Kv))
out.sort(key=lambda z:-z[0])
print('-- top overall:')
for o in out[:6]:
    print(f'{o[0]:.4f}  {o[1]:+.2f} {o[2]:+.2f} {o[3]:.1f}  {o[4]:+.4f}  {o[5]:+.4f}  {o[6]:+.4f}  {o[7]:+.4f}')
best=[o for o in out if abs(o[6])<0.01 and abs(o[7])<0.01]
print('-- best with |D|<0.01 AND |K|<0.01 (model really cancelled): count=',len(best))
for o in best[:8]:
    print(f'{o[0]:.4f}  {o[1]:+.2f} {o[2]:+.2f} {o[3]:.1f}  {o[4]:+.4f}  {o[5]:+.4f}  {o[6]:+.4f}  {o[7]:+.4f}')
