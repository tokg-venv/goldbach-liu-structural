
import sys, os, math
import numpy as np
ROOT=os.getcwd()
Z=np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT,MP,MD,MK=Z['MT'],Z['MP'],Z['MD'],Z['MK']
ts=Z['ts']; dt=float(Z['dt']); T=float(Z['T']); n=MT.shape[0]
# band-limited compression structure
Zb=np.load(os.path.join(ROOT,'r','hex','b','bandlimited.npz'))
taus0=Zb['taus0']
print('=== exactly band-limited basis (bumps at tau0, halfwidth .6, Xi=4.2), whitened operators ===')
print('taus:',taus0)
for nm in ('P','D','K','T'):
    A=Zb[nm]; amp=np.abs(A).max()
    print(f'-- {nm}: max|.|={amp:.3e}')
    for i in range(len(taus0)):
        print('   '+f'{taus0[i]:+.1f}: '+' '.join(f'{abs(A[i,j]):.2e}' for j in range(len(taus0))))
print()

# ---- bilinear scan in L2 norm: gaussian windows of width w, freq tau1,tau2
def vec(tau,w):
    g=np.exp(-(ts/w)**2+1j*tau*ts); return np.concatenate([g,g])
def bil(u,Mx,v):
    nu=np.vdot(u,u).real; nv=np.vdot(v,v).real
    return (u.conj()@(Mx@v))/(math.sqrt(nu*nv))
best=[]
for w in (1.0,1.5,2.0,3.0):
  for t1 in np.arange(-6.4,-1.9,0.2):
    u=vec(t1,w)
    for t2 in np.arange(-5.6,0.001,0.2):
      if t1-t2 < 0.5: continue
      v=vec(t2,w)
      tval=bil(u,MT,v)
      best.append((abs(tval),t1,t2,w,tval,
                   bil(u,MP,v),bil(u,MD,v),bil(u,MK,v),
                   np.vdot(u,u).real,np.vdot(v,v).real))
best.sort(key=lambda z:-z[0])
print('=== best bilinear pairs (Gaussian windows, L2 norm), dyadic freq separation ===')
print('|T|     tau1   tau2   w    ReT      P        D        K')
seen=set()
cnt=0
for b in best:
    key=(round(b[1],1),round(b[2],1))
    if key in seen: continue
    seen.add(key)
    print(f'{b[0]:.4f}  {b[1]:+.2f} {b[2]:+.2f} {b[3]:.1f}  {b[4].real:+.4f}  {b[5].real:+.4f}  {b[6].real:+.4f}  {b[7].real:+.4f}')
    cnt+=1
    if cnt>=14: break
print()
# restrict: require |D|,|K| small vs |P|
print('=== best pairs with |D|<0.02 and |K|<0.03 (model cancelled) ===')
flt=[b for b in best if abs(b[6])<0.02 and abs(b[7])<0.03]
for b in flt[:10]:
    print(f'{b[0]:.4f}  tau1={b[1]:+.2f} tau2={b[2]:+.2f} w={b[3]:.1f}  P={b[5].real:+.4f} D={b[6].real:+.4f} K={b[7].real:+.4f}  |T|={b[0]:.4f}')
print()
print('norm reference: ||T||_op = 3.4731 (T=10, alpha=.06)')
