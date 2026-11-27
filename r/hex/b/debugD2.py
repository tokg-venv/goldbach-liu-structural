
import sys, os, math
import numpy as np
sys.path.insert(0,os.path.join(os.getcwd(),'routeb'))
import num_core as nc
from scipy.special import gamma as G
Z=np.load(os.path.join(os.getcwd(),'rig','s3','op.npz'))
ts=Z['ts']; dt=float(Z['dt']); sig=Z['sig']
def vec(tau,ww):
    g=np.exp(-(ts/ww)**2+1j*tau*ts); return np.concatenate([g,g])
def Hfun(u, nvals):
    # H(n) = int_Gamma n^{-s} conj(u(s)) /(1+s) |ds|
    s=np.concatenate([sig[0]+1j*ts, sig[1]+1j*ts])
    out=[]
    for n in nvals:
        f=n**(-s)*np.conj(u)/(1.0+s)
        out.append(dt*np.sum(f))
    return np.array(out)
def rot(c): return np.exp(1j*np.angle(np.vdot(c,c))**0)
nvals=np.exp(np.arange(0,7.5,0.1))
u=vec(-2.0,3.0); v=vec(-5.4,3.0)
Hu=Hfun(u,nvals); Hv=Hfun(v,nvals)
def profile(H):
    p=np.abs(H); ph=np.angle(H)
    return p
pu,pv=profile(Hu),profile(Hv)
print('|H_u(n)| peak at n=%.2f ; |H_v(n)| peak at n=%.2f'%(nvals[np.argmax(pu)], nvals[np.argmax(pv)]))
# D bilinear from the sum formula
Lam2=np.zeros(len(nvals))
# use exact integer n only
nn=np.arange(2,700)
def Lam(n):
    # von Mangoldt
    for p in range(2,n+1):
        if n%p==0:
            m=n
            while m%p==0: m//=p
            return math.log(p) if m==1 else 0.0
    return 0.0
nn=np.array([n for n in range(2,400) if math.gcd(n,194)==1])
L=np.array([Lam(n) for n in nn]); L2=L*L
Hu2=Hfun(u,nn.astype(float)); Hv2=Hfun(v,nn.astype(float))
Dsum=np.sum(L2/nn*np.conj(Hu2)*Hv2)
print('<D u,v> from n-sum (n<=400) = %+.6e'%Dsum.real)
# check symbol identity
w=0.12+1j*np.array([0.0,1.0,2.0,3.0])
print('D_batch vs direct sum:')
for wi in w:
    db=nc.D_batch(wi,194)[0]
    direct=np.sum(L2/nn**(1+wi))
    print('   w=%.2f%+.2fi  D_batch=%.6e  direct(n<=400)=%.6e'%(wi.real,wi.imag,db,direct))
