
import sys, os, math
sys.path.insert(0,'.'); sys.path.insert(0,'r/n'); sys.path.insert(0,'s/e')
import numpy as np, ll_core as LC
N=2986; al=1.0/math.log(N); be=0.125; T=10.0
pr=LC.primes_upto(2_000_000)
ns=[];aa=[]
for p0 in pr:
    p=float(p0); lp=math.log(p); nn=p
    while nn<=2_000_000:
        if N % int(round(nn)): ns.append(nn); aa.append(lp*lp)
        nn*=p
ns=np.array(ns); aa=np.array(aa)
A=lambda sig,L: 2.0*np.trapezoid(np.cos(np.outer(L,np.linspace(0,T,20001)))/((1+sig)**2+np.linspace(0,T,20001)**2),np.linspace(0,T,20001),axis=-1)
A0=lambda sig: (2.0/(1+sig))*math.atan(T/(1+sig))
diag=0.0
for s1 in (al,be):
    for s2 in (al,be):
        diag += float(np.sum(aa**2*ns**(-2.0-2*s1-2*s2)))*A0(s1)*A0(s2)
print("I_D_diag(analytic, X=2e6) =", diag)
# total mass
print("sum a_n n^{-1-2al} =", float(np.sum(aa*ns**(-1-2*al))), " A0 =", A0(al))
