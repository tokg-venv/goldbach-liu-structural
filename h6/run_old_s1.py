import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")

class S1:
    """rig/r/profiles S1: quadratic smoothstep steps on [0.8,0.9] / [1.1,1.2]; g=1 on [0.9,1.1]."""
    def __init__(self, lo0=0.8, lo1=0.9, hi0=1.1, hi1=1.2):
        self.lo0,self.lo1,self.hi0,self.hi1 = lo0,lo1,hi0,hi1
        self.a, self.b = lo0, hi1
    def f(self, u):
        u=np.asarray(u,float); out=np.zeros_like(u)
        m=(u>self.lo0)&(u<self.lo1)
        if np.any(m):
            x=(u[m]-self.lo0)/(self.lo1-self.lo0); out[m]=3*x*x-2*x**3
        m=(u>=self.lo1)&(u<=self.hi0); out[m]=1.0
        m=(u>self.hi0)&(u<self.hi1)
        if np.any(m):
            x=(u[m]-self.hi0)/(self.hi1-self.hi0); out[m]=1.0-(3*x*x-2*x**3)
        return out
    def fd(self, u):
        u=np.asarray(u,float); out=np.zeros_like(u)
        m=(u>self.lo0)&(u<self.lo1)
        if np.any(m):
            x=(u[m]-self.lo0)/(self.lo1-self.lo0); out[m]=6*x*(1-x)/(self.lo1-self.lo0)
        m=(u>self.hi0)&(u<self.hi1)
        if np.any(m):
            x=(u[m]-self.hi0)/(self.hi1-self.hi0); out[m]=-6*x*(1-x)/(self.hi1-self.hi0)
        return out
    def V(self, u):
        u=np.asarray(u,float); return np.sqrt(u)*(self.f(u)/2.0-u*self.fd(u))
    def supp_tau(self,N): return -math.log(N*self.b), -math.log(N*self.a)

N=194; alpha=0.06; beta=0.125
f=L.MBump(194,3.0,10.0); g=S1()
print("||v_g||^2 (S1) =", L.norm_tau(g,N,alpha,beta), " (rig/r2: 2.2273^2 = 4.96)", flush=True)
Lam=L.sieve_Lam(int(2.0*N)+20)
B=0.0
for m in range(1,N):
    if math.gcd(m,N)!=1: continue
    bm=float(f.f(np.array([m/N]))[0])
    if bm==0.0: continue
    B+=Lam[m]*bm*(Lam[N-m]-Lam[N+m])
print("B_N=%.7f  -B_N/N=%.12f  h5RHS=%.12f Kmax=%d" % (B,-B/N,L.rhs_new(f,g,N,Lam=Lam),L.rhs_new(f,g,N,Lam=Lam,return_parts=True)["Kmax"]), flush=True)
for T,dt in ((80,0.05),(160,0.05)):
    ts=-T+dt*np.arange(int(round(2*T/dt))+1)
    t0=time.time()
    vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
    sym=L.symbols(N,alpha,beta,T,dt)
    res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
    z=res["lhs"]
    print("OLD-S1 T=%3.0f dt=%.2f LHS=%+.12e  vs -B/N rel=%.2e  vs rig/r2(0.017869001073) rel=%.2e [%.0fs]" %
          (T,dt,z.real,abs(z+B/N)/abs(B/N),abs(z.real-0.017869001072998877)/0.017869001072998877,time.time()-t0), flush=True)
