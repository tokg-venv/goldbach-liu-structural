import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
# OLD window regression: rig/r2 setup, N=194, alpha=0.06, f=b(194u) exp-bump m in [3,10], g=S1 (0.8,1.2)
N=194; alpha=0.06; beta=0.125
f=L.MBump(194,3.0,10.0); g=L.Prof(0.8,1.2,"plateau",h=0.1)
Lam=L.sieve_Lam(int(2.0*N)+20)
B=0.0
for m in range(1,N):
    if math.gcd(m,N)!=1: continue
    bm=float(f.f(np.array([m/N]))[0])
    if bm==0.0: continue
    B+=Lam[m]*bm*(Lam[N-m]-Lam[N+m])
print("OLD B_N=%.7f -B_N/N=%.12f  h5RHS=%.12f Kmax=%d" % (B,-B/N,L.rhs_new(f,g,N,Lam=Lam),L.rhs_new(f,g,N,Lam=Lam,return_parts=True)["Kmax"]),flush=True)
for T,dt in ((80,0.05),(40,0.05)):
    ts=-T+dt*np.arange(int(round(2*T/dt))+1)
    t0=time.time()
    vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
    sym=L.symbols(N,alpha,beta,T,dt)
    res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
    z=res["lhs"]
    print("OLD T=%3.0f dt=%.2f LHS=%+.12e  vs -B/N rel=%.2e  vs rig/r2(T=80: 0.017869001073) rel=%.2e [%.0fs]" %
          (T,dt,z.real,abs(z+B/N)/abs(B/N),abs(z.real-0.017869001072998877)/0.017869001072998877,time.time()-t0),flush=True)
