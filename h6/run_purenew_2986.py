import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
N=2986; alpha=1.0/math.log(N); beta=0.125; Nf=float(N)
f=L.TauBump(Nf,-math.log(Nf*0.20),-math.log(Nf*0.03),m=14)
g=L.TauBump(Nf,-math.log(Nf*2.70),-math.log(Nf*1.20),m=14)
r=L.rhs_new(f,g,N,return_parts=True)
print("N2986 PURE-NEW RHS=%.12e TP=%.12e TK=%.12e J1=%.2e J2=%.6e Kmax=%d" %
      (r["rhs"],r["TP"],r["TK"],L.J_integral(f,g,1),L.J_integral(f,g,2),r["Kmax"]), flush=True)
print("  part_l=%s part_k=%s" % ({k:float(v) for k,v in sorted(r["part_l"].items())},
      {k:float(v) for k,v in r["part_k"].items()}), flush=True)
for T,dt in ((20,0.1),(40,0.1)):
    ts=-T+dt*np.arange(int(round(2*T/dt))+1)
    t0=time.time()
    vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
    sym=L.symbols(N,alpha,beta,T,dt)
    res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
    z=res["lhs"]; rel=(z.real-r["rhs"])/abs(r["rhs"])
    print("N2986 PURE-NEW T=%3.0f dt=%.2f LHS=%+.10e REL=%+.2e [P-TP=%.1e K+TK=%.1e D=%.1e] [%.0fs]" %
          (T,dt,z.real,rel,(res["P"].real-r["TP"]),(res["K"].real+r["TK"]),res["D"].real,time.time()-t0), flush=True)
