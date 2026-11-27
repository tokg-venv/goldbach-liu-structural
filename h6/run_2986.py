import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
# N=2986 KEYD config: b_f=0.2, b_g=2.1 (spec point 3) & also 2.6 variant
N=2986; alpha=1.0/math.log(N); beta=0.125; Nf=float(N)
for (bf,bg,tag) in ((0.20,2.60,"n2986_26"),(0.20,2.10,"n2986_21")):
    f=L.TauBump(Nf,-math.log(Nf*bf),-math.log(Nf*0.03),m=14)
    g=L.TauBump(Nf,-math.log(Nf*bg),-math.log(Nf*0.30),m=14)
    r=L.rhs_new(f,g,N,return_parts=True)
    print("N2986 %s bf=%.2f bg=%.2f Kmax=%d RHS=%.12e TP=%.12e TK=%.12e J1=%.6e J2=%.6e" %
          (tag,bf,bg,r["Kmax"],r["rhs"],r["TP"],r["TK"],L.J_integral(f,g,1),L.J_integral(f,g,2)),flush=True)
    print("   part_l=%s part_k=%s" % ({k:round(float(v),8) for k,v in sorted(r["part_l"].items())},
          {k:round(float(v),10) for k,v in r["part_k"].items()}),flush=True)
    for T,dt in ((10,0.1),(20,0.1)):
        ts=-T+dt*np.arange(int(round(2*T/dt))+1)
        t0=time.time()
        vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
        sym=L.symbols(N,alpha,beta,T,dt)
        res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
        z=res["lhs"]
        print("N2986 %s T=%3.0f dt=%.2f LHS=%+.12e REL=%.3e [P=%+.5e D=%+.2e K=%+.5e] [%.0fs]" %
              (tag,T,dt,z.real,abs(z-r["rhs"])/abs(r["rhs"]),res["P"].real,res["D"].real,res["K"].real,time.time()-t0),flush=True)
