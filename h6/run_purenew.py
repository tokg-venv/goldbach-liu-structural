import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
N=194; alpha=0.06; beta=0.125; Nf=float(N)
# PURE NEW-TERMS CONFIG: only l=+-2 atoms and k=2 model term contribute
f=L.TauBump(Nf,-math.log(Nf*0.20),-math.log(Nf*0.03),m=14)   # f on (0.03,0.20)
g=L.TauBump(Nf,-math.log(Nf*2.70),-math.log(Nf*1.20),m=14)   # g on (1.20,2.70)
r=L.rhs_new(f,g,N,return_parts=True)
print("PURE-NEW f:(%.2f,%.2f) g:(%.2f,%.2f)  Kmax=%d" % (f.a,f.b,g.a,g.b,r["Kmax"]), flush=True)
print("  RHS=%.12e TP=%.12e TK=%.12e  J1=%.3e J2=%.6e J3=%.2e" %
      (r["rhs"],r["TP"],r["TK"],L.J_integral(f,g,1),L.J_integral(f,g,2),L.J_integral(f,g,3)), flush=True)
print("  part_l=%s" % ({k:float(v) for k,v in sorted(r["part_l"].items())},), flush=True)
print("  part_k=%s" % ({k:float(v) for k,v in r["part_k"].items()},), flush=True)
json.dump(dict(case="purenew",N=N,rhs=r["rhs"],TP=r["TP"],TK=r["TK"],Kmax=r["Kmax"],
               J1=L.J_integral(f,g,1),J2=L.J_integral(f,g,2),
               part_l={str(k):float(v) for k,v in r["part_l"].items()},
               part_k={str(k):float(v) for k,v in r["part_k"].items()}),open("h6/data/purenew_rhs.json","w"),indent=1)
for T,dt in ((20,0.05),(40,0.05),(40,0.025),(60,0.025)):
    ts=-T+dt*np.arange(int(round(2*T/dt))+1)
    t0=time.time()
    vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
    sym=L.symbols(N,alpha,beta,T,dt)
    res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
    z=res["lhs"]; rel=(z.real-r["rhs"])/abs(r["rhs"])
    print("PURE-NEW T=%3.0f dt=%.4f M=%4d LHS=%+.12e RHS=%+.12e REL=%+.3e [P-TP=%.2e K+TK=%.2e D=%.2e] [%.0fs]" %
          (T,dt,len(ts),z.real,r["rhs"],rel,(res["P"].real-r["TP"]),(res["K"].real+r["TK"]),res["D"].real,time.time()-t0), flush=True)
