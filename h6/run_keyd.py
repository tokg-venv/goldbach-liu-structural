import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
N=194; alpha=0.06; beta=0.125; Nf=float(N)
# KEYD: b_f=0.2 (f on (0.03,0.2)), g on (0.3,2.6): b_f+b_g=2.8 -> Kmax=2, l=+-1,+-2, k=1,2 all
f=L.TauBump(Nf,-math.log(Nf*0.20),-math.log(Nf*0.03),m=14)
g=L.TauBump(Nf,-math.log(Nf*2.60),-math.log(Nf*0.30),m=14)
r=L.rhs_new(f,g,N,return_parts=True)
print("KEYD b_f=%.2f b_g=%.2f Kmax=%d RHS=%.12e TP=%.12e TK=%.12e" % (f.b,g.b,r["Kmax"],r["rhs"],r["TP"],r["TK"]), flush=True)
print("  J1=%.8e J2=%.8e J3=%.2e" % (L.J_integral(f,g,1),L.J_integral(f,g,2),L.J_integral(f,g,3)), flush=True)
print("  part_l=%s" % ({k:round(float(v),8) for k,v in sorted(r["part_l"].items())},), flush=True)
print("  part_k=%s" % ({k:round(float(v),10) for k,v in r["part_k"].items()},), flush=True)
rows=[]
for T,dt in ((10,0.05),(20,0.05),(40,0.05),(20,0.025),(20,0.0125)):
    ts=-T+dt*np.arange(int(round(2*T/dt))+1)
    t0=time.time()
    vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
    sym=L.symbols(N,alpha,beta,T,dt)
    res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
    z=res["lhs"]; rel=abs(z-r["rhs"])/abs(r["rhs"])
    print("KEYD T=%3.0f dt=%.4f M=%4d LHS=%+.12e REL=%.3e [P=%+.6e D=%+.2e K=%+.6e] [%.0fs]" %
          (T,dt,len(ts),z.real,rel,res["P"].real,res["D"].real,res["K"].real,time.time()-t0), flush=True)
    rows.append(dict(T=T,dt=dt,lhs=[z.real,z.imag],rel=rel,P=[res["P"].real,res["P"].imag],D=[res["D"].real,res["D"].imag],K=[res["K"].real,res["K"].imag]))
json.dump(dict(case="keyd",N=N,bf=f.b,bg=g.b,af=f.a,ag=g.a,rhs=r["rhs"],TP=r["TP"],TK=r["TK"],Kmax=r["Kmax"],
               J1=L.J_integral(f,g,1),J2=L.J_integral(f,g,2),
               part_l={str(k):float(v) for k,v in r["part_l"].items()},
               part_k={str(k):float(v) for k,v in r["part_k"].items()},rows=rows),
          open("h6/data/keyd.json","w"),indent=1)
