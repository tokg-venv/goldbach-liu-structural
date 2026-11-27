import sys, os, math, time, json
import numpy as np
sys.path.insert(0,'h6'); import lib as L
os.chdir("/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想")
N=194; alpha=0.06; beta=0.125; Nf=float(N)
f=L.TauBump(Nf,-math.log(Nf*0.20),-math.log(Nf*0.03),m=14)
g=L.TauBump(Nf,-math.log(Nf*2.60),-math.log(Nf*0.30),m=14)
r=L.rhs_new(f,g,N,return_parts=True)
print("RHS=%.12e TP=%.12e TK=%.12e" % (r["rhs"],r["TP"],r["TK"]), flush=True)
res_all=[]
for T,dt in ((40,0.025),(60,0.05),(80,0.05),(40,0.0125)):
    ts=-T+dt*np.arange(int(round(2*T/dt))+1)
    t0=time.time()
    vf=L.riesz_vec(f,N,alpha,beta,ts); vg=L.riesz_vec(g,N,alpha,beta,ts)
    sym=L.symbols(N,alpha,beta,T,dt)
    res=L.bilinear(vf,vg,N,alpha,beta,T,dt,sym=sym,return_parts=True)
    z=res["lhs"]; rel=(z.real-r["rhs"])/abs(r["rhs"])
    print("T=%3.0f dt=%.4f M=%4d LHS=%+.12e REL=%+.3e [P- TP=%.2e  K+TK=%.2e  D=%.2e] [%.0fs]" %
          (T,dt,len(ts),z.real,rel,(res["P"].real-r["TP"]),(res["K"].real+r["TK"]),res["D"].real,time.time()-t0), flush=True)
    res_all.append(dict(T=T,dt=dt,M=len(ts),lhs=z.real,rel=rel,P=res["P"].real,D=res["D"].real,K=res["K"].real))
json.dump(dict(rhs=r["rhs"],TP=r["TP"],TK=r["TK"],runs=res_all),open("h6/data/keyd_bigT.json","w"),indent=1)
