
"""s2/analyze.py -- spectral asymptotics of T_N: law identification, universality, effective-rank clarification."""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT+"/s2")
import numpy as np
import spec

def load_kern(N,dt,T):
    fn = os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T))
    z=np.load(fn); d={k:z[k] for k in z.files}
    M = dt*d["E"]/d["den"]; Mh=0.5*(M+M.conj().T)
    ev=np.linalg.eigvalsh(Mh); sig=np.sort(np.abs(ev))[::-1]
    return dict(N=N,dt=dt,T=T,src="h9",ev=ev,sig=sig,delta=float(d["delta"]),norm=float(sig[0]),n=len(M),SN=float(d["SN"]))
def load_s2(N,dt,T):
    d=spec.load_s2(N,dt,T); ev=d["ev"]; sig=np.sort(np.abs(ev))[::-1]
    d.update(sig=sig,n=len(ev),norm=float(sig[0]),src="s2"); return d

CFG=[]
for (N,dt,T) in [(2986,0.1,10.0),(2986,0.05,10.0),(2986,0.025,10.0),(2986,0.05,20.0),
                 (14002,0.1,10.0),(14002,0.05,10.0),(30030,0.1,10.0),(30030,0.05,10.0),
                 (90014,0.1,10.0),(90014,0.05,10.0)]:
    try:
        d = load_s2(N,dt,T) if os.path.exists(os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz"%(N,dt,T))) else load_kern(N,dt,T)
        CFG.append(d)
    except Exception as e:
        print("MISS",N,dt,T,repr(e))
print("loaded:", [(d["N"],d["dt"],d["T"]) for d in CFG])

def kap(D,k1,k2):
    if k2>len(D["sig"]): return float('nan')
    a,b = D["sig"][k1-1], D["sig"][k2-1]
    if a<=0 or b<=0: return float('nan')
    return -math.log(b/a)/(k2-k1)

def geomsum_ratio(D):
    """r2 = sum sig^2 / sig1^2; PR = (sum sig)^2/sum sig^2; expH entropy rank"""
    s2=(D["sig"]**2).sum(); s1=D["sig"][0]
    p=D["sig"]**2/s2; p=p[p>0]
    H=-(p*np.log(p)).sum()
    return dict(r2=float(s2/s1**2), PR=float(D["sig"].sum()**2/s2), expH=float(math.exp(H)))

print("\n================ A. basic spectrum table (T=10) ================")
print("N      dt      n    ||T||      delta     c      r2      PR     expH   kappa[1,20] kappa[20,100] kappa[40,150] ktop(1-10)")
outA={}
for D in CFG:
    if D["T"]!=10.0: continue
    r=geomsum_ratio(D)
    k1=kap(D,1,20); k2=kap(D,20,100); k3=kap(D,40,150)
    ktop=-math.log(D["sig"][9]/D["sig"][0])/9
    outA["N%d_dt%g"%(D["N"],D["dt"])]=dict(r2=r["r2"],PR=r["PR"],expH=r["expH"],kappa_1_20=k1,kappa_20_100=k2,kappa_40_150=k3,kappa_top=ktop,norm=D["norm"],delta=D["delta"],c=D["norm"]/D["delta"],n=D["n"])
    print("%-6d %-6g %-4d %.6f  %.6f  %.4f  %.4f  %.3f  %.3f   %.5f     %.5f      %.5f   %.5f"%(
        D["N"],D["dt"],D["n"],D["norm"],D["delta"],D["norm"]/D["delta"],r["r2"],r["PR"],r["expH"],k1,k2,k3,ktop))

print("\n================ B. T-dependence of decay rate (N=2986) ================")
D10=[D for D in CFG if D["N"]==2986 and D["dt"]==0.05 and D["T"]==10.0][0]
D20=[D for D in CFG if D["N"]==2986 and D["dt"]==0.05 and D["T"]==20.0][0]
for k1,k2 in [(1,10),(10,20),(20,40),(40,80),(80,150),(150,300),(300,500)]:
    a=kap(D10,k1,k2); b=kap(D20,k1,k2)
    print("k=%4d-%4d  kappa(T10)=%.5f  kappa(T20)=%.5f   ratio=%.3f  kappa*T: %.3f %.3f"%(k1,k2,a,b,a/b if b else float('nan'),a*10,b*20))
r10=geomsum_ratio(D10); r20=geomsum_ratio(D20)
print("N=2986 T=10: r2=%.3f PR=%.2f expH=%.2f HS=%.4f"%(r10["r2"],r10["PR"],r10["expH"],math.sqrt((D10["sig"]**2).sum())))
print("N=2986 T=20: r2=%.3f PR=%.2f expH=%.2f HS=%.4f"%(r20["r2"],r20["PR"],r20["expH"],math.sqrt((D20["sig"]**2).sum())))
print("PR predicted from (1+q)/(1-q): T10 q=%.4f -> %.2f ; T20 q=%.4f -> %.2f"%(
    math.exp(-kap(D10,40,150)), (1+math.exp(-kap(D10,40,150)))/(1-math.exp(-kap(D10,40,150))),
    math.exp(-kap(D20,40,150)), (1+math.exp(-kap(D20,40,150)))/(1-math.exp(-kap(D20,40,150)))))

print("\n================ C. N-dependence at dt=0.05 T=10 ================")
print("N       delta     ||T||    c      kappa[40,150]  kappa*T   alpha=1/logN  kappa/alpha  r2     PR")
for N in [2986,14002,30030,90014]:
    D=[D for D in CFG if D["N"]==N and D["dt"]==0.05 and D["T"]==10.0][0]
    k=kap(D,40,150); a=1.0/math.log(N); r=geomsum_ratio(D)
    print("%-7d %.6f  %.6f  %.4f   %.5f       %.4f    %.5f        %.4f      %.4f  %.3f"%(N,D["delta"],D["norm"],D["norm"]/D["delta"],k,k*10,a,k/a,r["r2"],r["PR"]))

print("\n================ D. power-law vs exponential fit, N=2986 dt=.05 ================")
D=D10
def fit_power_local(sig,k1,k2):
    k=np.arange(k1,k2+1,dtype=float); y=np.log(sig[k1-1:k2]); x=np.log(k)
    A=np.vstack([np.ones_like(x),x]).T; coef,*_=np.linalg.lstsq(A,y,rcond=None)
    pred=A@coef; R2=1-((y-pred)**2).sum()/((y-y.mean())**2).sum()
    return -coef[1],R2
def fit_exp_local(sig,k1,k2):
    k=np.arange(k1,k2+1,dtype=float); y=np.log(sig[k1-1:k2]); x=k
    A=np.vstack([np.ones_like(x),x]).T; coef,*_=np.linalg.lstsq(A,y,rcond=None)
    pred=A@coef; R2=1-((y-pred)**2).sum()/((y-y.mean())**2).sum()
    return -coef[1],R2
print("k-range     power theta  R2pow    exp kappa   R2exp")
for (k1,k2) in [(2,10),(2,20),(2,40),(2,60),(2,100),(2,200),(10,50),(20,100),(10,200),(50,200),(100,300)]:
    th,Rp=fit_power_local(D["sig"],k1,k2); ka,Re=fit_exp_local(D["sig"],k1,k2)
    print("%4d-%-4d    %.4f     %.4f    %.5f    %.5f"%(k1,k2,th,Rp,ka,Re))
