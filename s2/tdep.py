
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT+"/s2")
import numpy as np, spec
def L(N,dt,T,src="auto"):
    fn2=os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz"%(N,dt,T))
    if os.path.exists(fn2):
        d=spec.load_s2(N,dt,T); ev=d["ev"]
    else:
        fn=os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)); z=np.load(fn)
        M=dt*z["E"]/z["den"]; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T))
        d=dict(N=N,dt=dt,T=T,delta=float(z["delta"]))
    sig=np.sort(np.abs(ev))[::-1]
    return dict(N=N,dt=dt,T=T,ev=ev,sig=sig,delta=d["delta"],n=len(ev))

A=L(2986,0.05,10.0); B=L(2986,0.05,20.0); C=L(2986,0.05,40.0)
print("T=10 n=%d ||T||=%.6f | T=20 n=%d ||T||=%.6f | T=40 n=%d ||T||=%.6f"%(A["n"],A["sig"][0],B["n"],B["sig"][0],C["n"],C["sig"][0]))
print("\n--- top modes T-stability (N=2986) ---")
print(" k     T=10       T=20       T=40     C/A")
for k in list(range(1,31))+[35,40,50,60,80,100]:
    a=A["sig"][k-1]; b=B["sig"][k-1]; c=C["sig"][k-1] if k<=C["n"] else float('nan')
    print("%3d  %.6e %.6e %.6e  %8.4f"%(k,a,b,c,c/a))
print("\n--- counting function N(sigma)=#{sig_k>=sigma} ---")
for th in [0.1,0.03,0.01,3e-3,1e-3,3e-4,1e-4,1e-5,1e-6]:
    print("sigma>=%.1e : N(T10)=%4d  N(T20)=%4d  N(T40)=%4d   ratios %.2f %.2f"%(
        th,(A["sig"]>=th).sum(),(B["sig"]>=th).sum(),(C["sig"]>=th).sum(),
        (B["sig"]>=th).sum()/max((A["sig"]>=th).sum(),1),(C["sig"]>=th).sum()/max((B["sig"]>=th).sum(),1)))
def kap(D,k1,k2):
    return -math.log(D["sig"][k2-1]/D["sig"][k1-1])/(k2-k1)
print("\n--- local kappa at three T (N=2986) ---")
print("k-range     T=10     T=20     T=40    kappa*T: T10  T20  T40")
for (k1,k2) in [(1,10),(10,20),(20,40),(40,80),(80,150),(150,300),(300,600),(600,1000)]:
    if k2>C["n"]: continue
    a=kap(A,k1,k2) if k2<=A["n"] else float('nan')
    b=kap(B,k1,k2) if k2<=B["n"] else float('nan')
    c=kap(C,k1,k2)
    print("%4d-%-5d %.5f  %.5f  %.5f      %.3f %.3f %.3f"%(k1,k2,a,b,c,a*10,b*20,c*40))
print("\n--- fit kappa on tail windows, and kappa*T/alpha ---")
alpha=1.0/math.log(2986)
for tag,D,w in [("T10",A,(30,150)),("T20",B,(60,300)),("T40",C,(120,600))]:
    k=np.arange(w[0],w[1]+1); y=np.log(D["sig"][w[0]-1:w[1]]); x=k.astype(float)
    X=np.vstack([np.ones_like(x),x]).T; coef,*_=np.linalg.lstsq(X,y,rcond=None)
    kapv=-coef[1]; R2=1-((y-X@coef)**2).sum()/((y-y.mean())**2).sum()
    print("%s window=%s kappa=%.5f R2=%.6f  kappa*T=%.4f  kappa*T/alpha=%.3f"%(tag,w,kapv,R2,kapv*D["T"],kapv*D["T"]/alpha))
print("\n--- r2, PR, HS vs T ---")
for tag,D in [("T10",A),("T20",B),("T40",C)]:
    s2=(D["sig"]**2).sum()
    print("%s  HS=%.4f  r2=%.4f  PR=%.2f  log10(sig_end)=%.1f"%(tag,math.sqrt(s2),s2/D["sig"][0]**2,D["sig"].sum()**2/s2,math.log10(D["sig"][-1])))
