
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT+"/s2")
import numpy as np
import spec

def load_kern(N,dt,T):
    fn = os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T))
    z=np.load(fn); d={k:z[k] for k in z.files}
    M = dt*d["E"]/d["den"]; Mh=0.5*(M+M.conj().T)
    ev=np.linalg.eigvalsh(Mh); sig=np.sort(np.abs(ev))[::-1]
    return dict(N=N,dt=dt,T=T,ev=ev,sig=sig,delta=float(d["delta"]),norm=float(sig[0]),n=len(M))
def load_s2b(N,dt,T):
    d=spec.load_s2(N,dt,T); d["sig"]=np.sort(np.abs(d["ev"]))[::-1]; d["n"]=len(d["ev"]); d["norm"]=float(d["sig"][0]); return d

A=load_kern(2986,0.1,10.0); B=load_kern(2986,0.05,20.0); C=load_s2b(2986,0.05,10.0)
print("A=n402 T10 dt.1 ; B=n1602 T20 dt.05 ; C=n802 T10 dt.05")
for tag,D in [("A",A),("B",B),("C",C)]:
    k2=min(60,len(D["sig"]))
    g=math.log(D["sig"][k2-1]/D["sig"][0])/(k2-1)
    print(tag,"||T||=%.6f  kappa(1->%d)=%.5f  q=%.4f  n=%d"%(D["norm"],k2,-g,math.exp(g),D["n"]))
print("\n  k      A(T10,dt.1)   C(T10,dt.05)    C/A     B(T20,dt.05)   B/A")
for k in [1,2,3,4,5,8,10,15,20,30,40,50,60,70,80,100,120,150,200,250,300,400,500,600,800,1000,1200,1500]:
    a=A["sig"][k-1] if k<=len(A["sig"]) else float('nan')
    b=B["sig"][k-1] if k<=len(B["sig"]) else float('nan')
    c=C["sig"][k-1] if k<=len(C["sig"]) else float('nan')
    ra = c/a if a>0 else float('nan'); rb = b/a if a>0 else float('nan')
    print("%5d  %.6e  %.6e  %8.4f   %.6e  %8.4f"%(k,a,c,ra,b,rb))
def kap(D,k1,k2): return -math.log(D["sig"][k2-1]/D["sig"][k1-1])/(k2-k1)
print("\nlocal kappa:")
print(" k-range      A(T10)    C(T10,.05)   B(T20)")
for (k1,k2) in [(1,5),(5,10),(10,20),(20,30),(30,40),(40,50),(50,60),(60,80),(80,100),(100,150),(150,200),(200,250),(250,300),(300,400),(400,500)]:
    row=[]
    for D in (A,B,C):
        row.append(kap(D,k1,k2) if k2<=len(D["sig"]) and D["sig"][k1-1]>0 and D["sig"][k2-1]>0 else float('nan'))
    print("%4d-%4d   %.5f   %.5f   %.5f"%(k1,k2,*row))
