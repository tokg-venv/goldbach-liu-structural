
"""s2/results.py -- all numbers for s2/report.md (spectral asymptotics of T_N)."""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT+"/s2"); sys.path.insert(0,ROOT); sys.path.insert(0,ROOT+"/sprint/C")
import numpy as np, spec, ll_core as LC

D={}
def get(N,dt,T):
    fn2=os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz"%(N,dt,T))
    if os.path.exists(fn2):
        z=np.load(fn2); ev=z["ev"]; m=json.loads(str(z["meta"]))
        return dict(N=N,dt=dt,T=T,ev=ev,sig=np.sort(np.abs(ev))[::-1],delta=m["delta"],alpha=m["alpha"],norm=float(np.sort(np.abs(ev))[::-1][0]),n=len(ev),src="s2")
    fn=os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)); z=np.load(fn)
    d={k:z[k] for k in z.files}; M=dt*d["E"]/d["den"]; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T))
    return dict(N=N,dt=dt,T=T,ev=ev,sig=np.sort(np.abs(ev))[::-1],delta=float(d["delta"]),alpha=float(d["alpha"]),norm=float(np.abs(ev).max()),n=len(ev),src="h9")

# ---------- 1) acceptance ----------
SN=LC.S_ser(30030); delta=math.sqrt(SN/30030)*math.log(30030)**1.5
print("### A. 验收")
print("delta_N(30030) = %.16f   (target 0.4323102395875476, diff %.1e)"%(delta,abs(delta-0.4323102395875476)))
base={2986:0.62103,4006:0.55377,10006:0.37165,14002:0.33817,22054:0.28433,30030:0.34845}
print("six-point baseline (dt=0.1,T=10):")
for N,v in base.items():
    d=get(N,0.1,10.0); print("  N=%-6d %.7f  baseline %.5f  reldiff %.1e"%(N,d["norm"],v,abs(d["norm"]-v)/v))
# band-limited mode, exact s/e hs_compress definition sym_w0.6_xi0
z=np.load(os.path.join(ROOT,"h9","data","kern_N2986_dt0.1_T10.npz")); d={k:z[k] for k in z.files}
M=0.1*d["E"]/d["den"]; M=0.5*(M+M.conj().T)
ts=np.arange(-10,10+1e-9,0.1); nt=len(ts)
print("band-limited low-freq modes (sym on both lines, env=exp(-(t/w)^2), xi=0):")
for w in [0.4,0.6,1.2,2.5]:
    u=np.exp(-(ts/w)**2); v=np.concatenate([u/math.sqrt(2),u/math.sqrt(2)]); v=v/np.linalg.norm(v)
    q=float((v.conj()@M@v).real)
    print("   w=%.1f : <T h,h>/||h||^2 = %.3e"%(w,q))

# ---------- 2) main spectrum table ----------
print("\n### B. sigma_k(T_N)  (T=10, dt=0.05)   [all four N]")
Ns=[2986,14002,30030,90014]
Ds={N:get(N,0.05,10.0) for N in Ns}
print("N      ||T||     delta_N    c      alpha   signed: min(lam) max(lam) #neg/#pos   r2=HS^2/||T||^2  PR=(sum s)^2/sum s^2")
for N in Ns:
    d=Ds[N]; ev=d["ev"]
    s2=(d["sig"]**2).sum()
    print("%-6d %.6f  %.6f  %.4f  %.5f  %+.4f %+.4f   %d/%d      %.4f            %.2f"%(
        N,d["norm"],d["delta"],d["norm"]/d["delta"],d["alpha"],ev[0],ev[-1],(ev<0).sum(),(ev>0).sum(),s2/d["norm"]**2,d["sig"].sum()**2/s2))
ks=[1,2,3,4,5,6,8,10,15,20,30,40,50,60,80,100,150,200]
print("\n k   "+"".join("  N=%-6d"%N for N in Ns)+"   (sigma_k/sigma_1)")
for k in ks:
    print("%4d "%k+"".join("  %.4e"%Ds[N]["sig"][k-1] for N in Ns))
print("\n k   "+"".join("  N=%-6d"%N for N in Ns)+"   (sigma_k/sigma_1)")
for k in ks:
    print("%4d "%k+"".join("  %.5f   "%(Ds[N]["sig"][k-1]/Ds[N]["sig"][0]) for N in Ns))

# ---------- 3) law tests ----------
print("\n### C. 候选律检验 (N=2986, dt=0.05, T=10)")
d=Ds[2986]; sig=d["sig"]
def fitpow(k1,k2):
    k=np.arange(k1,k2+1,dtype=float); y=np.log(sig[k1-1:k2]); x=np.log(k)
    A=np.vstack([np.ones_like(x),x]).T; c,*_=np.linalg.lstsq(A,y,rcond=None)
    r=1-((y-A@c)**2).sum()/((y-y.mean())**2).sum(); return -c[1],r
def fitexp(k1,k2):
    k=np.arange(k1,k2+1,dtype=float); y=np.log(sig[k1-1:k2]); x=k
    A=np.vstack([np.ones_like(x),x]).T; c,*_=np.linalg.lstsq(A,y,rcond=None)
    r=1-((y-A@c)**2).sum()/((y-y.mean())**2).sum(); return -c[1],r
print(" window      power theta  R2_pow    exp kappa   R2_exp")
for (a,b) in [(2,10),(2,20),(2,40),(2,60),(2,100),(2,200),(10,60),(20,100),(40,150),(100,300)]:
    t,rp=fitpow(a,b); e,re=fitexp(a,b)
    print(" %4d-%-4d    %.4f      %.4f    %.6f    %.6f"%(a,b,t,rp,e,re))
print("局部幂指数 theta_k = dln(sigma)/dln(k) (滑窗 k±10):")
for k in [5,10,15,20,30,40,60,80,100,150]:
    k1,k2=max(2,k-10),min(300,k+10)
    t,_=fitpow(k1,k2); print("   k=%3d : theta_eff=%.3f"%(k,t))

# ---------- 4) kappa vs T and N ----------
print("\n### D. 衰减率 kappa(N,T)（自适应窗） 与律 kappa = C*alpha/T")
def kapfit(d):
    sig=d["sig"]; n=d["n"]
    k1,k2=int(0.2*n),int(0.55*n)
    for _ in range(6):
        kk=np.arange(k1,k2+1,dtype=float); y=np.log(sig[k1-1:k2]); A=np.vstack([np.ones_like(kk),kk]).T
        c,*_=np.linalg.lstsq(A,y,rcond=None); kap=-c[1]
        k1=max(2,int(4.0/kap)); k2=min(n-1,int(12.0/kap))
        if k2-k1<15: break
    pred=A@c; R2=1-((y-pred)**2).sum()/((y-y.mean())**2).sum()
    return kap,R2,k1,k2
tab=[]
for (N,dt,T) in [(2986,0.05,10.0),(2986,0.05,20.0),(2986,0.05,40.0),(14002,0.05,10.0),
                 (30030,0.05,10.0),(30030,0.05,20.0),(90014,0.05,10.0),(90014,0.05,20.0)]:
    d=get(N,dt,T); kap,R2,k1,k2=kapfit(d)
    print("N=%-6d T=%-2g  kappa=%.5f  R2=%.6f  window k=[%d,%d]  kappa*T=%.4f  alpha=%.5f  kappa*T/alpha=%.3f"%(
        N,T,kap,R2,k1,k2,kap*T,d["alpha"],kap*T/d["alpha"]))
    tab.append(dict(N=N,T=T,kappa=kap,R2=R2,k1=k1,k2=k2))

# ---------- 5) effective rank clarification ----------
print("\n### E. 有效秩的两个口径（同一谱，不同定义）")
print("N      T   r2=HS^2/||T||^2   PR=(sum s)^2/sum s^2   expH   PR20   PR100  #{s>1e-3} #{s>1e-6}")
for (N,d) in [(2986,get(2986,0.05,10.0)),(2986,get(2986,0.05,20.0)),(2986,get(2986,0.05,40.0)),
              (14002,get(14002,0.05,10.0)),(30030,get(30030,0.05,10.0)),(30030,get(30030,0.05,20.0)),
              (90014,get(90014,0.05,10.0)),(90014,get(90014,0.05,20.0))]:
    sig=d["sig"]; s2=(sig**2).sum(); p=sig**2/s2; p=p[p>0]; H=-(p*np.log(p)).sum()
    def PRm(m): sk=sig[:m]; return (sk.sum()**2)/(sk**2).sum()
    print("%-6d %-3g %.4f             %.3f                 %.2f   %.2f   %.2f   %d      %d"%(
        N,d["T"],s2/sig[0]**2,sig.sum()**2/s2,math.exp(H),PRm(20),PRm(100),(sig>1e-3).sum(),(sig>1e-6).sum()))
# relation PR vs (1+q)/(1-q)
print("check PR ~ (1+q)/(1-q), q=exp(-kappa_tail):")
for (N,T) in [(2986,10.0),(2986,20.0),(2986,40.0)]:
    d=get(N,0.05,T); kap,_,k1,k2=kapfit(d); sig=d["sig"]; s2=(sig**2).sum()
    q=math.exp(-kap); print("  N=%d T=%-2g kappa=%.5f q=%.4f (1+q)/(1-q)=%.1f  measured PR=%.1f"%(N,T,kap,q,(1+q)/(1-q),sig.sum()**2/s2))

# ---------- 6) T-convergence of individual modes ----------
print("\n### F. 单个 sigma_k 的 T-收敛性（N=2986, dt=0.05）")
A=get(2986,0.05,10.0); B=get(2986,0.05,20.0); C=get(2986,0.05,40.0)
print(" k    T=10        T=20        T=40      T40/T10")
for k in [1,2,3,5,10,15,20,25,30,40,50,60,80,100]:
    a,b,c=A["sig"][k-1],B["sig"][k-1],C["sig"][k-1]
    print("%3d  %.6e  %.6e  %.6e   %.3f"%(k,a,b,c,c/a))

# ---------- 7) counting function ----------
print("\n### G. 计数函数 N(sigma;T)=#{k: sigma_k>=sigma}  (N=2986)")
print("sigma     T=10  T=20  T=40   N/T: 10,20,40")
for th in [0.1,0.03,0.01,3e-3,1e-3,3e-4,1e-4,1e-5,1e-6,1e-7]:
    a=(A["sig"]>=th).sum(); b=(B["sig"]>=th).sum(); c=(C["sig"]>=th).sum()
    print("%.0e   %4d  %4d  %4d    %.1f %.1f %.1f"%(th,a,b,c,a/10,b/20,c/40))

# ---------- 8) eigenvector frequency content ----------
print("\n### H. 特征向量：t-方向参与比 PR_t 与平均频率 |xi| (N=2986,T=20,dt=.05)")
z=np.load(os.path.join(ROOT,"h9","data","kern_N2986_dt0.05_T20.npz")); dd={k:z[k] for k in z.files}
Mz=0.05*dd["E"]/dd["den"]; Mz=0.5*(Mz+Mz.conj().T)
tsz=np.arange(-20,20+1e-9,0.05); ntz=len(tsz)
evz,Vz=np.linalg.eigh(Mz); idz=np.argsort(np.abs(evz))[::-1]
xi=np.fft.fftfreq(ntz,d=0.05)*2*np.pi
print(" k    |lam|      PR_t      mean|xi|   peak xi    top-3 freqs")
for k in [1,5,10,20,50,100,200]:
    i=idz[k-1]; v=Vz[:,i]; amp=np.abs(v[:ntz])**2+np.abs(v[ntz:])**2; amp/=amp.sum()
    F=np.abs(np.fft.fft(v[:ntz]))**2+np.abs(np.fft.fft(v[ntz:]))**2; F/=F.sum()
    ordr=np.argsort(F)[::-1][:3]
    print("%3d %.4e  %7.1f   %7.2f   %7.2f   %s"%(k,abs(evz[i]),1/(amp**2).sum(),float((F*np.abs(xi)).sum()),float(xi[np.argmax(F)]),
        [(round(float(xi[j]),2),round(float(F[j]),3)) for j in ordr]))

# ---------- 9) tail bounds / HS relations ----------
print("\n### I. 尾部能量与 HS 关系 (T=10,dt=.05)")
print("N      ||T||_HS   r2      sum_{k>20}s^2   sum_{k>40}s^2   sum_{k>100}s^2   geometric-model tail>40 (s41^2/(2k))")
for N in Ns:
    d=Ds[N]; sig=d["sig"]; kap,_,_,_=kapfit(d)
    tail=lambda K:(sig[K:]**2).sum()
    gm=sig[40]**2/(2*kap)
    print("%-6d %.4f   %.3f    %.3e     %.3e      %.3e        %.3e"%(N,math.sqrt((sig**2).sum()),sig.sum()**2/(sig**2).sum(),tail(20),tail(40),tail(100),gm))
# power-law lower bound test: sigma_k/sigma_1 vs 1/k
print("\n反例：sigma_k >= c*||T||/k 的幂律下界在 k>=40 被数据否定 (N=2986,T=10):")
for k in [10,20,40,60,100,150]:
    print("  k=%3d : sigma_k/sigma_1=%.2e   1/k=%.2e   ratio=%.2e"%(k,A["sig"][k-1]/A["sig"][0],1/k,A["sig"][k-1]/A["sig"][0]*k))
