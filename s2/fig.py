
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT+"/s2")
import numpy as np, spec
try:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    HAVE=True
except Exception as e:
    print("no matplotlib:",e); HAVE=False

def get(N,dt,T):
    fn2=os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz"%(N,dt,T))
    if os.path.exists(fn2):
        z=np.load(fn2); ev=z["ev"]; m=json.loads(str(z["meta"])); return np.sort(np.abs(ev))[::-1], m["delta"], m["alpha"], m["norm"]
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T))); d={k:z[k] for k in z.files}
    M=dt*d["E"]/d["den"]; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T)); sig=np.sort(np.abs(ev))[::-1]
    return sig, float(d["delta"]), float(d["alpha"]), float(sig[0])

Ns=[2986,14002,30030,90014]
data={N:get(N,0.05,10.0) for N in Ns}
Tdata={T:get(2986,0.05,T) for T in [10.0,20.0,40.0]}

# ---- figure ----
if HAVE:
    fig,axs=plt.subplots(1,3,figsize=(15,4.3))
    ax=axs[0]
    cols=["#1f77b4","#ff7f0e","#2ca02c","#d62728"]
    for (col,N) in zip(cols,Ns):
        sig,delta,alpha,norm=data[N]; n=len(sig)
        kmax=min(n,int(np.log(1e-14)/np.log(min(1,math.exp(-1)))) if False else n)
        k=np.arange(1,n+1); y=sig/sig[0]
        good=y>1e-16
        ax.semilogy(k[good],y[good],col,lw=0.8,label="N=%d (T=10)"%N)
    kk=np.arange(1,200)
    for col,N in zip(cols,Ns):
        sig,delta,alpha,norm=data[N]
        # adaptive kappa fit
        n=len(sig); k1,k2=int(0.2*n),int(0.55*n)
        for _ in range(6):
            x=np.arange(k1,k2+1,dtype=float); yy=np.log(sig[k1-1:k2]); A=np.vstack([np.ones_like(x),x]).T
            c,*_=np.linalg.lstsq(A,yy,rcond=None); kap=-c[1]
            k1=max(2,int(4.0/kap)); k2=min(n-1,int(12.0/kap))
            if k2-k1<15: break
        ax.semilogy(kk,np.exp(-kap*(kk-1))*sig[0]/sig[0],col+"--",lw=0.7)
    ax.set_xlabel("k"); ax.set_ylabel(r"$\sigma_k/\sigma_1$"); ax.set_ylim(1e-16,1.2)
    ax.set_title(r"$T=10$: geometric decay (dashed = $e^{-\kappa k}$ fits)")
    ax.legend(fontsize=7); ax.grid(alpha=.3)
    ax=axs[1]
    for T,col in zip([10.0,20.0,40.0],cols):
        sig,delta,alpha,norm=Tdata[T]; n=len(sig)
        k=np.arange(1,n+1); y=sig/sig[0]; good=y>1e-17
        ax.semilogy(k[good],y[good],col,lw=0.8,label="T=%g"%T)
    ax.set_xlabel("k"); ax.set_ylabel(r"$\sigma_k/\sigma_1$"); ax.set_ylim(1e-17,1.2)
    ax.set_title("N=2986: rate $\\kappa\\propto 1/T$ (tail not intrinsic)")
    ax.legend(fontsize=8); ax.grid(alpha=.3)
    ax=axs[2]
    # local power exponent theta_eff vs k (shows '1/k law' is window artifact)
    sig=data[2986][0]
    ks=np.arange(15,320,5); th=[]
    for k in ks:
        k1,k2=k-10,k+10; x=np.log(np.arange(k1,k2+1,dtype=float)); yy=np.log(sig[k1-1:k2])
        A=np.vstack([np.ones_like(x),x]).T; c,*_=np.linalg.lstsq(A,yy,rcond=None); th.append(-c[1])
    ax.plot(ks,th,"b-",label=r"local power exponent $\theta_{\rm eff}(k)$")
    ax.axhline(1.0,color="r",ls="--",lw=1,label=r"$\theta=1$ (the 'preliminary' law)")
    ax.set_xlabel("k"); ax.set_ylabel(r"$\theta_{\rm eff}$"); ax.set_ylim(0,12)
    ax.set_title("power-law exponent drifts (no power law)")
    ax.legend(fontsize=8); ax.grid(alpha=.3)
    fig.tight_layout()
    fn=os.path.join(ROOT,"s2","data","spectrum_law.png"); fig.savefig(fn,dpi=130)
    print("saved",fn)

# ---- Richardson extrapolation of intrinsic top spectrum (N=2986) ----
print("\n### 外推 T->inf (N=2986): 假设 sigma(T)=sigma_inf - a/T (用 T=20,40) ; 报告 sigma_40 作为下界")
s10,s20,s40=[Tdata[T][0] for T in [10.0,20.0,40.0]]
print(" k   sigma(T10)   sigma(T20)   sigma(T40)   extrapolated sigma_inf (1/T fit)")
for k in [1,2,3,5,10,15,20,30,40,50,60,100]:
    a=2*(s40[k-1]-s20[k-1])*20  # sigma_inf - a/T : from 20,40
    sinf=s40[k-1]+(s40[k-1]-s20[k-1])
    print("%3d  %.5e  %.5e  %.5e    %.5e"%(k,s10[k-1],s20[k-1],s40[k-1],sinf))

# ---- kappa * T / alpha table (final) ----
print("\n### final kappa table")
rows=[]
for (N,dt,T) in [(2986,0.05,10.0),(2986,0.05,20.0),(2986,0.05,40.0),(14002,0.05,10.0),
                 (30030,0.05,10.0),(30030,0.05,20.0),(90014,0.05,10.0),(90014,0.05,20.0)]:
    sig,delta,alpha,norm=get(N,dt,T); n=len(sig); k1,k2=int(0.2*n),int(0.55*n)
    for _ in range(6):
        x=np.arange(k1,k2+1,dtype=float); yy=np.log(sig[k1-1:k2]); A=np.vstack([np.ones_like(x),x]).T
        c,*_=np.linalg.lstsq(A,yy,rcond=None); kap=-c[1]
        k1=max(2,int(4.0/kap)); k2=min(n-1,int(12.0/kap))
        if k2-k1<15: break
    R2=1-((yy-A@c)**2).sum()/((yy-yy.mean())**2).sum()
    rows.append((N,T,kap,R2,k1,k2,alpha))
    print("N=%-6d T=%-2g kappa=%.5f R2=%.5f  window[%d,%d]  kappa*T/alpha=%.2f  kappa*T*logN=%.2f"%(
        N,T,kap,R2,k1,k2,kap*T/alpha,kap*T*math.log(N)))
json.dump([dict(N=int(N),T=float(T),kappa=float(k),R2=float(r),window=[int(a),int(b)],alpha=float(al)) for (N,T,k,r,a,b,al) in rows],
          open(os.path.join(ROOT,"s2","data","kappa_table.json"),"w"),indent=1)
print("saved s2/data/kappa_table.json")
