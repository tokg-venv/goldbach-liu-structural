
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT+"/s2")
import numpy as np, spec

def loadE(N,dt,T):
    fn2=os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz"%(N,dt,T))
    if os.path.exists(fn2):
        z=np.load(fn2); ev=z["ev"]
        d=spec.load_s2(N,dt,T)
        # need matrices? no
        return dict(N=N,dt=dt,T=T,ev=ev,delta=d["delta"],alpha=d["alpha"],n=len(ev))
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)))
    d={k:z[k] for k in z.files}
    M=dt*d["E"]/d["den"]; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T))
    return dict(N=N,dt=dt,T=T,ev=ev,delta=float(d["delta"]),alpha=float(d["alpha"]),n=len(ev),E=d["E"],den=d["den"])

# ---------- 1) band-limited collapse acceptance (s/e 0.4: Gaussian width .6, xi=0) ----------
def band_accept(N=2986,dt=0.1,T=10.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)))
    d={k:z[k] for k in z.files}
    M=dt*d["E"]/d["den"]; M=0.5*(M+M.conj().T)
    ts=np.arange(-T,T+1e-9,dt); nt=len(ts); alpha=float(d["alpha"]); beta=float(d["beta"])
    vals={}
    for w in [0.4,0.6,0.8,1.0]:
        g=np.exp(-0.5*(ts/w)**2); g=g/np.linalg.norm(g)
        x=np.concatenate([g,g])   # low-freq symmetric mode on both lines
        x=x/np.linalg.norm(x)
        vals[w]=float(x@M@x)
    return vals
print("=== band-limited low-frequency mode Rayleigh quotient <T h,h>/||h||^2 (N=2986) ===")
for w,v in band_accept().items(): print("  width=%.1f : %.3e"%(w,v))

# ---------- 2) eigenvector frequency content (T=20, N=2986) ----------
def eigen_probe(N=2986,dt=0.05,T=20.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)))
    d={k:z[k] for k in z.files}
    M=dt*d["E"]/d["den"]; M=0.5*(M+M.conj().T)
    ts=np.arange(-T,T+1e-9,dt); nt=len(ts)
    ev,V=np.linalg.eigh(M)
    idx=np.argsort(np.abs(ev))[::-1]
    print("=== eigenvector frequency content, N=2986 T=20 dt=.05 (nt=%d) ==="%nt)
    print(" k   |lam|      |  wt in t (PR_t)  |  mean |xi|  | xi_peak |  top-3 freqs")
    for k in [1,5,10,20,50,100,200]:
        i=idx[k-1]; v=V[:,i]; lam=ev[i]
        # amplitude in t: combine lines
        v1=v[:nt]; v2=v[nt:]
        amp=np.abs(v1)**2+np.abs(v2)**2
        amp=amp/amp.sum()
        L=nt*dt
        xi=np.fft.fftfreq(nt,d=dt)*2*np.pi
        # spectrum of each line (weighted by line norm)
        F=np.abs(np.fft.fft(v1))**2+np.abs(np.fft.fft(v2))**2
        F=F/F.sum()
        meanabs=float((F*np.abs(xi)).sum())
        ipk=int(np.argmax(F)); peak=float(xi[ipk])
        ordr=np.argsort(F)[::-1][:3]
        top3=[(round(float(xi[j]),2), round(float(F[j]),3)) for j in ordr]
        print("%3d  %.4e  |  %.3f           |  %.2f    | %7.2f | %s"%(k,abs(lam),1/float((amp**2).sum()),meanabs,peak,top3))
    return
eigen_probe()

# ---------- 3) universality / collapse ----------
print("\n=== universality: sigma_k/||T|| and sigma_k/delta_N across N (dt=.05,T=10) ===")
Ds={}
for N in [2986,14002,30030,90014]:
    fn2=os.path.join(ROOT,"s2","data","spec_N%d_dt0.05_T10.npz"%N)
    z=np.load(fn2); ev=z["ev"]; meta=json.loads(str(z["meta"]))
    Ds[N]=dict(sig=np.sort(np.abs(ev))[::-1], delta=meta["delta"], norm=float(np.sort(np.abs(ev))[::-1][0]), alpha=meta["alpha"])
ks=[1,2,3,5,8,10,15,20,30,40,50,60,80,100,150]
print(" k    "+"".join("  s/s1(N=%-6d) "%N for N in Ds)+" | "+"".join("  s/dN(N=%-6d) "%N for N in Ds))
for k in ks:
    row1="".join("%10.4f      "%(Ds[N]["sig"][k-1]/Ds[N]["sig"][0]) for N in Ds)
    row2="".join("%10.4f      "%(Ds[N]["sig"][k-1]/Ds[N]["delta"]) for N in Ds)
    print("%4d %s| %s"%(k,row1,row2))

# ---------- 4) careful kappa fits (adaptive window based on kappa) ----------
print("\n=== adaptive kappa fit: window k in [4/kappa, 12/kappa] ===")
print("N      T   kappa      R2        kappa*T   alpha       kappa*T/alpha")
for (N,dt,T) in [(2986,0.05,10.0),(2986,0.05,20.0),(2986,0.05,40.0),
                 (14002,0.05,10.0),(30030,0.05,10.0),(30030,0.05,20.0),(90014,0.05,10.0),(90014,0.05,20.0)]:
    fn2=os.path.join(ROOT,"s2","data","spec_N%d_dt%g_T%g.npz"%(N,dt,T))
    if os.path.exists(fn2):
        z=np.load(fn2); ev=z["ev"]; meta=json.loads(str(z["meta"])); alpha=meta["alpha"]
    else:
        z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)))
        d={k:z[k] for k in z.files}; M=dt*d["E"]/d["den"]; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T)); alpha=float(d["alpha"])
    sig=np.sort(np.abs(ev))[::-1]; n=len(sig)
    # initial guess from wide window
    k1,k2=int(0.25*n),int(0.6*n)
    for it in range(4):
        kk=np.arange(k1,k2+1,dtype=float); y=np.log(sig[k1-1:k2])
        A=np.vstack([np.ones_like(kk),kk]).T; coef,*_=np.linalg.lstsq(A,y,rcond=None)
        kap=-coef[1]
        k1=max(2,int(3.0/kap)); k2=min(n-1,int(12.0/kap))
        if k2-k1<20: break
    pred=A@coef; R2=1-((y-pred)**2).sum()/((y-y.mean())**2).sum()
    print("%-6d %-3g %.5f  %.6f   %.4f    %.5f     %.3f"%(N,T,kap,R2,kap*T,alpha,kap*T/alpha))
