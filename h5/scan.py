
"""h5/scan.py -- 新恒等式的联合 (b,psi) 上确界。用法:
   ./.venv/bin/python h5/scan.py N bg [fine] [coarse]
   bg=1.8995, fine 区只在整数 1 附近 => 应复现 h3 的 Q（旧恒等式）。
"""
import numpy as np, math, json, sys, time
sys.path.insert(0,'.')
exec(open('h5/lib.py').read())

Tn = {2986:0.621032,4006:0.553771,10006:0.371648,14002:0.338172,22054:0.284334,30030:0.348450,40026:0.241971,60060:0.198000}
ag = 0.1005

def run(N,bg,fine=4001,coarse=161,verbose=True,seed=1):
    t0=time.time()
    al=1.0/math.log(N); be=0.125
    bn=make_bn(N); bf=bn[-1]/N
    Kmax=int(math.ceil(bf+bg-1e-12))-1
    ints=list(range(1,Kmax+1))
    un=make_psi_nodes(ag,bg,ints,fine=fine,coarse=coarse)
    Lam=sieve_Lambda(int(bg*N)+10)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    Car,Cmd=build_C_new(N,bn,un,Lam,ag,bg,Kmax,ngq=3)
    C=(Car+Cmd).tocsr()
    lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=seed,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; sig=math.sqrt(max(lam[0],0))
    d=Qv[:,0]; c=band_solve(Mb,C@d)
    nf=math.sqrt(float(c@band_mv(Mb,c))); nv=math.sqrt(float(d@band_mv(Mg,d)))
    c=c/nf; d=d/nv
    arith=float(c@(Car@d)); model=float(c@(Cmd@d))
    bn_full=np.concatenate([[0.0],c,[0.0]]); babs=np.abs(bn_full)
    ii=np.where(babs>0.5*babs.max())[0]
    mstar=float(np.exp(np.mean(np.log(bn[ii])))) if len(ii) else float('nan')
    g=np.sqrt(un)*np.concatenate([[0.0],d,[0.0]]); gabs=np.abs(g)
    jj=np.where(gabs>0.5*gabs.max())[0]
    dl=delta_N(N)
    out=dict(N=N,bg=bg,Kmax=Kmax,delta=dl,Q=sig,Q_over_delta=sig/dl,
             Tn=Tn.get(N),Q_over_Tn=(sig/Tn[N] if N in Tn else None),
             sigma2=math.sqrt(max(lam[1],0)),sigma3=math.sqrt(max(lam[2],0)),
             arith=arith,model=model,mstar=mstar,tau_f=-math.log(mstar),
             g50=[float(un[jj].min()),float(un[jj].max())],gmax=float(gabs.max()),
             nb=int(C.shape[0]),ng=int(C.shape[1]),nnz=int(C.nnz),iters=int(it),
             secs=round(time.time()-t0,1))
    out['tau_g']=[-math.log(N*bg),-math.log(N*ag)]
    if verbose:
        print("N=%6d bg=%.4f Kmax=%d  Q=%.6f Q/d=%.4f Q/|T|=%.3f  arith=%.4f model=%.4f  m*=%.2f  g50=[%.3f,%.3f]  nb=%d ng=%d it=%d %.1fs"%(
            N,bg,Kmax,sig,sig/dl,(sig/Tn[N] if N in Tn else float('nan')),arith,model,mstar,un[jj].min(),un[jj].max(),
            C.shape[0],C.shape[1],it,time.time()-t0),flush=True)
    return out

if __name__=='__main__':
    N=int(sys.argv[1]); bg=float(sys.argv[2])
    fine=int(sys.argv[3]) if len(sys.argv)>3 else 4001
    coarse=int(sys.argv[4]) if len(sys.argv)>4 else 161
    o=run(N,bg,fine,coarse)
    json.dump(o,open('h5/scan_%d_%.4f.json'%(N,bg),'w'),indent=1)
