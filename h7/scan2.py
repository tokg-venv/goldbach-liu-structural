"""h7/scan2.py -- 参数化联合 (b,psi) 上确界: 修正 delta, 可调 b_f, b_g, 网格.
用法: ./.venv/bin/python h7/scan2.py N bg [bf] [fine] [coarse] [ngq] [seed] [iters] [k]
输出 JSON: h7/scan2_N_bg_bf.json
"""
import numpy as np, math, json, sys, time
sys.path.insert(0,'.')
exec(open('h7/lib2.py').read())

Tn = {2986:0.621032,4006:0.553771,10006:0.371648,14002:0.338172,22054:0.284334,30030:0.348450,40026:0.241971,60060:0.198000,18006:None}

def run(N, bg, bf=0.1, fine=4001, coarse=None, ngq=3, seed=1, iters=800, k=8, verbose=True, save=True):
    t0=time.time()
    al=1.0/math.log(N); be=0.125
    R=int(round(bf*N))-1
    bfa=R/N
    ag=bfa+2.0/N
    bn=make_bn(N,R)
    Kmax=int(math.ceil(bfa+bg-1e-12))-1
    half=bfa+1e-4
    if coarse is None: coarse=max(161,int(round(4*(bg-ag))))
    un=make_psi_nodes(ag,bg,list(range(1,Kmax+1)),fine=fine,coarse=coarse,half=half)
    Lam=sieve_Lambda(int(bg*N)+10)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    Car,Cmd=build_C_new(N,bn,un,Lam,ag,bg,Kmax,ngq=ngq)
    C=(Car+Cmd).tocsr()
    lam,Qv,it=joint_sup(C,Mb,Mg,k=k,iters=iters,seed=seed,tol=1e-13)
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
    out=dict(N=N,bg=bg,bf=bfa,R=R,Kmax=Kmax,ag=ag,delta=dl,Q=sig,Q_over_delta=sig/dl,
             Tn=Tn.get(N),Q_over_Tn=(sig/Tn[N] if Tn.get(N) else None),
             sigma2=math.sqrt(max(lam[1],0)),sigma3=math.sqrt(max(lam[2],0)),
             arith=arith,model=model,mstar=mstar,tau_f=-math.log(mstar),
             g50=[float(un[jj].min()),float(un[jj].max())],gmax=float(gabs.max()),
             nb=int(C.shape[0]),ng=int(C.shape[1]),nnz=int(C.nnz),iters=int(it),
             fine=fine,coarse=coarse,ngq=ngq,seed=seed,secs=round(time.time()-t0,1))
    out['tau_g']=[-math.log(N*bg),-math.log(N*ag)]
    if verbose:
        print("N=%6d bf=%.4f bg=%7.3f Kmax=%3d Q=%.6f Q/d=%.5f Q/|T|=%.4f arith=%.4f model=%.4f m*=%.2f nb=%d ng=%d it=%d %.1fs"%(
            N,bfa,bg,Kmax,sig,sig/dl,(sig/Tn[N] if Tn.get(N) else float('nan')),arith,model,mstar,C.shape[0],C.shape[1],it,time.time()-t0),flush=True)
    if save:
        json.dump(out,open('h7/scan2_%d_%g_%g.json'%(N,bg,bfa),'w'),indent=1)
    return out

if __name__=='__main__':
    N=int(sys.argv[1]); bg=float(sys.argv[2])
    bf=float(sys.argv[3]) if len(sys.argv)>3 else 0.1
    fine=int(sys.argv[4]) if len(sys.argv)>4 else 4001
    coarse=int(sys.argv[5]) if len(sys.argv)>5 else 0
    ngq=int(sys.argv[6]) if len(sys.argv)>6 else 3
    seed=int(sys.argv[7]) if len(sys.argv)>7 else 1
    iters=int(sys.argv[8]) if len(sys.argv)>8 else 800
    run(N,bg,bf,fine,(coarse if coarse>0 else None),ngq,seed,iters)
