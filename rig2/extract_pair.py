
"""rig2/extract_pair.py -- 复跑 h7 的联合 (b,psi) FEM 上确界, 保存最优系数向量.
用法: ./.venv/bin/python rig2/extract_pair.py N bg bf fine coarse ngq seed iters k out
输出 npz: nodes_bn, un, c(f 侧 b(m) 系数, 含边界 0), d(psi 侧系数, 含边界 0), Q, arith, model
"""
import numpy as np, math, json, sys, time
sys.path.insert(0,'.')
exec(open('h7/lib2.py').read())

def run(N, bg, bf=0.1, fine=4001, coarse=None, ngq=3, seed=1, iters=800, k=8, out='rig2/pair.npz'):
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
    dl=delta_N(N)
    bn_full=np.concatenate([[0.0],c,[0.0]])
    d_full=np.concatenate([[0.0],d,[0.0]])
    np.savez(out, nodes_bn=bn, un=un, c=bn_full, d=d_full, N=N, bg=bg, bf=bfa, ag=ag,
             Kmax=Kmax, Q=sig, arith=arith, model=model, delta=dl, coarse=coarse, fine=fine)
    print("N=%d bg=%.3f coarse=%d fine=%d ng=%d nb=%d Q=%.10f Q/d=%.8f arith=%.10f model=%.10f %.1fs"%(
        N,bg,coarse,fine,len(un),len(bn),sig,sig/dl,arith,model,time.time()-t0),flush=True)
    return sig

if __name__=='__main__':
    N=int(sys.argv[1]); bg=float(sys.argv[2]); bf=float(sys.argv[3]); fine=int(sys.argv[4])
    coarse=int(sys.argv[5]); ngq=int(sys.argv[6]); seed=int(sys.argv[7]); iters=int(sys.argv[8]); k=int(sys.argv[9])
    out=sys.argv[10]
    run(N,bg,bf,fine,coarse,ngq,seed,iters,k,out)
