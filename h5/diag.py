
"""h5/diag.py -- 诊断：新恒等式下最优解用了哪些通道（修正 minus 类符号）。"""
import numpy as np, math, json, sys
sys.path.insert(0,'.')
exec(open('h5/lib.py').read())
ag = 0.1005

def run(N,bg,fine=4001,coarse=161,seed=1):
    al=1.0/math.log(N); be=0.125
    bn=make_bn(N); bf=bn[-1]/N
    Kmax=int(math.ceil(bf+bg-1e-12))-1
    un=make_psi_nodes(ag,bg,list(range(1,Kmax+1)),fine=fine,coarse=coarse)
    Lam=sieve_Lambda(int(bg*N)+10)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    Car,Cmd=build_C_new(N,bn,un,Lam,ag,bg,Kmax,ngq=3)
    C=(Car+Cmd).tocsr()
    lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=seed,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; sig=math.sqrt(max(lam[0],0))
    d=Qv[:,0]; c=band_solve(Mb,C@d)
    nf=math.sqrt(float(c@band_mv(Mb,c))); nv=math.sqrt(float(d@band_mv(Mg,d)))
    c=c/nf; d=d/nv
    print("N=%d bg=%.3f Kmax=%d Q=%.6f  [matrix] arith=%.6f model=%.6f sum=%.6f"%(
        N,bg,Kmax,sig,float(c@(Car@d)),float(c@(Cmd@d)),float(c@(Car@d))+float(c@(Cmd@d))))
    psi=np.concatenate([[0.0],d,[0.0]]); cfull=np.concatenate([[0.0],c,[0.0]])
    def gval(u): return float(np.interp(u,un,psi))*math.sqrt(u)
    def bval(m): return float(np.interp(float(m),bn,cfull))
    parts={}
    for l in range(1,int(math.floor(bg))+2):
        for sgn,tag in ((1,'plus'),(-1,'minus')):
            tot=0.0
            for m in range(2,int(bn[-1])):
                if math.gcd(m,N)!=1: continue
                lm=Lam[m]
                if lm==0.0: continue
                bm=bval(m)
                if bm==0.0: continue
                n = m+l*N if sgn==1 else l*N-m
                if n<=0 or n>=len(Lam) or n<ag*N or n>bg*N: continue
                ln=Lam[n]
                if ln==0.0: continue
                tot += sgn*bm*lm*ln*math.sqrt(n/N)/N * gval(n/N)
            parts['%s_l%d'%(tag,l)]=tot
    print("arith by class (l=1/2/3+):", {k:round(abs(v),4) for k,v in parts.items() if abs(v)>2e-3})
    print("sum arith = %.6f"%sum(parts.values()))
    # model by k
    xg,wg=np.polynomial.legendre.leggauss(4); t=(xg+1.0)/2.0
    mods={}
    for k in range(1,Kmax+1):
        Sk=S_sing(k*N); tot=0.0
        for e in range(len(bn)-1):
            h=bn[e+1]-bn[e]; w=bn[e]+h*t; wt=h*wg/2.0
            bw=cfull[e]*(1-t)+cfull[e+1]*t
            tot += -Sk/N*float(np.sum(wt*bw*(np.array([gval(q) for q in k+w/N])-np.array([gval(q) for q in k-w/N]))))
        mods[k]=tot
    mm={k:round(v,5) for k,v in mods.items() if abs(v)>1e-4}
    print("model by k:",mm,"sum=%.6f"%sum(mods.values()))
    # ||v_g||^2 split by u ranges (exact element quadratic form)
    segs=[]
    for i in range(len(un)-1):
        h=un[i+1]-un[i]; uu=un[i]+h*t; wt=h*wg/2.0
        s=float(np.sum(wt*W_fun(uu,N,al,be)))/(2*math.pi*h*h)*(psi[i+1]-psi[i])**2
        segs.append((un[i],un[i+1],s))
    T=sum(s for a,b,s in segs)
    def fr(lo=0.0,hi=1e9): return sum(s for a,b,s in segs if a>=lo-1e-12 and b<=hi+1e-12)/T
    print("||v_g||^2=%.4g  frac u<0.9: %.3f  [0.9,1.1]: %.3f  (1.1,1.9): %.3f  u>1.9: %.3f  u>3: %.3f"%(
        T,fr(0,0.9),fr(0.9,1.1),fr(1.1,1.9),fr(1.9),fr(3.0)))
    print("g at [1,1.5,1.9,2,3,5,10]:", [round(gval(u),4) for u in [1.0,1.5,1.9,2.0,3.0,5.0,10.0] if u<bg])
    return sig

if __name__=='__main__':
    N=int(sys.argv[1]); bg=float(sys.argv[2])
    fine=int(sys.argv[3]) if len(sys.argv)>3 else 4001
    coarse=int(sys.argv[4]) if len(sys.argv)>4 else 161
    run(N,bg,fine,coarse)
