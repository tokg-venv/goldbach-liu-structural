"""h8/bound_scan.py -- 对偶 Hexagon：h5 一般恒等式的绝对值上界 sup 的数值计算。

思路：恒等式（support-separated (f,g)）给出
  <T_N v_g, v_f> = Theta_P - Theta_K
对右端取绝对值：
  |<T_N v_g,v_f>| <= B(|f|,|g|),
  B = (1/N) sum_{(m,N)=1} Lambda(m)|f(m/N)| [ sum_{l=1}^{L+} Lambda(m+lN)|g((m+lN)/N)|
                                           + sum_{l=1}^{L-} Lambda(lN-m)|g((lN-m)/N)| ]
      + sum_{k=1}^{Kmax} |S(kN)| * int |f(u)| (|g(u+k)|+|g(k-u)|) du
B 对 (|f|,|g|) 是**非负双线性型**，故
  sup_{f,g} B/(||v_f|| ||v_g||) = 最大广义奇异值 sigma_1(C_abs; Mb, Mg)
（非负性使 sup over c>=0 等于 sup over all c）。
所以 sigma_1(C_abs) 是"上界路线"能给出的最好常数 —— 这次计算是决定性的。
"""
import numpy as np, math, json, sys, time
sys.path.insert(0, '.')
exec(open('h5/lib.py').read())

Tn = {2986:0.621032,4006:0.553771,10006:0.371648,14002:0.338172,22054:0.284334,30030:0.348450,40026:0.241971,60060:0.198000}
ag = 0.1005

def build_C_abs(N, nodes_b, un, Lam, ag, bg, Kmax, ngq=3):
    """同 build_C_new 但所有贡献取 |.| （即把 + 支、- 支、以及 model 的两个移位都变成正贡献）。"""
    dof_b = dof_map(nodes_b); dof_g = dof_map(un)
    nb = len(nodes_b)-2; ng = len(un)-2; R = nodes_b[-1]
    rows=[];cols=[];vals=[]
    Lmax = int(math.floor(bg))+2
    for m in range(2,int(R)):
        if math.gcd(m,N) != 1: continue
        lm = Lam[m]
        if lm == 0.0: continue
        i = int(np.searchsorted(nodes_b,float(m)))
        if i >= len(nodes_b) or abs(nodes_b[i]-m) > 1e-9: continue
        ib = dof_b[i]
        if ib < 0: continue
        for l in range(1, Lmax+1):
            n = m + l*N
            if n > bg*N: break
            if n < ag*N: continue
            ln = Lam[n]
            if ln == 0.0: continue
            u = n/N; gam = lm*ln*math.sqrt(u)/N
            for j,ww in pweights(un,dof_g,u):
                rows.append(ib); cols.append(j); vals.append(gam*ww)
        for l in range(1, Lmax+2):
            n = l*N - m
            if n <= 0: continue
            if n > bg*N: break
            if n < ag*N: continue
            ln = Lam[n]
            if ln == 0.0: continue
            u = n/N; gam = lm*ln*math.sqrt(u)/N
            for j,ww in pweights(un,dof_g,u):
                rows.append(ib); cols.append(j); vals.append(gam*ww)
    Car = coo_matrix((vals,(rows,cols)),shape=(nb,ng)).tocsr()
    rows=[];cols=[];vals=[]
    xg,wg = np.polynomial.legendre.leggauss(ngq)
    for k in range(1, Kmax+1):
        Sk = S_sing(k*N); coef = Sk/N
        for e in range(len(nodes_b)-1):
            h = nodes_b[e+1]-nodes_b[e]; t = (xg+1.0)/2.0
            w = nodes_b[e]+h*t; wt = h*wg/2.0
            for q in range(ngq):
                base = coef*wt[q]
                bw = [(dof_b[e],1.0-t[q]),(dof_b[e+1],t[q])]
                for jb,wb in bw:
                    if jb < 0 or wb == 0.0: continue
                    for u in (k + w[q]/N, k - w[q]/N):
                        if u <= ag or u >= bg: continue
                        v = base*wb*math.sqrt(u)
                        for jg,wg_ in pweights(un,dof_g,u):
                            rows.append(jb); cols.append(jg); vals.append(v*wg_)
    Cmd = coo_matrix((vals,(rows,cols)),shape=(nb,ng)).tocsr()
    return Car, Cmd

def run(N,bg,fine=1001,coarse=161,seed=1,iters=800):
    t0=time.time()
    al=1.0/math.log(N); be=0.125
    bn=make_bn(N); bf=bn[-1]/N
    Kmax=int(math.ceil(bf+bg-1e-12))-1
    ints=list(range(1,Kmax+1))
    un=make_psi_nodes(ag,bg,ints,fine=fine,coarse=coarse)
    Lam=sieve_Lambda(int(bg*N)+10)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    # (1) 签名版：复现 h5 的 Q（流水线 sanity check）
    Car,Cmd=build_C_new(N,bn,un,Lam,ag,bg,Kmax,ngq=3)
    Cs=(Car+Cmd).tocsr()
    lam,Qv,it=joint_sup(Cs,Mb,Mg,k=8,iters=iters,seed=seed,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; Q=math.sqrt(max(lam[0],0))
    d=Qv[:,0]; c=band_solve(Mb,Cs@d)
    nf=math.sqrt(float(c@band_mv(Mb,c))); nv=math.sqrt(float(d@band_mv(Mg,d)))
    c=c/nf; d=d/nv
    arith=float(c@(Car@d)); model=float(c@(Cmd@d))
    # (2) 绝对值版：上界 sup
    Ab,Am=build_C_abs(N,bn,un,Lam,ag,bg,Kmax,ngq=3)
    Ca=(Ab+Am).tocsr()
    lam2,Qv2,it2=joint_sup(Ca,Mb,Mg,k=8,iters=iters,seed=seed,tol=1e-13)
    lam2=np.asarray(lam2)[::-1]; Qv2=Qv2[:,::-1]; B=math.sqrt(max(lam2[0],0))
    d2=Qv2[:,0]; c2=band_solve(Mb,Ca@d2)
    nf2=math.sqrt(float(c2@band_mv(Mb,c2))); nv2=math.sqrt(float(d2@band_mv(Mg,d2)))
    c2=c2/nf2; d2=d2/nv2
    Ba=float(c2@(Ab@d2)); Bm_=float(c2@(Am@d2))
    dl=delta_N(N)
    out=dict(N=N,bg=bg,Kmax=Kmax,delta=dl,
             Q=Q,Q_over_delta=Q/dl,Q_over_Tn=(Q/Tn[N] if N in Tn else None),
             arith=arith,model=model,
             B=B,B_over_delta=B/dl,B_over_Tn=(B/Tn[N] if N in Tn else None),
             B_arith=Ba,B_model=Bm_,B_ratio_model=(Bm_/B if B>0 else None),
             nb=int(Cs.shape[0]),ng=int(Cs.shape[1]),iters=int(it)+int(it2),
             secs=round(time.time()-t0,1))
    print("N=%6d bg=%5.1f Kmax=%3d | Q=%.6f Q/d=%.4f Q/|T|=%.3f | B=%.6f B/d=%.3f B/|T|=%.3f (B_arith/B=%.2f) | nb=%d ng=%d %.1fs"%(
        N,bg,Kmax,Q,Q/dl,(Q/Tn[N] if N in Tn else float('nan')),
        B,B/dl,(B/Tn[N] if N in Tn else float('nan')),(Ba/B if B>0 else float('nan')),
        Cs.shape[0],Cs.shape[1],time.time()-t0),flush=True)
    return out

if __name__=='__main__':
    N=int(sys.argv[1]); bgs=[float(x) for x in sys.argv[2].split(',')]
    fine=int(sys.argv[3]) if len(sys.argv)>3 else 1001
    coarse=int(sys.argv[4]) if len(sys.argv)>4 else 161
    res=[]
    for bg in bgs:
        res.append(run(N,bg,fine,coarse))
    json.dump(res,open('h8/bound_%d.json'%N,'w'),indent=1)
