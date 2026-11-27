
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h5/lib.py').read())
ag=0.1005
N=2986; bg=1.8995; fine=4001; coarse=161
al=1.0/math.log(N); be=0.125
bn=make_bn(N); bf=bn[-1]/N
Kmax=int(math.ceil(bf+bg-1e-12))-1
un=make_psi_nodes(ag,bg,list(range(1,Kmax+1)),fine=fine,coarse=coarse)
Lam=sieve_Lambda(int(bg*N)+10)
Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
Car,Cmd=build_C_new(N,bn,un,Lam,ag,bg,Kmax,ngq=3)
C=(Car+Cmd).tocsr()
lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; sig=math.sqrt(max(lam[0],0))
d=Qv[:,0]; c=band_solve(Mb,C@d)
nf=math.sqrt(float(c@band_mv(Mb,c))); nv=math.sqrt(float(d@band_mv(Mg,d)))
print("sig",sig,"nf",nf,"nv",nv,"d@Mg d",float(d@band_mv(Mg,d)))
c=c/nf; d=d/nv
print("matrix arith", float(c@(Car@d)), "model", float(c@(Cmd@d)))
psi=np.concatenate([[0.0],d,[0.0]]); cfull=np.concatenate([[0.0],c,[0.0]])
print("psi stats", np.max(np.abs(psi)), "cfull stats", np.max(np.abs(cfull)))
print("||b||_Mb", math.sqrt(float(cfull[1:-1]@band_mv(Mb,cfull[1:-1]))))
# manual, l=1 only
tot=0.0; cnt=0
for m in range(2,int(bn[-1])):
    if math.gcd(m,N)!=1 or Lam[m]==0: continue
    bm=float(np.interp(float(m),bn,cfull))
    for sgn,l in ((1,1),(-1,1)):
        n = m+l*N if sgn==1 else l*N-m
        if n<=0 or n<ag*N or n>bg*N or n>=len(Lam): continue
        ln=Lam[n]
        if ln==0: continue
        u=n/N; ps=float(np.interp(u,un,psi)); g=ps*math.sqrt(u)
        tot += bm*Lam[m]*ln*math.sqrt(u)/N*ps; cnt+=1
print("manual l=1 arith",tot,"count",cnt)
