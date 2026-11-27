
import numpy as np, math, sys, json, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def make_bn(N,level=2):
    base=b_nodes(N)[0]
    ex=[np.arange(0.5,100.0,1.0), np.array([0.15,0.25,0.45,0.6,0.85,0.9,0.95]),
        np.arange(1.25,20.0,1.0), np.arange(100.5,200.0,1.0)]
    return np.unique(np.concatenate([base]+ex))
rows=[]
for N in [2986,4006,10006,14002,22054,30030,40026,60060]:
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn=make_bn(N); un=psi_nodes(ag,bg,3001,151)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    t=time.time(); lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; s=math.sqrt(max(lam[0],0))
    d=Qv[:,0]; c=band_solve(Mb,C@d); nf=math.sqrt(float(c@band_mv(Mb,c)))
    bfull=np.concatenate([[0.0],c/nf,[0.0]]); psif=np.concatenate([[0.0],d,[0.0]])
    ab=np.abs(bfull); mx=ab.max(); ii=np.where(ab>0.5*mx)[0]
    g=np.sqrt(un)*psif; ag_=np.abs(g); jj=np.where(ag_>0.5*ag_.max())[0]
    dl=delta_N(N)
    row=dict(N=N,sigma=s,delta=dl,Q_over_delta=s/dl,sig2=math.sqrt(max(lam[1],0)),nb=C.shape[0],ng=C.shape[1],
             nb50=int(len(ii)),m_lo50=float(bn[ii].min()),m_hi50=float(bn[ii].max()),
             m_peak=float(bn[int(np.argmax(ab))]),HM50=float((bn[ii].max()-bn[ii].min())/((bn[ii].max()+bn[ii].min())/2)),
             g50=[float(un[jj].min()),float(un[jj].max())],time=time.time()-t)
    rows.append(row)
    print("N=%6d sigma=%.6f Q/delta=%.4f (2nd/1st=%.3f) b50 m=[%.2f,%.1f] peak=%.2f H/M=%.2f g50=[%.4f,%.4f] %.1fs"%(
        N,s,s/dl,row['sig2']/s,row['m_lo50'],row['m_hi50'],row['m_peak'],row['HM50'],row['g50'][0],row['g50'][1],row['time']),flush=True)
json.dump(rows,open('h3/joint_scanN.json','w'),indent=1)
print("max Q/delta =",max(r['Q_over_delta'] for r in rows)," median=",np.median([r['Q_over_delta'] for r in rows]))
