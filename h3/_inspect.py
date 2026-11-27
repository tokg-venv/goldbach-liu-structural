
import numpy as np, math
for N in [22054,30030,40026]:
    d=np.load('h3/shape_N%d.npz'%N)
    bn=d['bnodes']; b=d['b']; un=d['un']; psi=d['psi']; sig=d['sigma']
    bfull=np.concatenate([[0.0],b,[0.0]]); psifull=np.concatenate([[0.0],psi,[0.0]])
    print("=== N=%d sigma=%.5f  (2nd %.5f)"%(N,sig[0],sig[1]))
    ab=np.abs(bfull); mx=ab.max(); imx=int(np.argmax(ab))
    print("  b: peak %.4g at m=%.3f ; sum|b|=%.3g"%(mx,bn[imx],ab.sum()))
    for thr in [0.5,0.1,0.01,0.001]:
        ii=np.where(ab>thr*mx)[0]
        print("    |b|>%5.1f%%max : %4d nodes, m in [%.3f, %.1f]"%(100*thr,len(ii),bn[ii].min(),bn[ii].max()))
    ii=np.where(bn<=40)[0]
    print("  b(m), m<=40:", [(round(float(bn[i]),2),round(float(bfull[i]),3)) for i in ii if abs(bfull[i])>0.005*mx])
    g=np.sqrt(un)*psifull; ag=np.abs(g); mg=ag.max(); ig=int(np.argmax(ag))
    print("  g: peak %.4g at u=%.4f"%(mg,un[ig]))
    for thr in [0.5,0.1,0.01]:
        jj=np.where(ag>thr*mg)[0]
        print("    |g|>%5.1f%%max : u in [%.4f, %.4f]"%(100*thr,un[jj].min(),un[jj].max()))
    # energy fraction of g in bands
    alpha=1.0/math.log(N); beta=0.125
    h=np.diff(un); dpsi=np.diff(psifull)/h; um=0.5*(un[:-1]+un[1:])
    Nu=N*um; W=(Nu**(2*alpha)*um**3)/(1.0+Nu**(-2*(beta-alpha)))
    e=W*dpsi**2*h; tot=e.sum()
    print("  g energy: (0.9,1.1)=%.3f  (0.8,1.2)=%.3f  outside=%.4f"%(e[(um>0.9)&(um<1.1)].sum()/tot,e[(um>0.8)&(um<1.2)].sum()/tot,e[(um<0.8)|(um>1.2)].sum()/tot))
    # b energy fraction vs m
    kap=bn[1:-1]**(2*alpha)/(1.0+bn[1:-1]**(-2*(beta-alpha)))
    # crude: diag*bfull^2
    print("  b: |b| at m=100,300,1000:", [round(float(bfull[np.searchsorted(bn,x)]),4) for x in (100,300,1000)])
