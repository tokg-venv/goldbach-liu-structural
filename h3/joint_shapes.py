
import numpy as np, math, sys, json
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
out={}
for N in [22054,30030,40026]:
    d=np.load('h3/shape2_N%d.npz'%N)
    bn=d['bnodes']; b=d['b']; un=d['un']; psi=d['psi']; lams=d['lams']
    bfull=np.concatenate([[0.0],b,[0.0]]); psifull=np.concatenate([[0.0],psi,[0.0]])
    sig=np.sqrt(lams)
    ab=np.abs(bfull); mx=ab.max(); ip=int(np.argmax(ab))
    def rng(thr):
        ii=np.where(ab>thr*mx)[0]; return bn[ii].min(),bn[ii].max()
    r10=rng(0.1); r50=rng(0.5); r1=rng(0.01)
    m_peak=bn[ip]; M=(r10[0]+r10[1])/2; H=r10[1]-r10[0]
    print("="*70)
    print("N=%d  sigma=%.6f (2nd %.6f, 3rd %.6f)  delta_N=%.6f  Q/delta=%.4f"%(N,sig[0],sig[1],sig[2],delta_N(N),sig[0]/delta_N(N)))
    print("  b: peak %.4g at m=%.3f; |b|>10%%: [%.2f, %.1f] H=%.1f, M_center=%.1f, H/M=%.3f; |b|>50%%: [%.2f, %.1f]; |b|>1%%: [%.1f, %.0f]"%(
        bfull[ip],m_peak,r10[0],r10[1],H,M,H/M,r50[0],r50[1],r1[0],r1[1]))
    # |b| at m=10,100,1000,3000
    print("  b at m=10,30,100,300,1000,3000:",[round(float(np.interp(x,bn,bfull)),3) for x in (10,30,100,300,1000,3000)])
    g=np.sqrt(un)*psifull; ag=np.abs(g); mg=ag.max(); ig=int(np.argmax(ag))
    def gr(thr):
        jj=np.where(ag>thr*mg)[0]; return un[jj].min(),un[jj].max()
    g10=gr(0.1); g50=gr(0.5); g1=gr(0.01)
    print("  g: peak %.4g at u=%.5f ; |g|>50%%: [%.4f,%.4f]; |g|>10%%: [%.4f,%.4f]; |g|>1%%: [%.4f,%.4f]"%(mg,un[ig],g50[0],g50[1],g10[0],g10[1],g1[0],g1[1]))
    # frequency band tau=-log(Nu)
    print("  g tau-band: [%.3f, %.3f]  (u 1.9..0.1); sources at u=1: tau=%.6f"%( -math.log(N*1.8995), -math.log(N*0.1005), -math.log(N*1.0)))
    # g values at u=0.9,1,1.1
    print("  g(0.9),g(1),g(1.1)=",[round(float(np.interp(x,un,g)),4) for x in (0.9,1.0,1.1)])
    # J value and arith/model split for optimal b
    al=1.0/math.log(N); be=0.125; Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    ag_=0.1005; bg_=1.8995
    un2=un; Mg,_=build_Mg(un2,N,al,be)
    C=build_C(N,bn,un2,Lam,S,ngq=3)
    Car=build_C(N,bn,un2,Lam,S,ngq=3,arith_only=True)
    Cmo=build_C(N,bn,un2,Lam,S,ngq=3,model_only=True)
    ci=bfull[1:-1]
    Bar=float(ci@(Car@psifull[1:-1])); Bmo=float(ci@(Cmo@psifull[1:-1])); Bt=float(ci@(C@psifull[1:-1]))
    print("  B_arith=%+.6f  B_model=%+.6f  B_total=%+.6f  |arith|/total=%.3f"%(Bar,Bmo,Bt,abs(Bar)/abs(Bt) if Bt else 0))
    out[str(N)]=dict(sigma=sig[:5].tolist(),Q_over_delta=sig[0]/delta_N(N),delta=delta_N(N),
        b_peak=float(m_peak),b_peak_val=float(bfull[ip]),b_r10=[float(r10[0]),float(r10[1])],H=float(H),M=float(M),HM=float(H/M),
        b_r50=[float(r50[0]),float(r50[1])],b_r1=[float(r1[0]),float(r1[1])],
        g_peak_u=float(un[ig]),g_peak=float(mg),g_r50=[float(g50[0]),float(g50[1])],g_r10=[float(g10[0]),float(g10[1])],g_r1=[float(g1[0]),float(g1[1])],
        tau_band=[-math.log(N*1.8995),-math.log(N*0.1005)],B_arith=Bar,B_model=Bmo,B_total=Bt,
        b_at=[float(np.interp(x,bn,bfull)) for x in (10,30,100,300,1000,3000)])
json.dump(out,open('h3/shapes.json','w'),indent=1)
