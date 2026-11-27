import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
exec(open(ROOT+"/h4/eig_diag.py").read().split('if __name__')[0])

def bandmask(tau, lo, hi):
    m=((tau>=lo)&(tau<hi)).astype(complex); return m

def proj_rows(nt, mask):
    k=np.arange(nt); D=np.exp(-2j*np.pi*np.outer(k,k)/nt)
    return (D.conj().T@np.diag(mask)@D)/nt

def family_norm(M,nt,alpha,beta,c,N):
    """exact sup of |<T v_g,v_f>|/(||v_g||||v_f||) over the Riesz-pair family with
       f supported in u<c  (tau>-log(cN), and tau<=-log2 for atoms m>=2)
       g supported in u in (c,2-c) (tau in (-log(N(2-c)), -log(cN)))."""
    tau=2*np.pi*np.fft.fftfreq(nt,0.1)
    tc=-math.log(c*N)
    F=bandmask(tau,tc,-math.log(2.0))
    G=bandmask(tau,-math.log(N*(2.0-c)),tc)
    Pf=proj_rows(nt,F); Pg=proj_rows(nt,G)
    PF=np.zeros((2*nt,2*nt),complex); PF[:nt,:nt]=Pf; PF[nt:,nt:]=Pf
    PG=np.zeros((2*nt,2*nt),complex); PG[:nt,:nt]=Pg; PG[nt:,nt:]=Pg
    D=PG@M@PF
    sv=np.linalg.svd(D,compute_uv=False)
    # H_N energy fractions of the singular vectors
    U,S,Vh=np.linalg.svd(D)
    return dict(c=c,tau_c=tc,Fband=[tc,-math.log(2.0)],Gband=[-math.log(N*(2.0-c)),tc],
                sv=float(sv[0]), svs=[float(x) for x in sv[:4]])

for N,refQ in [(30030,0.14793),(22054,0.10617),(14002,0.17839),(2986,0.28682),(4006,0.24005)]:
    M,ts,alpha,beta=build_T(N,0.1,10.0); nt=len(ts)
    ev=np.linalg.eigvalsh(M); normT=float(np.abs(ev).max())
    delta=math.sqrt(LC.S_ser(N)/N)*math.log(N)**1.5
    print("=== N=%d ||T||=%.6f delta=%.6f  ||T||/delta=%.4f  h3 Q=%.5f ==="%(N,normT,delta,normT/delta,refQ))
    for c in (0.02,0.05,0.1,0.2,0.3,0.5):
        r=family_norm(M,nt,alpha,beta,c,N)
        print("   c=%.2f tau_c=%+.2f G=[%+.2f,%+.2f]  supQ=%.6f  Q/||T||=%.3f  Q/delta=%.3f  (h3/this=%.3f) sv=%s"%(
            c,r["tau_c"],r["Gband"][0],r["Gband"][1],r["sv"],r["sv"]/normT,r["sv"]/delta,refQ/r["sv"],
            ",".join("%.3f"%x for x in r["svs"])))
