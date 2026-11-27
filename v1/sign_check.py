import numpy as np, math
d=np.load("h2/a/parts_2986v1.npz"); N=int(d["N"]); dt=float(d["dt"]); ts=d["ts"]; nt=len(ts); den=d["den"]
tau=2*np.pi*np.fft.fftfreq(nt,d=dt); TA1,TA2=np.meshgrid(tau,tau,indexing="ij")
ia=np.arange(nt); ib=np.arange(nt,2*nt)
for name in ("E","P","D","K"):
    A=d[name]/den; S=0.0
    for rr in (ia,ib):
        for cc in (ia,ib):
            H=np.fft.fft2(A[np.ix_(rr,cc)]); S=S+dt*dt/(nt*nt)*np.abs(H)**2
    I=S.sum()
    m_diag=(np.abs(TA1-TA2)<0.7); m_anti=(np.abs(TA1+TA2)<0.7)
    print(name, "I=%.4f"%I, "diag(+-0.7)=%.3f%%"%(100*S[m_diag].sum()/I), "antidiag(+-0.7)=%.3f%%"%(100*S[m_anti].sum()/I),
          "|tau|~|taup|(within 0.5)=%.1f%%"%(100*S[np.abs(np.abs(TA1)-np.abs(TA2))<0.5].sum()/I))
# E marginal in tau and in taup (signed)
for name in ("E",):
    A=d[name]/den; S=0.0
    for rr in (ia,ib):
        for cc in (ia,ib):
            H=np.fft.fft2(A[np.ix_(rr,cc)]); S=S+dt*dt/(nt*nt)*np.abs(H)**2
    I=S.sum(); print(name,"tau marginal (positive tau bins):")
    for lo,hi in [(0,2),(2,4),(4,6),(6,7.31),(7.31,8.5),(8.5,10),(10,12),(12,16)]:
        mp=(tau>=lo)&(tau<hi); mm=(tau<=-lo)&(tau>-hi)
        print(f"  [{lo},{hi}) pos={100*S[mp,:].sum()/I:.2f}%  neg={100*S[mm,:].sum()/I:.2f}%")
