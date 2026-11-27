import numpy as np, math
d=np.load("h2/a/parts_2986v1.npz"); N=int(d["N"]); dt=float(d["dt"]); ts=d["ts"]; nt=len(ts); den=d["den"]
tau=2*np.pi*np.fft.fftfreq(nt,d=dt)
ia=np.arange(nt); ib=np.arange(nt,2*nt)
A=d["E"]/den; S=0.0
for rr in (ia,ib):
    for cc in (ia,ib):
        H=np.fft.fft2(A[np.ix_(rr,cc)]); S=S+dt*dt/(nt*nt)*np.abs(H)**2
I=S.sum()
# test S(tau,taup) vs S(-tau,-taup) and vs S(taup,tau)
rev=slice(None,None,-1)  # fftfreq ordering: index neg reversal? use roll
S1=np.roll(np.roll(S,1,axis=0),1,axis=1)   # mirrors because fftfreq = [0,+,...,+,-,...,-]
print("total",I)
print("asym S(t,tp)-S(-t,-tp):", np.abs(S-S1).max()/S.max())
print("asym S(t,tp)-S(tp,t):", np.abs(S-S.T).max()/S.max())
M=S.sum(axis=1); Mneg=np.roll(M,1)
print("marg max",M.max(),"marg(0)",M[0])
print("pos sum",M[tau>0].sum()/I,"neg sum",M[tau<0].sum()/I)
print("first few tau",tau[:5], "marg", M[:5])
print("last few tau",tau[-5:], "marg", M[-5:])
