import numpy as np, math
d=np.load("h2/a/parts_2986v1.npz"); N=int(d["N"]); dt=float(d["dt"]); ts=d["ts"]; nt=len(ts); den=d["den"]
tau=2*np.pi*np.fft.fftfreq(nt,d=dt)
ia=np.arange(nt); ib=np.arange(nt,2*nt)
K=d["E"]/den
print("herm K:", np.abs(K-K.conj().T).max()/np.abs(K).max())
blocks={}
for sn,rr in (("a",ia),("b",ib)):
    for sm,cc in (("a",ia),("b",ib)):
        blocks[sn+sm]=K[np.ix_(rr,cc)]
print("cross rel:", np.abs(blocks["ab"]-blocks["ba"].conj().T).max()/np.abs(blocks["ab"]).max())
print("aa rel:", np.abs(blocks["aa"]-blocks["aa"].conj().T).max()/np.abs(blocks["aa"]).max())
H={k:np.fft.fft2(v) for k,v in blocks.items()}
def mirror(A,axis):
    n=A.shape[axis]; idx=np.array([0]+list(range(n-1,0,-1)))
    return np.take(A,idx,axis=axis)
S=sum(np.abs(M)**2 for M in H.values())*dt*dt/(nt*nt); I=S.sum()
print("I",I,"asym:", np.abs(S-mirror(mirror(S,0),1)).max()/S.max())
Hab=H["ab"]; Hba=mirror(mirror(H["ba"],0),1)
print("cross hat rel:", np.abs(np.abs(Hab)-np.abs(Hba)).max()/np.abs(Hab).max())
Haa=H["aa"]; Haam=mirror(mirror(Haa,0),1)
print("aa hat rel:", np.abs(np.abs(Haa)-np.abs(Haam)).max()/np.abs(Haa).max())
M=S.sum(axis=1); Mm=mirror(M.reshape(-1,1),0).ravel()
print("marg asym:", np.abs(M-Mm).max()/M.max(), "pos",M[tau>0].sum()/I,"neg",M[tau<0].sum()/I)
