
import sys, os, math, json
import numpy as np
ROOT=os.getcwd()
Z=np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT,MP,MD,MK=Z['MT'],Z['MP'],Z['MD'],Z['MK']
ts=Z['ts']; dt=float(Z['dt']); T=float(Z['T']); n=MT.shape[0]; M=len(ts)
span=M*dt; df=2*math.pi/span
j=np.arange(M)
print('=== exact orthonormal DFT band-limited subspace (independent modes on the two lines) ===')
print('Xi    dim   orthonerr  collapse||P-D||/||D||   K_b eigs               T_b eigs            max|eig T_b|')
rows=[]
for Xi in (2.0,2.5,3.0,3.5,4.0,4.4,4.5):
    mmax=int(math.floor(Xi/df)); ms=list(range(-mmax,mmax+1)); L=len(ms)
    B=np.zeros((M,L),complex)
    for c,m in enumerate(ms): B[:,c]=np.exp(2j*math.pi*m*j/M)/math.sqrt(M)
    V=np.zeros((n,2*L),complex)
    V[:M,:L]=B; V[M:,L:]=B
    Gr=V.conj().T@V; iso=np.linalg.norm(Gr-np.eye(2*L))/(2*L)
    Pc,Dc,Kc,Tc=V.conj().T@MP@V,V.conj().T@MD@V,V.conj().T@MK@V,V.conj().T@MT@V
    col=np.linalg.norm(Pc-Dc)/np.linalg.norm(Dc)
    ek=np.linalg.eigvalsh(Kc); et=np.linalg.eigvalsh(Tc)
    rows.append(dict(Xi=Xi,dim=2*L,iso=float(iso),collapse=float(col),
                     Kmin=float(ek.min()),Kmax=float(ek.max()),Tmin=float(et.min()),Tmax=float(et.max())))
    print('%4.1f  %4d   %.1e   %.2e          [%+.3e,%+.3e]  [%+.3e,%+.3e]  %.3e'%(
        Xi,2*L,iso,col,ek.min(),ek.max(),et.min(),et.max(),np.abs(et).max()))
json.dump(rows,open(os.path.join(ROOT,'r','hex','b','bandlimit_dft.json'),'w'),indent=1)
# Also: e^Xi vs N/2 check
for r in rows: print('  Xi=%.1f: e^Xi=%.1f  N/2=97  ok=%s'%(r['Xi'],math.exp(r['Xi']),math.exp(r['Xi'])<97))
