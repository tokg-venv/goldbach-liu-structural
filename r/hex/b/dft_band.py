
import sys, os, math
import numpy as np
ROOT=os.getcwd()
Z=np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT,MP,MD,MK=Z['MT'],Z['MP'],Z['MD'],Z['MK']
ts=Z['ts']; dt=float(Z['dt']); T=float(Z['T']); n=MT.shape[0]; M=len(ts)
print('n=%d M=%d dt=%.3f T=%.1f  df=pi/T=%.4f  N=194 N/2=97 log(N/2)=%.4f'%(n,M,dt,T,math.pi/T,math.log(97)))
print()
print('=== exact DFT band-limited subspace: compressions (discrete operator) ===')
print('Xi    kmax   dim   relerr collapse ||P-D||/||D||    K_b eig[range]        T_b eig[range]')
for Xi in (2.0,2.5,3.0,3.5,4.0,4.4):
    kmax=int(math.floor(Xi/(math.pi/T)))
    ks=np.arange(-kmax,kmax+1)
    # DFT basis vectors on each line: e^{i 2pi k t /(2T)} = e^{i pi k t/T}
    B=np.zeros((M,2*len(ks)),complex)
    for j,k in enumerate(ks):
        B[:,j]=np.exp(1j*np.pi*k*ts/T)/math.sqrt(M)
        B[:,len(ks)+j]=np.exp(1j*np.pi*k*ts/T)/math.sqrt(M)
    V=np.zeros((n,B.shape[1]),complex); V[:M,:]=B; V[M:,:]=B
    # orthonormal? check
    Gr=V.conj().T@V
    iso=np.linalg.norm(Gr-np.eye(len(Gr)))/len(Gr)
    def comp(Mx): return V.conj().T@Mx@V
    Pc,Dc,Kc,Tc=comp(MP),comp(MD),comp(MK),comp(MT)
    col=np.linalg.norm(Pc-Dc)/np.linalg.norm(Dc)
    ek=np.linalg.eigvalsh(Kc); et=np.linalg.eigvalsh(Tc)
    print('%4.1f  %3d  %4d   orthonerr=%.1e  %.2e   [%+.3e,%+.3e]  [%+.3e,%+.3e]'%(
        Xi,kmax,V.shape[1],iso,col,ek.min(),ek.max(),et.min(),et.max()))
print()
print('Note: T_b float: eigenvalues of the compressed T; max|eig| is a RIGOROUS lower bound')
print('      for ||T_disc|| (compression of Hermitian op => norm >= max |eig| of compression).')
