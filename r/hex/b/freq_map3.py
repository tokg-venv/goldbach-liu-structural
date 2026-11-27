
import sys, os, json, math
import numpy as np
ROOT = os.getcwd()
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT, MP, MD, MK = Z['MT'], Z['MP'], Z['MD'], Z['MK']
ts = Z['ts']; dt=float(Z['dt']); T=float(Z['T'])
n = MT.shape[0]; M = len(ts)
win = np.cos(np.pi*ts/(2*T))**2

def build(taus):
    U = np.zeros((n,len(taus)),complex)
    for k,tau in enumerate(taus):
        g = win*np.exp(1j*tau*ts); U[:,k]=np.concatenate([g,g])
    G = U.conj().T@U
    ev,V = np.linalg.eigh(G); keep = ev>1e-9*ev.max()
    W = V[:,keep]@np.diag(ev[keep]**-0.5)@V[:,keep].conj().T
    return U@W, keep.sum()

# ---------- 1. full-band dictionary: T max partners + decomposition
taus = np.arange(-6.5,6.5001,0.1)
Phi,rk = build(taus); print('full-band rank',rk,'of',len(taus))
mats={nm: Phi.conj().T@Mx@Phi for nm,Mx in (('T',MT),('P',MP),('D',MD),('K',MK))}
print()
print('=== for each tau1: best partner tau2 maximizing |T^|, with signed decomposition ===')
print('tau1    tau2*   |T^|     Re(P^)   Re(D^)   Re(K^)   Re(T^)   |K^|')
for tau1 in (-6.4,-6.0,-5.6,-5.3,-5.0,-4.7,-4.4,-4.1,-3.5,-3.0,-2.5,-2.0,-1.0,0.0,1.0,2.0):
    i = int(np.argmin(abs(taus-tau1)))
    row=np.abs(mats['T'][i,:]); j=int(np.argmax(row))
    print(f'{taus[i]:+.2f}  {taus[j]:+.2f}  {row[j]:.3e}  {mats["P"][i,j].real:+.3e}  {mats["D"][i,j].real:+.3e}  '
          f'{mats["K"][i,j].real:+.3e}  {mats["T"][i,j].real:+.3e}  {abs(mats["K"][i,j]):.3e}')
print()
# ---------- 2. band-limited subspace (|tau|<=4.4) : compression of K and of T
tb = np.arange(-4.4,4.4001,0.1)
Pb,rkb = build(tb); print('band-limited rank',rkb,'of',len(tb))
Kb = Pb.conj().T@MK@Pb; Tb = Pb.conj().T@MT@Pb; Pb_ = Pb.conj().T@MP@Pb; Db = Pb.conj().T@MD@Pb
evk = np.linalg.eigvalsh(Kb); evt = np.linalg.eigvalsh(Tb)
print('band-limited compression of K: eig range [%.3e, %.3e]  max|eig| = %.3e' % (evk.min(),evk.max(),np.abs(evk).max()))
print('band-limited compression of T: eig range [%.3e, %.3e]  || || = %.3e' % (evt.min(),evt.max(),np.abs(evt).max()))
print('  P comp max eig %.3e   D comp max eig %.3e' % (np.linalg.eigvalsh(Pb_).max(), np.linalg.eigvalsh(Db).max()))
# check collapse P=D on band-limited subspace
print('  ||P_b - D_b|| / ||D_b|| = %.3e' % (np.linalg.norm(Pb_-Db)/np.linalg.norm(Db)))
# ---------- 3. overlap of top T eigenvectors with frequency-window span
ev2, V2 = np.linalg.eigh(MT)
vt = V2[:,-1]
Q,_ = np.linalg.qr(Phi)
ov = np.linalg.norm(Q.conj().T@vt)
print('top T eigenvector overlap with full-band window span: %.3f  (lambda=%.3f)'%(ov, ev2[-1]))
# ---------- 4. exact diagonal check: P^ - D^ on same frequency (tau,tau)
print()
print('=== diagonal: |P^-D^| and its ratio to |K^| at several tau ===')
for tau1 in (-6.4,-5.6,-5.0,-4.4,-4.0,-3.0,-2.0,-1.0,0.0,1.0,2.0,3.0,4.0):
    i=int(np.argmin(abs(taus-tau1)))
    pd = abs(mats['P'][i,i]-mats['D'][i,i]); kk=abs(mats['K'][i,i])
    print(f'{taus[i]:+.2f}  |P-D|={pd:.3e}  |K|={kk:.3e}  ratio={pd/max(kk,1e-30):.3e}  |T|={abs(mats["T"][i,i]):.3e}')
