
import sys, os, math
import numpy as np
sys.path.insert(0,os.path.join(os.getcwd(),'routeb'))
import num_core as nc
Z=np.load(os.path.join(os.getcwd(),'rig','s3','op.npz'))
MT,MP,MD,MK=Z['MT'],Z['MP'],Z['MD'],Z['MK']
ts=Z['ts']; dt=float(Z['dt']); T=float(Z['T'])
# 1) inspect D_batch symbol as function of y
y=np.arange(-8,8.0001,0.01)
w=0.12+1j*y
D=nc.D_batch(w,194)
print('D_batch(0.12+iy): |D| max',np.abs(D).max(),'mean',np.abs(D).mean())
# Fourier content of Dsym in y (discrete FT)
F=np.fft.fftshift(np.fft.fft(D)); fr=np.fft.fftshift(np.fft.fftfreq(len(y),d=0.01))
p=np.abs(F); idx=np.argsort(-p)[:20]
print('top Fourier frequencies of Dsym(y):')
for i in idx: print('   freq=%+.3f  power=%.3e  (log n for n=1..: %s)'%(fr[i],p[i], ', '.join('%.2f'%math.log(n) for n in range(1,8))))
# 2) direct bilinear <D u,v> for gaussian windows
def vec(tau,ww):
    g=np.exp(-(ts/ww)**2+1j*tau*ts); return np.concatenate([g,g])
u=vec(-2.0,3.0); v=vec(-5.4,3.0)
def bil(u,Mx,v):
    return (u.conj()@(Mx@v))/math.sqrt((u.conj()@u).real*(v.conj()@v).real)
print()
print('bilinear checks:')
for nm,Mx in (('T',MT),('P',MP),('D',MD),('K',MK)):
    print('  <%-s> = %+.6f'%(nm, bil(u,Mx,v).real))
print('  <D> same-frequency pair tau=-2,-2: %+.6f'%bil(vec(-2.,3.),MD,vec(-2.,3.)).real)
print('  <D> tau=-2,-2.5: %+.6f'%bil(vec(-2.,3.),MD,vec(-2.5,3.)).real)
print('  <D> tau=-2,-3: %+.6f'%bil(vec(-2.,3.),MD,vec(-3.,3.)).real)
print('  <D> tau=-2,-4: %+.6f'%bil(vec(-2.,3.),MD,vec(-4.,3.)).real)
print('  <D> tau=-2,-5.4: %+.6f'%bil(vec(-2.,3.),MD,vec(-5.4,3.)).real)
# 3) check Dsym content via dot with single-frequency gaussians: <D u,u'> etc
print()
print('mode decomposition: <D u_tau1, u_tau2> for tau1=-2, scan tau2')
for t2 in (-2.0,-2.5,-3.0,-3.5,-4.0,-4.5,-5.0,-5.4):
    print('   tau2=%+.1f  %+.6f'%(t2,bil(vec(-2.,3.),MD,vec(t2,3.)).real))
