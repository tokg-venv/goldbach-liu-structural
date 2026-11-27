import sys, os, numpy as np, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'routea'))
import ll_core as L, fastzeta as F
import mpmath as mp; mp.mp.dps = 25
ws = np.array([2.0, -1.5+3j, 0.5+0j, 1.1+0.3j, 0.08+2j, 0.25-7j, 1.08+0j])
z = F.zeta_arr(ws)
print('zeta err :', [float(abs(z[i]-complex(mp.zeta(mp.mpc(ws[i]))))) for i in range(len(ws))])
z1, z2 = F.zeta_derivs(ws)[1], F.zeta_derivs(ws)[2]
print('zeta1 err:', [float(abs(z1[i]-complex(mp.zeta(mp.mpc(ws[i]), derivative=1)))) for i in range(len(ws))])
print('zeta2 err:', [float(abs(z2[i]-complex(mp.zeta(mp.mpc(ws[i]), derivative=2)))) for i in range(len(ws))])
ps = F.Psi_arr(ws)
pe = [abs(ps[i] - (complex(mp.zeta(mp.mpc(ws[i]), derivative=2))/complex(mp.zeta(mp.mpc(ws[i])))
      - (complex(mp.zeta(mp.mpc(ws[i]), derivative=1))/complex(mp.zeta(mp.mpc(ws[i]))))**2)) for i in range(len(ws))]
print('Psi err  :', [float(x) for x in pe])
w = np.array([0.16+0.5j, 0.08+3j, 0.25-1j, 0.12+0j])
print('D vs ll_core:', np.abs(F.D_arr(w,194)-L.D_N_grid(w,194)))
t = time.time(); _ = F.D_arr(0.16+1j*np.linspace(-24,24,3001),194); print('D_arr 3001 pts: %.2fs' % (time.time()-t))
