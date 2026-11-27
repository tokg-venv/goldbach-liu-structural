import sys, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'certify'), os.path.join(ROOT,'rig','r'), os.path.join(ROOT,'rig','r2')]:
    sys.path.insert(0,p)
import ll_core as lc
import mpmath as mp
mp.mp.dps = 30
import run_conv as RC

for t in (0.0, 80.0, 320.0):
    s0 = 0.56 + 1j*t
    av = np.array([1.0/97, 50.0/97])
    Zf, Zdf, Nn = RC.hurwitz_and_deriv(np.array([s0]), av)
    Zm = [mp.zeta(mp.mpc(s0), mp.mpf(a)) for a in av]
    Zdm = [mp.diff(lambda x, a=a: mp.zeta(x, a), mp.mpc(s0)) for a in av]
    Zs = lc.hurwitz(s0, av)
    Zds = lc.hurwitz_d(s0, av, h=1e-6)
    print('t=%g  Nn=%d'%(t,Nn))
    for j in range(2):
        print('  a=%.4f  fast relerr Z=%.2e Zd=%.2e | slow(fd) relerr Z=%.2e Zd=%.2e  | Z=%.4e Zd=%.4e'
              %(av[j], abs(Zf[0,j]-complex(Zm[j]))/abs(complex(Zm[j])),
                abs(Zdf[0,j]-complex(Zdm[j]))/abs(complex(Zdm[j])),
                abs(Zs[j]-complex(Zm[j]))/abs(complex(Zm[j])),
                abs(Zds[j]-complex(Zdm[j]))/abs(complex(Zdm[j])),
                abs(complex(Zm[j])), abs(complex(Zdm[j]))))
