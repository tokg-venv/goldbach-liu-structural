
import numpy as np, mpmath as mp
import hurwitz as H
mp.mp.dps = 30
s = 0.6+3.1j
av = np.array([0.0103, 0.7])
md = np.array([complex(mp.zeta(mp.mpc(s), mp.mpf(a), 1)) for a in av])
for N,K in [(48,15),(64,20),(80,20),(80,25),(120,25),(120,30)]:
    d = H.hurwitz_d(s, av, N=N, K=K)
    z = H.hurwitz(s, av, N=N, K=K)
    print(N,K,"zerr", "%.1e"%np.max(np.abs(z-[complex(mp.zeta(mp.mpc(s),mp.mpf(a))) for a in av])), "derr", "%.1e"%np.max(np.abs(d-md)))
