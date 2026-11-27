
import sys, time, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
t0=time.time()
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); bg=float(z['bg']); nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
Rmax = float(nodes[-1])
C2 = c2_interval(1000000)
d14,S14 = delta_N_interval(N, C2)
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
Lam = sieve_spf(int(bg*N)+10)
print('delta_N', d14); print('sieve %.1fs'%(time.time()-t0))
ar, ntr, mcount = arith_interval(nodes, c, un, d, N, int(math.floor(Rmax)), bg, Lam)
print('arith =', ar, 'width', float(ar.b-ar.a), 'nterms', ntr, 'mcount', mcount, '%.1fs'%(time.time()-t0))
print('h7 arith = 0.2954346360  diff_lo', float(ar.a)-0.2954346360, 'diff_hi', float(ar.b)-0.2954346360)
Kmax=int(z['Kmax'])
tm, tmerr = model_term_float(nodes, c, un, d, Kmax, N)
print('Tmodel =', tm, '+/-', tmerr, '%.1fs'%(time.time()-t0))
print('Theta_K(lo) =', float((S14*IV.mpf([tm-tmerr,tm+tmerr])).a), ' h7 model=-0.0034720535')
np.savez('rig2/data/part1.npz', ar_a=float(ar.a), ar_b=float(ar.b), Tmodel=tm, Tmodel_err=tmerr)
