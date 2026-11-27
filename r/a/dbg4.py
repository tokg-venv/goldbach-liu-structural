import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
N=194
for rho in (0.12, 0.185, 0.25):
    lags = np.array([0.,1.,2.,4.,6.,8.,10.,12.,16.,20.])
    s = K.ksymbol(rho, lags, N)
    print("rho", rho)
    for lag, v in zip(lags, s):
        print(f"   lag={lag:5.1f}  sym={v:+.4e}")
# check P_N at large Im
for w in [0.12+0j, 0.12+2j, 0.12+8j, 0.12+16j]:
    print("P_N", w, K.P_N(np.array([w]), N)[0])
# X1 decay check
for t in (0., 1., 2., 4., 8.):
    print("X1(0.06+%gi)="%t, K.X1(0.06+1j*t))
