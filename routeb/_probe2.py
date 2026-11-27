
import sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import numpy as np, math
import ll_core as lc
import mpmath as mp
mp.mp.dps = 25

t0=time.time()
for rho in [0.2, 0.225, 0.25, 0.08, 0.16, 0.24]:
    vals=[]
    for y in [0.0,0.2,1.0,3.0,10.0,30.0,100.0,300.0]:
        d = lc.D_N(complex(rho,y), 194)
        vals.append((y, d.real, d.imag))
    print(f"rho={rho}: " + "  ".join(f"y={y}: {re:9.3f}{im:+8.3f}i" for y,re,im in vals))
t1=time.time(); print("D probe secs", t1-t0)

# g_chi cost
p=97; CHI,js = lc.char_table(p); av=np.arange(1,p)/p
t0=time.time()
for k in range(20):
    s = complex(0.1, 0.3*k)
    g = lc.g_chi(s, p, CHI)
t1=time.time(); print(f"g_chi: {(t1-t0)/20*1e3:.2f} ms/call (97 chars)")

# K_N magnitudes at various y separations, on lines alpha=0.1 beta=0.125
N=194; SN=lc.S_ser(N); al=0.1; be=0.125
for (sa,zb) in [(al,al),(al,be),(be,be)]:
    print(f"--- s line {sa}, zbar line {zb} ---")
    for y in [0.0,0.2,1.0,3.0,10.0,30.0,100.0]:
        s = complex(sa, 0.0); z = complex(zb, -y)   # z = zbar with zbar = zb - i y
        k = lc.K_N_beta(s, z, SN, N)
        w = s+z
        print(f"  y={y:6.1f}: K={k.real:12.3f}{k.imag:+10.3f}i |K|={abs(k):10.3f}  (w={w:.4f})")
