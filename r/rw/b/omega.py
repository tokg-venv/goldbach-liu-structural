#!/usr/bin/env python
"""Compute Buchstab's function omega(u) to high precision via the integral identity
   u*omega(u) = 1 + int_1^{u-1} omega(s) ds      (u>=2),   omega(u)=1/u on [1,2],
and tabulate the oscillation data relevant to Hexagon (6): c(u)=omega(u)-omega(u+1).

Method: piecewise Chebyshev interpolation of degree N on each unit interval [n,n+1];
the delay structure lets us compute the next interval in closed form from the previous ones.
No ODE solver, no quadrature error beyond Chebyshev truncation (spectrally small).
"""
from mpmath import mp

mp.dps = 140
N = 60                                  # Chebyshev degree per unit interval
M = N + 1
# Gauss-Chebyshev nodes on [-1,1]
XI = [mp.cos((2*k+1)*mp.pi/(2*M)) for k in range(M)]
COS = [[mp.cos(n*(2*k+1)*mp.pi/(2*M)) for k in range(M)] for n in range(M)]
EULER_GAMMA = mp.euler
OMEGA_INF = mp.e**(-EULER_GAMMA)

def chebcoef(vals):
    a = [2*mp.fsum(vals[k]*COS[n][k] for k in range(M))/M for n in range(M)]
    a[0] /= 2
    return a

def chebval(a, x):
    b1 = mp.mpf(0); b2 = mp.mpf(0)
    for n in range(len(a)-1, 0, -1):
        b0 = 2*x*b1 - b2 + a[n]
        b2 = b1; b1 = b0
    return x*b1 - b2 + a[0]

def chebT(n, x):
    if n == 0: return mp.mpf(1)
    if n == 1: return x
    t0, t1 = mp.mpf(1), x
    for _ in range(2, n+1):
        t0, t1 = t1, 2*x*t1 - t0
    return t1

def G(n, x):
    """int_{-1}^x T_n(t) dt"""
    if n == 0: return x + 1
    if n == 1: return (x*x - 1)/2
    return (chebT(n+1, x)/(2*(n+1)) - chebT(n-1, x)/(2*(n-1)))

def Gmin1(n):
    if n == 0: return mp.mpf(0)
    if n == 1: return mp.mpf(0)
    return (mp.mpf((-1)**(n+1))/(2*(n+1)) - mp.mpf((-1)**(n-1))/(2*(n-1)))

def chebantideriv(a, x):
    """int_{-1}^x sum_n a_n T_n(t) dt"""
    tot = a[0]*(x+1)
    if len(a) > 1:
        tot += a[1]*(x*x - 1)/2
    for n in range(2, len(a)):
        tot += a[n]*(G(n, x) - Gmin1(n))
    return tot

def chebfull(a):
    return chebantideriv(a, mp.mpf(1))

# interval 1: [1,2], omega(u)=1/u.  variable x in [-1,1] maps to u=1.5+0.5x
INTERVALS = {}
INTERVALS[1] = chebcoef([1/(mp.mpf('1.5') + mp.mpf('0.5')*x) for x in XI])
S = {1: mp.mpf(0)}          # S[n] = int_1^n omega
S[2] = mp.log(2)

def build_upto(nmax):
    for n in range(2, nmax):     # build interval [n, n+1]
        prev = INTERVALS[n-1]
        vals = []
        for x in XI:
            u = n + (1+x)/2
            Iprev = S[n-1] + mp.mpf('0.5')*chebantideriv(prev, x)   # int_1^{u-1}
            vals.append((1 + Iprev)/u)
        INTERVALS[n] = chebcoef(vals)
        S[n+1] = S[n] + mp.mpf('0.5')*chebfull(INTERVALS[n])

def omega(u):
    u = mp.mpf(u)
    if u <= 1: raise ValueError
    if u <= 2: return 1/u
    n = int(mp.floor(u))
    if n > max(INTERVALS): raise ValueError('raise nmax')
    return chebval(INTERVALS[n], 2*(u-n)-1)

build_upto(41)

# ---- internal checks -------------------------------------------------------
import sys
ok = True
# 1) omega(2) and omega(3) against closed forms
ref3 = (1 + mp.log(2))/3
print("omega(2)-1/2      :", mp.nstr(omega(2) - mp.mpf('0.5'), 8))
print("omega(3)-(1+ln2)/3:", mp.nstr(omega(3) - ref3, 8))
# 2) delay equation residual at random interior points
maxres = mp.mpf(0)
for uu in [mp.mpf('2.37'), mp.mpf('3.61'), mp.mpf('5.2'), mp.mpf('7.77'), mp.mpf('9.13'), mp.mpf('12.44'), mp.mpf('20.5')]:
    h = mp.mpf('1e-25')
    der = (omega(uu+h) - omega(uu-h))/(2*h)
    res = abs(uu*der + omega(uu) - omega(uu-1))
    maxres = max(maxres, res)
print("max |u*omega' + omega - omega(u-1)| :", mp.nstr(maxres, 5))
# 3) continuity check at unit endpoints from both sides
maxjump = mp.mpf(0)
for n in range(2, 30):
    jump = abs(omega(mp.mpf(n)+mp.mpf('1e-30')) - omega(mp.mpf(n)-mp.mpf('1e-30')))
    maxjump = max(maxjump, jump)
print("max endpoint jump of omega      :", mp.nstr(maxjump, 5))

print()
print(" u        omega(u)-e^-gamma          omega(u)-omega(u+1)      |dev| / u^(-u/2)")
u = mp.mpf('2')
vals = []
while u <= 39:
    w = omega(u)
    dev = w - OMEGA_INF
    c = w - omega(u+1)
    ratio = abs(dev)/mp.power(u, -u/2) if dev != 0 else mp.mpf('inf')
    print(f"{mp.nstr(u,5):>7}  {mp.nstr(dev,12):>24}  {mp.nstr(c,12):>24}  {mp.nstr(ratio,8):>12}")
    u += 1
