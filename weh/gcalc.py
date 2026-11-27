# -*- coding: utf-8 -*-
"""weh/gcalc.py — theta -> a marginal-value curve for Li & Liu (1+1.9), 12-term structure.

All g_i formulas are reconstructed from the paper's displayed equations:
  g1: (5.11)-(5.12)  g2: (5.15)-(5.16)  g3: (5.42)-(5.43) + (8.16)
  g4: (5.24)-(5.25)  g5: (5.26)-(5.27)  g6: (5.29)-(5.30)  g7: (5.31)-(5.32)
  g8: (5.40)-(5.41)  g9: (5.44)-(5.45)  g10: (5.44)-(5.46) g11,g12: (5.47)-(5.50) values
theta-dependence:
  g_i(theta) obtained by replacing the BV level 1/2 with theta in the sieve parameter
  s = log Q/log z.  For the "switching" terms g3,g8 (and, by structural hypothesis,
  g9,g10) the sieve limit is fixed at a power of N independent of theta, so the
  factor F(2*theta)/F(1) replaces F(1); at theta=1 this reproduces (8.16) exactly
  (g3' = 4 log(10/9) = half of g3).
"""
import json, math
import numpy as np
from scipy.integrate import quad
from scipy.interpolate import PchipInterpolator

GAMMA = 0.5772156649015329
EG = math.exp(GAMMA)          # e^gamma
EMG = math.exp(-GAMMA)        # e^{-gamma}
TWOEG = 2.0 * EG

# ---------------- linear sieve functions F(s), f(s) (Lemma 2.2) ----------------
def _I1(s):
    """int_2^{s-1} log(t-1)/t dt"""
    if s <= 3: return 0.0
    return quad(lambda t: math.log(t-1.0)/t, 2.0, s-1.0, epsabs=1e-13, epsrel=1e-13)[0]

def _F3_corr(s):
    """extra double integral in F3(s), s in [5,7]"""
    def inner(t):
        # int_{t+2}^{s-1} (1/u) log((u-1)/(t+1)) du
        return quad(lambda u: math.log((u-1.0)/(t+1.0))/u, t+2.0, s-1.0, epsabs=1e-13, epsrel=1e-12)[0]
    return quad(lambda t: math.log(t-1.0)/t * inner(t), 2.0, s-3.0, epsabs=1e-12, epsrel=1e-11)[0]

def F_direct(s):
    if s <= 1.0: raise ValueError("F only used for s>=1")
    if s <= 3.0:
        return TWOEG/s
    if s <= 5.0:
        return (TWOEG/s)*(1.0 + _I1(s))
    if s <= 7.0:
        return (TWOEG/s)*(1.0 + _I1(s) + _F3_corr(s))
    return 1.0   # paper: F(7) <= 1.000005, F decreasing -> 1 <= F(s) <= 1.000005

def f_direct(s):
    if s <= 2.0: return 0.0
    if s <= 4.0:
        return (TWOEG/s)*math.log(s-1.0)
    if s <= 6.0:
        def G(t):
            return quad(lambda u: math.log(u-1.0)/u, 2.0, t-1.0, epsabs=1e-13, epsrel=1e-12)[0]
        I = quad(lambda t: G(t)/t, 3.0, s-1.0, epsabs=1e-12, epsrel=1e-11)[0]
        return (TWOEG/s)*(math.log(s-1.0) + I)
    return 1.0   # paper: f(6) >= 0.999895, f increasing -> 0.999895 <= f(s) <= 1

# ---------------- tabulate & interpolate (fast, monotone) ----------------
_SGRID = np.concatenate([np.linspace(1.0, 2.0, 201)[1:], np.linspace(2.0, 8.0, 1201)[1:]])
_FVALS = np.array([F_direct(float(x)) for x in _SGRID])
_fvals = np.array([f_direct(float(x)) for x in _SGRID])
F = PchipInterpolator(_SGRID, _FVALS, extrapolate=True)
f = PchipInterpolator(_SGRID, _fvals, extrapolate=True)

def Fs(s):
    s = float(s)
    if s <= 1.0: return float(F(1.0))
    if s >= 7.0: return 1.0
    return float(F(s))

def fs(s):
    s = float(s)
    if s <= 2.0: return 0.0
    if s >= 6.0: return 1.0
    return float(np.clip(f(s), 0.0, 1.0))

def check_calibration():
    print("== calibration of F,f (paper: F(7)<=1.000005, f(6)>=0.999895) ==")
    print("  F(1)=%.6f  F(2)=%.6f  F(3)=%.6f  F(5)=%.6f  F(7)=%.8f" %
          (Fs(1), Fs(2), Fs(3), Fs(5), Fs(7)))
    print("  f(2)=%.6f  f(3)=%.6f  f(4)=%.6f  f(6)=%.8f  f(8)=%.8f" %
          (fs(2), fs(3), fs(4), fs(6), fs(8)))
    print("  2e^gamma=%.6f  e^gamma=%.6f" % (TWOEG, EG))

# ---------------- the 12 constants ----------------
def g1(al, th):  return (2.0/al)*EMG*fs(th/al)
def g2(be, th):  return (2.0/be)*EMG*fs(th/be)

def _switch_factor(th):
    """F(2 theta)/F(1) for the switching terms; =1/2 at theta=1, =1 at theta=1/2"""
    return Fs(2.0*th)/Fs(1.0)

def g3(tau, th):
    return 8.0*_switch_factor(th)*math.log((1.0-tau)/tau)

def g4(al, th):
    return (2.0*EMG/al)*quad(lambda u: Fs((th-u)/al)/u, al, 1.0/3.0, epsabs=1e-12, epsrel=1e-10, limit=200)[0]
def g5(al, ga, th):
    return (2.0*EMG/al)*quad(lambda u: Fs((th-u)/al)/u, al, ga, epsabs=1e-12, epsrel=1e-10, limit=200)[0]

def g6(al, be, th):
    def inner(u):
        return quad(lambda v: fs((th-u-v)/al)/v, u, be, epsabs=1e-12, epsrel=1e-10, limit=200)[0]
    return (2.0*EMG/al)*quad(lambda u: inner(u)/u, al, be, epsabs=1e-12, epsrel=1e-10, limit=200)[0]
def g7(al, be, ga, th):
    def inner(u):
        return quad(lambda v: fs((th-u-v)/al)/v, be, ga, epsabs=1e-12, epsrel=1e-10, limit=200)[0]
    return (2.0*EMG/al)*quad(lambda u: inner(u)/u, al, be, epsabs=1e-12, epsrel=1e-10, limit=200)[0]

def g8(th):
    return 8.0*_switch_factor(th)*quad(lambda t: math.log(t-1.0)/t, 2.0, 8.0/3.0, epsabs=1e-13, epsrel=1e-13)[0]

# g9,g10 at theta=1/2 (paper's displayed formulas); theta-dependence handled as scenarios
def g9_paper():
    I1 = quad(lambda u: (1.0/u/(1.0-u))*quad(lambda v: 1.0/(v*(1.0-u-v)), 1.0/3.0, (1.0-u)/2.0,
              epsabs=1e-13, epsrel=1e-12, limit=200)[0], 4.0/53.0, 0.1, epsabs=1e-12, epsrel=1e-11, limit=200)[0]
    I2 = quad(lambda u: (1.0/u)*quad(lambda v: 1.0/(v*(1.0-u-v)), 1.0/3.0, (1.0-u)/2.0,
              epsabs=1e-13, epsrel=1e-12, limit=200)[0], 0.1, 1.0/3.0, epsabs=1e-12, epsrel=1e-11, limit=200)[0]
    return (36.0/5.0)*I1 + 8.0*I2

def g10_paper():
    return 8.0*quad(lambda u: (1.0/u)*quad(lambda v: 1.0/(v*(1.0-u-v)), 3.0/11.0, (1.0-u)/2.0,
             epsabs=1e-13, epsrel=1e-12, limit=200)[0], 4.0/33.0, 3.0/11.0, epsabs=1e-12, epsrel=1e-11, limit=200)[0]

G11 = 0.10191
G12 = 0.66821

def constants(al, be, ga, tau, th, scen='H2', g9_0=None, g10_0=None):
    """return dict of the 12 constants and the budget"""
    d = {}
    d['g1'] = g1(al, th); d['g2'] = g2(be, th)
    d['g3'] = g3(tau, th)
    d['g4'] = g4(al, th); d['g5'] = g5(al, ga, th)
    d['g6'] = g6(al, be, th); d['g7'] = g7(al, be, ga, th)
    d['g8'] = g8(th)
    if g9_0 is None: g9_0 = g9_paper(); g10_0 = g10_paper()
    kap = 1.0 if scen == 'H1' else _switch_factor(th)
    d['g9'] = kap*g9_0; d['g10'] = kap*g10_0
    d['g11'] = G11; d['g12'] = G12
    C = (3*d['g1'] + d['g2'] - d['g4'] - d['g5'] + d['g6'] + d['g7']
         - 2*d['g8'] - d['g9'] - d['g10'] - d['g11'] - d['g12'])
    d['C_struct'] = C
    d['budget'] = C - 4.0*d['g3']
    return d

if __name__ == "__main__":
    check_calibration()
    print("\n== verification with paper parameters (theta=1/2, alpha=4/53, beta=4/33, gamma=3/11, tau=9/19) ==")
    al, be, ga, tau, th = 4.0/53.0, 4.0/33.0, 3.0/11.0, 9.0/19.0, 0.5
    t0 = __import__('time').time()
    d = constants(al, be, ga, tau, th)
    print("  time %.2fs" % (__import__('time').time()-t0))
    paper = dict(g1=14.87710, g2=9.11587, g3=0.84289, g4=23.60636, g5=19.51976, g6=1.63357,
                 g7=3.79029, g8=0.60962, g9=5.27231, g10=5.40996, g11=0.10191, g12=0.66821)
    for k in ['g1','g2','g3','g4','g5','g6','g7','g8','g9','g10','g11','g12']:
        print("  %-4s computed %12.6f   paper %12.6f   diff %+9.2e" % (k, d[k], paper[k], d[k]-paper[k]))
    print("  C_struct computed %.6f (paper 3.37328) ; budget %.6f (paper 0.00172)" % (d['C_struct'], d['budget']))
