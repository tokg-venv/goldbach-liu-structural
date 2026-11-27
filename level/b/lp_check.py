#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
level/b/lp_check.py
Verification of the reconstruction of Fouvry (1987) Cor. 2 (i) = Wu (2004) Lemma 2.6 = Li-Liu Lemma 3.5:
  theta(nu) = 5(1-nu)/9.
Checks (exact rational arithmetic, sympy not required):
  (1) the two rows of Fouvry's condition (C.2) are BOTH exactly tight at
      R = x^{(4+5nu)/9}, S = x^{(1-10nu)/9};
  (2) solving the 2x2 linear system gives r,s and theta = r+s;
  (3) sensitivity: if the off-diagonal (Weil) exponent 1/2 is improved to 1/2-eta
      (same shape, factor (N R S^2)^{-eta}), then
      theta_eta(nu) = ((5/4-eta)/(9/4-3*eta)) * (1-nu);
  (4) sensitivity: if the diagonal row is relaxed to (2-eta1) r + s <= 1 then
      theta(nu; eta1) = ((5/4-eta1)/(9/4-2*eta1)) * (1-nu)
      (check numerically).
"""
from fractions import Fraction as F

def theta_from_rows(row1, row2, nu):
    """row1 = (a1,b1) for a1*r+b1*s<=1 ; row2 = (alpha,beta,gamma) for alpha*nu+beta*r+gamma*s<=1.
       Returns (r,s,theta=r+s) with both rows tight."""
    a1, b1 = row1
    al, be, ga = row2
    # s = (1 - a1 r)/b1
    # al*nu + be*r + ga*(1-a1 r)/b1 = 1
    # r*(be - ga*a1/b1) = 1 - ga/b1 - al*nu
    r = (F(1) - F(ga, 1)/b1 - al*nu) / (be - F(ga*a1, b1))
    s = (F(1) - a1*r)/b1
    return r, s, r+s

print("=== (1) Fouvry Cor.2(i): both rows of (C.2) tight ? ===")
print("(C.2):  max( R^2 S , N^{5/4} R^{7/4} S^2 ) <= x^{1-eps}")
print("rows:   (r,s) -> (2r+s, (5/4)nu + (7/4)r + 2s) must be (=1, =1)")
ok = True
for nu in [F(0), F(1,100), F(1,20), F(1,10)]:
    r = F(4+5*nu, 9); s = F(1-10*nu, 9)
    row1 = 2*r + s
    row2 = F(5,4)*nu + F(7,4)*r + 2*s
    print(f"  nu={str(nu):>5}: r=(4+5nu)/9={str(r):>10}  s=(1-10nu)/9={str(s):>10}  "
          f"row1={row1}  row2={row2}  theta=r+s={r+s} = 5(1-nu)/9 ? {r+s == F(5,9)*(1-nu)}")
    ok &= (row1 == 1 and row2 == 1)
print("  all rows exactly tight:", ok)

print()
print("=== (2) solving the 2x2 system directly ===")
for nu in [F(0), F(1,10)]:
    r, s, th = theta_from_rows((2,1), (F(5,4), F(7,4), F(2)), nu)
    print(f"  nu={nu}: r={r} s={s} theta={th}  (= (5-5nu)/9 ? {th == F(5-5*nu,9)})")

print()
print("=== (3) sensitivity in the off-diagonal (Weil) exponent: 1/2 -> 1/2 - eta ===")
print("row2 becomes: (5/4-eta)nu + (7/4-eta)r + (2-2eta)s <= 1")
print("predicted: theta_eta(nu) = ((5/4-eta)/(9/4-3eta))*(1-nu)")
for eta in [F(0), F(1,24), F(1,12), F(1,8), F(1,6), F(1,4)]:
    nu = F(0)
    r, s, th = theta_from_rows((2,1), (F(5,4)-eta, F(7,4)-eta, F(2)-2*eta), nu)
    pred = (F(5,4)-eta)/(F(9,4)-3*eta)
    print(f"  eta={str(eta):>5}: theta_eta(0)={str(th):>12} = {float(th):.5f}  predicted={pred}  match={th==pred}")

print()
print("=== (4) sensitivity in the diagonal row: 2r+s<=1  ->  (2-eta1)r+s<=1 ===")
print("predicted: theta(nu;eta1) = ((5/4-eta1)/(9/4-2eta1))*(1-nu)")
for eta1 in [F(0), F(1,8), F(1,4), F(1,2)]:
    nu = F(0)
    r, s, th = theta_from_rows((F(2)-eta1, 1), (F(5,4), F(7,4), F(2)), nu)
    pred = (F(5,4)-eta1)/(F(9,4)-2*eta1)
    print(f"  eta1={str(eta1):>5}: theta(0)={str(th):>12} = {float(th):.5f}  predicted={pred}  match={th==pred}")

print()
print("=== (5) what improvement is needed to reach benchmark levels at nu=0 ===")
for target, name in [(F(4,7),"BFI 4/7"), (F(7,12),"Maynard 7/12"), (F(3,5),"3/5 (Maynard triply / Pascadi)"), (F(2,3),"2/3")]:
    # solve (5/4-eta)/(9/4-3eta) = target  =>  5/4-eta = target*(9/4-3eta)
    eta = (F(9,4)*target - F(5,4)) / (3*target - 1)
    print(f"  target {name}: need Weil saving eta = {eta} = {float(eta):.5f} (1/eta = {float(1/eta):.2f})")
