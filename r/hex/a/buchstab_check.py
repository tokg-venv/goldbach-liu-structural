# r/hex/a/buchstab_check.py — 粗略核验 Buchstab 函数 omega 的振荡（供 report.md §8 P3 引用）
# 用法: ./.venv/bin/python r/hex/a/buchstab_check.py
# 说明: 用 mpmath 的 RK4 求解时滞方程 (u*omega)' = omega(u-1), omega(u)=1/u on (1,2].
#       delayed 值用线性插值 -> 差分量级 ~1e-6 可信, 绝对值有 ~1e-4 系统误差。
from mpmath import mp, mpf
mp.dps = 30
h = mpf('0.002'); N = int(mpf(42)/h)
us = [mpf(1)+i*h for i in range(N+1)]
w = [mpf(0)]*len(us)
i2 = 0
for i,u in enumerate(us):
    if u <= 2: w[i] = 1/u; i2 = i
    else: break
def get(x):
    j = int((x-1)/h)
    if j < 0: return mpf(0)
    if j >= len(us)-1: return w[-1]
    t = (x-us[j])/h
    return (1-t)*w[j] + t*w[j+1]
for i in range(i2+1, len(us)):
    u = us[i]; w0 = w[i-1]
    k1 = (get(u) - w0)/u
    u2 = u + h/2
    k2 = (get(u2) - (w0+h/2*k1))/u2
    k3 = (get(u2) - (w0+h/2*k2))/u2
    u4 = u + h
    k4 = (get(u4) - (w0+h*k3))/u4
    w[i] = w0 + h/6*(k1+2*k2+2*k3+k4)
def W(u):
    x = mpf(u); j = int((x-1)/h); t = (x-us[j])/h
    return (1-t)*w[j]+t*w[j+1]
print("e^-gamma =", mp.nstr(mp.e**-mp.euler, 12))
for u in ['4.1','4.5','5.0','6.0','7.0','8.0','10.0']:
    print("u=", u, " omega(u)=", mp.nstr(W(u), 12), " omega(u)-omega(u+1)=", mp.nstr(W(mpf(u))-W(mpf(u)+1), 6))
# 数值上 [4,12] 内找正差分点
pos = 0; best = mpf(0); bestu = None
v = mpf('4.0')
while v < mpf('12.0'):
    d = W(v)-W(v+1)
    if d > 0:
        pos += 1
        if d > best: best, bestu = d, v
    v += mpf('0.01')
print("positive-diff grid points in [4,12]:", pos, "; max c(u) =", mp.nstr(best,6), "at u =", mp.nstr(bestu,5))
