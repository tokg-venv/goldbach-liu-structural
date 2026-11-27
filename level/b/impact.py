import math
def f(u,v): return 1.0/(u*v*(1-u-v)*(1-u))
def g(u,v): return 1.0/(u*v*(1-u-v))
def simpson2(fun, au, bu, avf, bvf, n, m):
    # avf, bvf: functions of u
    hx=(bu-au)/n; tot=0.0
    for i in range(n+1):
        u=au+i*hx; wx = 1 if i in (0,n) else (4 if i%2==1 else 2)
        a=avf(u); b=bvf(u)
        hy=(b-a)/m
        if hy<=0: continue
        inner=0.0
        for j in range(m+1):
            v=a+j*hy; wy = 1 if j in (0,m) else (4 if j%2==1 else 2)
            inner+=wy*fun(u,v)
        tot+=wx*inner*hy/3.0
    return tot*hx/3.0
def rep_region(fun, a,b, n=600, m=600):
    return simpson2(fun,a,b,lambda u:1/3, lambda u:(1-u)/2, n, m)
I1 = rep_region(f, 4/53, 0.1)
I2 = rep_region(f, 0.1, 1/3)
g9 = 7.2*I1 + 8*I2
I10 = simpson2(g, 4/33, 3/11, lambda u:3/11, lambda u:(1-u)/2, 600,600)
g10 = 8*I10
print(f"I1={I1:.6f} I2={I2:.6f} g9={g9:.5f} (paper 5.27231)")
print(f"I10={I10:.6f} g10={g10:.5f} (paper 5.40996)")
# the u-1/10 .. u0 extension integral
for u0 in [0.15,0.2,0.25,1/3]:
    Ix = rep_region(f,0.1,u0, 400,400)
    print(f"  Int[1/10,{u0:.4f}] = {Ix:.6f}  Delta g9 = 0.8*Ix = {0.8*Ix:.6f}")
