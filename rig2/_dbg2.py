
import mpmath as mp
mp.iv.dps=45
x = mp.iv.mpf([1,2])
print(type(x.a), type(x.a.a), x.a.a, type(x.a.b))
s = mp.iv.mpf(0)
for i in range(10):
    s = s + mp.iv.mpf(0.1)/3
print(type(s), s.a, type(s.a))
print('s.a.a', s.a.a, type(s.a.a))
print('float(s.a.a)', float(s.a.a))
print('mid attr?', hasattr(s,'mid'))
