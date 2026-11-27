
import mpmath as mp, time
print('iv dps', mp.iv.dps, 'prec', mp.iv.prec)
mp.iv.dps = 40
print('after set: iv dps', mp.iv.dps, 'prec', mp.iv.prec)
x = mp.iv.mpf(2)
print(mp.iv.log(x), mp.iv.sqrt(x))
s = mp.iv.mpf(0)
for i in range(2000):
    s = s + mp.iv.log(x)/mp.iv.sqrt(mp.iv.mpf(3))
print(s, 'width', s.b - s.a)
