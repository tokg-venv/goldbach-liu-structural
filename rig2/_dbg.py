
import mpmath as mp
mp.iv.dps=45
x = mp.iv.mpf([1,2])
print(type(x), type(x.a), type(x.b))
y = (x.a+x.b)/2
print('y type', type(y))
z = 0 + (x.a+x.b)/2
print('z type', type(z))
print(float(y))
try:
    print(float(z))
except Exception as e:
    print('float(z) fails', e)
