import numpy as np, scipy.special as sp
w = 0.06+40j
print("loggamma(1-w):", sp.loggamma(1-w))
print("Gamma(0.5-40j):", sp.loggamma(0.5-40j))
print("|exp(loggamma(1-w))| =", abs(np.exp(sp.loggamma(1-w))))
print("1/|Gamma(1-w)| =", abs(np.exp(-sp.loggamma(1-w))))
print("Gamma(1-w) finite:", sp.gamma(1-w))
# K_- factor product in log domain
w = 0.06+40j; s=0.06+40j; zb=0.06+40j
l1 = sp.loggamma(0.5-s)+sp.loggamma(0.5-zb)-sp.loggamma(1-s-zb)
print("term3 log-combined =", l1, " exp=", abs(np.exp(l1)))
