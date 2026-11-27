
p="bandwidth_test.py"; s=open(p).read()
s = s.replace('    A = -(lam_n/np.sqrt(ns))[None, :] @ (H[None, :]*np.conj(chi_n))   # careful: A_chi = -sum lam chi n^-1/2 H\n', '')
open(p,"w").write(s)
print("patched")
