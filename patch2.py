
import re
s = open("model2.py").read()
s = s.replace("z = mp.zeta(s); z1 = mp.zeta(s,1); z2 = mp.zeta(s,2)",
              "z = mp.zeta(s); z1 = mp.zeta(s, derivative=1); z2 = mp.zeta(s, derivative=2)")
open("model2.py","w").write(s)
print("patched derivative args")
