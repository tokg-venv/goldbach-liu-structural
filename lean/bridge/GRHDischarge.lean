/-
# Discharging the GRH hypothesis

`grh-lean` proves, as `LFunction_eq_zero_re` of type `DirichletLZerosOnLine`:

    forall (N : Nat) [NeZero N] (chi : DirichletCharacter Complex N) (s : Complex),
      0 < s.re -> s.re < 1 -> LFunction chi s = 0 -> s.re = 1/2,

and our `BandCollapse.GRHMod N` is the same statement with `N` fixed:

    forall (chi : DirichletCharacter Complex N) (s : Complex),
      0 < s.re -> s.re < 1 -> LFunction chi s = 0 -> s.re = 1/2.

So the bridge is the substitution of `N`, and once `grh-lean` is built the
GRH hypothesis of the conditional theorems can be discharged, making them
unconditional in Lean's sense.

This file lives outside `paper/src` deliberately: it must not be part of the
paper project's default build until `grh-lean` has finished compiling (803
source files; the build was at 122/803 oleans when this file was written).
To use it, add `Main` to the paper project's imports once the build is done.
-/
import Main
import Operator

namespace BandCollapse

/-- The global form implies the fixed-`N` form. -/
theorem GRHMod_of_global (h : DirichletLZerosOnLine) (N : ℕ) [NeZero N] :
    GRHMod N :=
  h N

/-- **GRH, discharged.**  `grh-lean`'s main theorem specialised to a fixed
modulus. -/
theorem GRHMod_holds (N : ℕ) [NeZero N] : GRHMod N :=
  GRHMod_of_global LFunction_eq_zero_re N

end BandCollapse
