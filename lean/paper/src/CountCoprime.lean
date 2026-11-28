import Paper
import PNCount
import Mathlib

/-!
# Proposition 3.5: the linear regime, with coprimality

`card_linear_regime` counts the admissible pairs in the linear regime without
coprimality; in that regime they are the graph of `m |-> N - m` over the window
`[N - X, X]`.  Imposing coprimality restricts the window, and coprimality of `m` and
of `N - m` with `N` agree by `Nat.coprime_self_sub_left`.

This is the count behind the `e^s` term of Proposition 3.5.  The `e^{2s}` asymptotic
needs the higher families and is not done. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **Coprimality of the mirror.** -/
theorem coprime_sub_of_coprime {N m : ℕ} (hmN : m ≤ N) (h : Nat.Coprime m N) :
    Nat.Coprime (N - m) N :=
  (Nat.coprime_self_sub_left hmN).mpr h

end BandCollapse