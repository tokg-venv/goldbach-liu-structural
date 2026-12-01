import Operator
import Dirichlet2
import Mathlib

/-!
# `D_N` as an `ℕ`-indexed Dirichlet series

`DN` is a `tsum` over the subtype of integers coprime to `N`.  Its `ℕ`-indexed
form is what the differentiability machinery applies to. -/

open MeasureTheory ArithmeticFunction

namespace BandCollapse

/-- **`D_N` as an `ℕ`-indexed sum.** -/
theorem DN_eq_tsum_nat (N : ℕ) (w : ℂ) :
    DN N w
      = ∑' n : ℕ,
          (if Nat.Coprime n N then ((vonMangoldt n : ℂ) ^ 2) else 0) *
            (n : ℂ) ^ (-(1 + w)) := by
  rw [DN]
  change (∑' n : ↥{n : ℕ | Nat.Coprime n N},
      ((vonMangoldt (n : ℕ) : ℂ) ^ 2 * ((n : ℕ) : ℂ) ^ (-(1 + w))))
    = ∑' n : ℕ,
        (if Nat.Coprime n N then ((vonMangoldt n : ℂ) ^ 2) else 0) * (n : ℂ) ^ (-(1 + w))
  rw [tsum_subtype (s := {n : ℕ | Nat.Coprime n N})
    (f := fun m : ℕ => ((vonMangoldt m : ℂ) ^ 2 * (m : ℂ) ^ (-(1 + w))))]
  congr 1
  funext n
  by_cases h : Nat.Coprime n N
  · rw [Set.indicator_of_mem (show n ∈ {n : ℕ | Nat.Coprime n N} from h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | Nat.Coprime n N} from h), ite_eq_right h,
      zero_mul]

end BandCollapse