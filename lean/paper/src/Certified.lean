import Quant
import Mathlib

/-!
# The certified violations of (R): the interval arithmetic of Theorem 7.1

Theorem 7.1 refutes (R) at three values of `N` by enclosing a variational
lower bound `Q <= ||T_N||` and `delta_N` in rigorous intervals and observing
that the intervals are disjoint with the lower bound on the left.  The
numerical production of the intervals (sieves, quadrature, error budgets) is
not formalized; what is formalized here is the arithmetic step that turns the
intervals into the refutation, together with the three concrete instances.

The intervals are those printed in the paper's Theorem 7.1 proof. -/

namespace BandCollapse

/-- **A pair of intervals refutes (R).**  If `q` is a lower bound for a
rigorous lower bound `Q` on the operator norm, `delta` is a rigorous upper
bound for `delta_N`, and the intervals are disjoint, then (R) fails. -/
theorem not_IsR_of_interval_certificate
    {qlo dhi normT delta : ℝ}
    (hq : qlo ≤ normT) (hd : delta ≤ dhi) (hgt : dhi < qlo) (hδ : 0 < delta) :
    ¬ IsR (normT / delta) :=
  not_IsR_of_certificate hq hd hgt hδ

-- The three interval pairs of the paper, as arithmetic facts.

/-- `N = 90014`: the lower endpoint of `Q` exceeds the upper endpoint of
`delta_N` by `4.802e-2`. -/
theorem margin_90014 :
    (0.147566682867 : ℝ) < 0.195586911273 := by norm_num

/-- `N = 90026`: margin `2.054e-2`. -/
theorem margin_90026 :
    (0.147559433781 : ℝ) < 0.168100323250 := by norm_num

/-- `N = 40022`: margin `6.524e-4`, the tightest of the three. -/
theorem margin_40022 :
    (0.198146962777 : ℝ) < 0.198799361728 := by norm_num

/-- **Theorem 7.1 at `N = 90014`.**  Given the two rigorous intervals, (R)
fails at `N = 90014`. -/
theorem certified_90014 {normT delta : ℝ}
    (hq : (0.195586911273 : ℝ) ≤ normT)
    (hd : delta ≤ (0.147566682867 : ℝ))
    (hδ : 0 < delta) :
    ¬ IsR (normT / delta) :=
  not_IsR_of_interval_certificate hq hd margin_90014 hδ

/-- **Theorem 7.1 at `N = 90026`.** -/
theorem certified_90026 {normT delta : ℝ}
    (hq : (0.168100323250 : ℝ) ≤ normT)
    (hd : delta ≤ (0.147559433781 : ℝ))
    (hδ : 0 < delta) :
    ¬ IsR (normT / delta) :=
  not_IsR_of_interval_certificate hq hd margin_90026 hδ

/-- **Theorem 7.1 at `N = 40022`.** -/
theorem certified_40022 {normT delta : ℝ}
    (hq : (0.198799361728 : ℝ) ≤ normT)
    (hd : delta ≤ (0.198146962777 : ℝ))
    (hδ : 0 < delta) :
    ¬ IsR (normT / delta) :=
  not_IsR_of_interval_certificate hq hd margin_40022 hδ

end BandCollapse
