import X1Hol
import Mathlib

/-!
# Proposition 4.4: the zeta factor of formula (2.12) is holomorphic on the strip

In (2.12) the zeta factor is `zeta(1 - s - z)`.  Its only pole is at
`1 - s - z = 1`, i.e. `s + z = 0`, and in the paper's strip `0 < Re s, Re z < 3/2`
one has `Re(s + z) > 0`, so the pole is outside.  Hence `zeta(1 - s - z)` is
holomorphic there, and so is the product with the Gamma ratio `X_1`.

So Proposition 4.4's *holomorphy* claim is an assembly of pole-free factors;
the analytic content is the identity (2.12) itself, which is where the zeta
functional equation is used. -/

open MeasureTheory

namespace BandCollapse

/-- **`zeta(1 - s - z)` is holomorphic in `s` on the strip.** -/
theorem zeta_one_sub_differentiableAt {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => riemannZeta (1 - (w + z))) s := by
  have hsum : (s + z).re = s.re + z.re := by
    simp [Complex.add_re]
  have hne : (1 : ℂ) - (s + z) ≠ 1 := by
    intro h
    have hzero : (s + z).re = 0 := by
      have := congrArg Complex.re h
      simpa using this
    linarith
  exact (differentiableAt_riemannZeta hne).comp s
    ((differentiableAt_const (c := (1 : ℂ))).sub
      (differentiableAt_id.add (differentiableAt_const (c := z))))

/-- **The product `zeta(1 - s - z) X_1(s) X_1(z)` is holomorphic in `s`.** -/
theorem zeta_mul_X1_differentiableAt {s z : ℂ}
    (hs1 : 0 < s.re) (hs2 : s.re < 3 / 2) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => riemannZeta (1 - (w + z)) * X1 w * X1 z) s := by
  exact ((zeta_one_sub_differentiableAt hs1 hz).mul (X1_differentiableAt hs1 hs2)).mul
    (differentiableAt_const (c := X1 z))

end BandCollapse