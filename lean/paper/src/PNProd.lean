import ZetaHol
import Mathlib

/-!
# Proposition 4.4: the Euler product and the exponential factor of (2.12)

Formula (2.11) of Li--Liu defines

  P_N(w) = prod over primes p > 2, p not dividing N, of (1 + p^(-w)/(p-2)),

an *infinite* Euler product -- not a finite one.  It converges for `Re w > 0`
because `sum p^(-w)` does, and so is holomorphic there.  That convergence is not
proved here; it is the same kind of Euler-product analysis that `EulerProduct.lean`
does for the singular series and is a separate obligation.

The other remaining factor of (2.12), `(pi/N)^(s+z)`, is an exponential of a
linear function and is holomorphic wherever `pi/N` is nonzero. -/

open MeasureTheory

namespace BandCollapse

/-- The Euler product `P_N` of formula (2.11). -/
noncomputable def PNprod (N : ℕ) (w : ℂ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
    (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))

/-- **The exponential factor `(pi/N)^(s+z)` is holomorphic in `s`.** -/
theorem cpow_pi_div_differentiableAt {N : ℕ} (hN : 0 < N) (z : ℂ) (s : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => ((Real.pi : ℂ) / N) ^ (w + z)) s := by
  have hc : ((Real.pi : ℂ) / N) ≠ 0 := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) this
  have hlin : DifferentiableAt ℂ (fun w : ℂ => w + z) s :=
    differentiableAt_id.add (differentiableAt_const (c := z))
  exact hlin.const_cpow (Or.inl hc)

end BandCollapse