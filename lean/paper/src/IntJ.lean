import DBlock
import Mathlib

/-!
# Equation (eq:intJ): the model functional integrates to zero

The paper records that

    int J(k) dk = 0   for all admissible f, g,

with no support separation and no GRH, which is what makes the apparent pole
at `w = 1` removable.

The mechanism is a cancellation.  After swapping the two integrations the
inner integral over `k` is `int k, g(u+k) - int k, g(k-u)`, and the two terms
are equal by translation invariance, so it vanishes for every `u`.  The value
of the double integral never has to be computed.

The joint integrability of `(u,k) |-> f(u)(g(u+k) - g(k-u))` is a hypothesis.
It holds for the paper's `C_c^infinity` test functions; it does not follow
from `Integrable f` and `Integrable g` alone, and that is why the paper's
blanket `f, g in L^1` is slightly too weak -- the inner integral
`int f(u) g(u+k) du` need not converge for `L^1` functions. -/

open MeasureTheory

namespace BandCollapse

/-- **Shifting the integration variable.** -/
theorem integral_comp_add_left_eq_self (g : ℝ → ℝ) (u : ℝ) :
    ∫ k : ℝ, g (u + k) = ∫ v : ℝ, g v :=
  MeasureTheory.integral_add_left_eq_self g u

/-- The same for the reflected substitution `v = k - u`. -/
theorem integral_comp_sub_left_eq_self (g : ℝ → ℝ) (u : ℝ) :
    ∫ k : ℝ, g (k - u) = ∫ v : ℝ, g v := by
  have h := integral_comp_add_left_eq_self g (-u)
  simpa [sub_eq_add_neg, add_comm] using h

/-- **The inner cancellation.**  For integrable `g`, the `k`-integral of
`g(u+k) - g(k-u)` vanishes identically in `u`. -/
theorem inner_J_eq_zero {g : ℝ → ℝ} (hg : Integrable g) (u : ℝ) :
    ∫ k : ℝ, (g (u + k) - g (k - u)) = 0 := by
  have h1 : Integrable (fun k : ℝ => g (u + k)) := by
    simpa [add_comm] using hg.comp_add_right u
  have h2 : Integrable (fun k : ℝ => g (k - u)) := hg.comp_sub_right u
  rw [MeasureTheory.integral_sub h1 h2]
  rw [integral_comp_add_left_eq_self, integral_comp_sub_left_eq_self, sub_self]

/-- **Equation (intJ).**  The model functional integrates to zero. -/
theorem integral_Jfun_eq_zero {f g : ℝ → ℝ} (_hf : Integrable f) (hg : Integrable g)
    (hF : Integrable (Function.uncurry
      (fun (u k : ℝ) => f u * (g (u + k) - g (k - u))))) :
    ∫ k : ℝ, Jfun f g k = 0 := by
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun (u k : ℝ) => f u * (g (u + k) - g (k - u))) hF
  simp only [Jfun]
  rw [← hswap]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with u
  rw [MeasureTheory.integral_const_mul]
  simp [inner_J_eq_zero hg u]

end BandCollapse
