import Operator
import Mathlib

/-!
# Proposition 3.2: the Hermitian symmetry of the character kernel

The paper's `P_N(s, z)` is the Hermitian kernel

  P_N(s,z) = (2/phi(N)) sum_{chi odd} g_chi(s) conj (g_chi(z)),

which is what `Operator.PN` defines.  Its symmetry (3.3) in this form is
conjugation-symmetry: `P_N(s,z) = conj (P_N(z,s))`.  (The paper's other
displayed form, `P_N(s,z) = P_N(z,s)`, is for the two-variable kernel
`sum g_chi(s) g_chibar(z)` without the conjugation, which is a different
object; the paper keeps the two forms distinct -- 'The Hermitian kernel used
later is P_N(s, conj z)'.)

The proof is that conjugation commutes with the finite character sum and
exchanges the two factors `g_chi(z)` and `conj (g_chi(s))`. -/

open MeasureTheory

namespace BandCollapse

/-- **The Hermitian symmetry of `P_N`.** -/
theorem PN_conj_symm (N : ℕ) [NeZero N] (s z : ℂ) :
    PN N s z = (starRingEnd ℂ) (PN N z s) := by
  unfold PN
  have h2 : (starRingEnd ℂ) ((2 : ℂ) / (Nat.totient N : ℂ))
      = (2 : ℂ) / (Nat.totient N : ℂ) := by
    rw [map_div₀, map_ofNat, map_natCast]
  rw [map_mul, h2, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  by_cases h : χ.Odd
  · simp only [h, ite_true]
    rw [map_mul]
    have hstar : (starRingEnd ℂ) ((starRingEnd ℂ) (gchi N χ s)) = gchi N χ s := by
      exact star_star _
    rw [hstar]
    ring
  · simp [h]

end BandCollapse