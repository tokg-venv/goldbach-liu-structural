import MellinModel4

namespace BandCollapse

open MeasureTheory

/-!
# Complex-valued model functions of Lemma 7.2

Beta5.lean defines `C0`, `J0`, `H0` for real-valued `phi`, because their values at integers are
used in (7.10)-(7.12).  The identity (7.8), however, is a complex-analytic statement: `mellin`,
`Kminus` and `betaIntegral` are all complex-valued, and every coercion of a real integral
obstructs rewriting (`integral_ofReal` only matches a whole coercion, not the products that
occur inside the integrands).  So the model functions are repeated here for `phi : R -> C`; the
paper's real case is the specialisation to real-valued `phi`, and (7.8) is an algebraic identity
that does not use realness.
-/

/-- Positive-difference convolution, complex-valued. -/
noncomputable def C0C (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y)

/-- Negative-sum convolution, complex-valued. -/
noncomputable def J0C (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ u in Set.Ioc (0 : ℝ) y, φ u * φ (y - u)

/-- `H0 = 2 C0 - J0`, complex-valued. -/
noncomputable def H0C (φ : ℝ → ℂ) : ℝ → ℂ := fun y => 2 * C0C φ y - J0C φ y

/-- `Htilde0`, the Mellin transform of `H0`. -/
noncomputable def Htilde0 (φ : ℝ → ℂ) (w : ℂ) : ℂ := mellin (H0C φ) w

/-- **(7.8) is stated for this object.**  The right-hand side:

  (1/2pi) ∫_t PhiTilde(eta+it) PhiTilde(w-(eta+it)) K_-(eta+it, w-(eta+it)) dt,

with `PhiTilde = mellin Phi` and `Phi = sqrt(u) phi(u)`. -/
noncomputable def contourRHS (Φ : ℝ → ℂ) (η : ℝ) (w : ℂ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ,
    mellin Φ ((η : ℂ) + (t : ℂ) * Complex.I)
      * mellin Φ (w - ((η : ℂ) + (t : ℂ) * Complex.I))
      * Kminus ((η : ℂ) + (t : ℂ) * Complex.I) (w - ((η : ℂ) + (t : ℂ) * Complex.I))

/-- **The substitution `u = r - y`, complex-valued.** -/
theorem C0C_eq_translate (φ : ℝ → ℂ) (y : ℝ) :
    C0C φ y = ∫ r in Set.Ioi y, φ (r - y) * φ r := by
  unfold C0C
  have hmp : MeasurePreserving (fun r : ℝ => -y + r) (volume : Measure ℝ) volume :=
    MeasureTheory.measurePreserving_add_left volume (-y)
  have hemb : MeasurableEmbedding (fun r : ℝ => -y + r) :=
    (MeasurableEquiv.addLeft (-y)).measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb (fun u : ℝ => φ u * φ (u + y)) (Set.Ioi (0 : ℝ))
  rw [show (fun r : ℝ => -y + r) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi y by
    ext r
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith] at h
  simpa only [show ∀ r : ℝ, -y + r + y = r by intro r; ring,
    show ∀ x : ℝ, y + (x + -y) = x by intro x; ring, sub_eq_add_neg, add_comm] using h.symm

/-- **The inner substitution `y -> r - y`, complex-valued.** -/
theorem inner_substC {φ : ℝ → ℂ} {w : ℂ} {r : ℝ} :
    (∫ y in (0 : ℝ)..r, (y : ℂ) ^ (w - 1) * φ (r - y))
      = ∫ u in (0 : ℝ)..r, ((r - u : ℝ) : ℂ) ^ (w - 1) * φ u := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => ((r - u : ℝ) : ℂ) ^ (w - 1) * φ u) (d := r)
    (a := (0 : ℝ)) (b := r)
  simpa only [sub_self, sub_zero, show ∀ y : ℝ, r - (r - y) = y by intro y; ring] using h

end BandCollapse
