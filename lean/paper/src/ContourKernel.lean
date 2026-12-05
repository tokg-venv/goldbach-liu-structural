import ContourAssembly

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Arbitrary kernels on the two-line contour, and additivity of the quadratic form

`Operator.Tapply`/`TquadForm` are the action and quadratic form of `T_N` for the model
term `K`; the kernel of `T_N` is `(P_N - D_N - K_N)` divided by the Hardy weight.  To
prove `hadd` (that the quadratic form of `T_N` is the alternating sum of the three block
quadratic forms) we need the same objects for an *arbitrary* kernel, together with the
linearity of the integrals in the kernel.

* `TapplyKernel K` / `TquadFormKernel K`: the action/quadratic form of an arbitrary kernel;
* `KernelIntegrable K alpha beta h`: the integrability package (inner integrability on the
  two lines for every base point, and outer integrability of the pairing);
* `TapplyKernel_add/sub`, `TquadFormKernel_add/sub`: linearity in the kernel.

The integrability hypotheses are exactly the Li--Liu Proposition 5.3 input; they are
bundled so that the block quadratic forms can be constructed without re-deriving them.
-/

noncomputable section

open MeasureTheory
open scoped Topology BigOperators

namespace BandCollapse

/-- The action of an arbitrary kernel on the two-line contour. -/
noncomputable def TapplyKernel (K : ℂ → ℂ → ℂ) (α β : ℝ) (s : ℂ)
    (h : ContourFun) : ℂ :=
  (∫ t : ℝ, K s (onLine α t) * h.1 t) + (∫ t : ℝ, K s (onLine β t) * h.2 t)

/-- The quadratic form of an arbitrary kernel on the two-line contour. -/
noncomputable def TquadFormKernel (K : ℂ → ℂ → ℂ) (α β : ℝ)
    (h : ContourFun) : ℂ :=
  (∫ t : ℝ, (starRingEnd ℂ) (TapplyKernel K α β (onLine α t) h) * h.1 t)
    + (∫ t : ℝ, (starRingEnd ℂ) (TapplyKernel K α β (onLine β t) h) * h.2 t)

/-- `Operator.Tapply` is `TapplyKernel` for the `T_N` kernel. -/
theorem Tapply_eq_kernel {N : ℕ} [NeZero N] (K : ℂ → ℂ → ℂ) (α β : ℝ) (s : ℂ)
    (h : ContourFun) :
    Tapply N K α β s h = TapplyKernel (fun s z => kernel N K s z) α β s h := rfl

/-- `Operator.TquadForm` is `TquadFormKernel` for the `T_N` kernel. -/
theorem TquadForm_eq_kernel {N : ℕ} [NeZero N] (K : ℂ → ℂ → ℂ) (α β : ℝ)
    (h : ContourFun) :
    TquadForm N K α β h = TquadFormKernel (fun s z => kernel N K s z) α β h := rfl

/-- **The integrability package for a kernel on the two-line contour.**  The first
component is inner integrability on both lines for every base point; the second is outer
integrability of the pairing against the line data. -/
def KernelIntegrable (K : ℂ → ℂ → ℂ) (α β : ℝ) (h : ContourFun) : Prop :=
  (∀ t : ℝ, Integrable (fun τ : ℝ => K (onLine α t) (onLine α τ) * h.1 τ))
    ∧ (∀ t : ℝ, Integrable (fun τ : ℝ => K (onLine α t) (onLine β τ) * h.2 τ))
    ∧ (∀ t : ℝ, Integrable (fun τ : ℝ => K (onLine β t) (onLine α τ) * h.1 τ))
    ∧ (∀ t : ℝ, Integrable (fun τ : ℝ => K (onLine β t) (onLine β τ) * h.2 τ))
    ∧ Integrable (fun t : ℝ =>
        (starRingEnd ℂ) (TapplyKernel K α β (onLine α t) h) * h.1 t)
    ∧ Integrable (fun t : ℝ =>
        (starRingEnd ℂ) (TapplyKernel K α β (onLine β t) h) * h.2 t)

/-- Pointwise addition of kernels, for the internal use of the linearity lemmas. -/
theorem TapplyKernel_add {A B : ℂ → ℂ → ℂ} {α β : ℝ} {s : ℂ} {h : ContourFun}
    (hAα : Integrable (fun t : ℝ => A s (onLine α t) * h.1 t))
    (hBα : Integrable (fun t : ℝ => B s (onLine α t) * h.1 t))
    (hAβ : Integrable (fun t : ℝ => A s (onLine β t) * h.2 t))
    (hBβ : Integrable (fun t : ℝ => B s (onLine β t) * h.2 t)) :
    TapplyKernel (fun s z => A s z + B s z) α β s h
      = TapplyKernel A α β s h + TapplyKernel B α β s h := by
  unfold TapplyKernel
  have hα : (∫ t : ℝ, (A s (onLine α t) + B s (onLine α t)) * h.1 t)
      = (∫ t : ℝ, A s (onLine α t) * h.1 t)
        + (∫ t : ℝ, B s (onLine α t) * h.1 t) := by
    simp_rw [add_mul]
    exact integral_add hAα hBα
  have hβ : (∫ t : ℝ, (A s (onLine β t) + B s (onLine β t)) * h.2 t)
      = (∫ t : ℝ, A s (onLine β t) * h.2 t)
        + (∫ t : ℝ, B s (onLine β t) * h.2 t) := by
    simp_rw [add_mul]
    exact integral_add hAβ hBβ
  rw [hα, hβ]
  ring

/-- Pointwise subtraction of kernels. -/
theorem TapplyKernel_sub {A B : ℂ → ℂ → ℂ} {α β : ℝ} {s : ℂ} {h : ContourFun}
    (hAα : Integrable (fun t : ℝ => A s (onLine α t) * h.1 t))
    (hBα : Integrable (fun t : ℝ => B s (onLine α t) * h.1 t))
    (hAβ : Integrable (fun t : ℝ => A s (onLine β t) * h.2 t))
    (hBβ : Integrable (fun t : ℝ => B s (onLine β t) * h.2 t)) :
    TapplyKernel (fun s z => A s z - B s z) α β s h
      = TapplyKernel A α β s h - TapplyKernel B α β s h := by
  unfold TapplyKernel
  have hα : (∫ t : ℝ, (A s (onLine α t) - B s (onLine α t)) * h.1 t)
      = (∫ t : ℝ, A s (onLine α t) * h.1 t)
        - (∫ t : ℝ, B s (onLine α t) * h.1 t) := by
    simp_rw [sub_mul]
    exact integral_sub hAα hBα
  have hβ : (∫ t : ℝ, (A s (onLine β t) - B s (onLine β t)) * h.2 t)
      = (∫ t : ℝ, A s (onLine β t) * h.2 t)
        - (∫ t : ℝ, B s (onLine β t) * h.2 t) := by
    simp_rw [sub_mul]
    exact integral_sub hAβ hBβ
  rw [hα, hβ]
  ring

/-- **Additivity of the quadratic form in the kernel.** -/
theorem TquadFormKernel_add {A B : ℂ → ℂ → ℂ} {α β : ℝ} {h : ContourFun}
    (hA : KernelIntegrable A α β h) (hB : KernelIntegrable B α β h) :
    TquadFormKernel (fun s z => A s z + B s z) α β h
      = TquadFormKernel A α β h + TquadFormKernel B α β h := by
  obtain ⟨hA1, hA2, hA3, hA4, hAout1, hAout2⟩ := hA
  obtain ⟨hB1, hB2, hB3, hB4, hBout1, hBout2⟩ := hB
  unfold TquadFormKernel
  -- rewrite the inner actions on both lines
  have hα : ∀ t : ℝ,
      (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine α t) h)
        = (starRingEnd ℂ) (TapplyKernel A α β (onLine α t) h)
          + (starRingEnd ℂ) (TapplyKernel B α β (onLine α t) h) := by
    intro t
    rw [TapplyKernel_add (hA1 t) (hB1 t) (hA2 t) (hB2 t)]
    simp
  have hβ : ∀ t : ℝ,
      (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine β t) h)
        = (starRingEnd ℂ) (TapplyKernel A α β (onLine β t) h)
          + (starRingEnd ℂ) (TapplyKernel B α β (onLine β t) h) := by
    intro t
    rw [TapplyKernel_add (hA3 t) (hB3 t) (hA4 t) (hB4 t)]
    simp
  have hα' : (∫ t : ℝ,
      (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine α t) h)
        * h.1 t)
      = (∫ t : ℝ, (starRingEnd ℂ) (TapplyKernel A α β (onLine α t) h) * h.1 t)
        + (∫ t : ℝ, (starRingEnd ℂ) (TapplyKernel B α β (onLine α t) h) * h.1 t) := by
    simp_rw [hα]
    simp_rw [add_mul]
    exact integral_add hAout1 hBout1
  have hβ' : (∫ t : ℝ,
      (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine β t) h)
        * h.2 t)
      = (∫ t : ℝ, (starRingEnd ℂ) (TapplyKernel A α β (onLine β t) h) * h.2 t)
        + (∫ t : ℝ, (starRingEnd ℂ) (TapplyKernel B α β (onLine β t) h) * h.2 t) := by
    simp_rw [hβ]
    simp_rw [add_mul]
    exact integral_add hAout2 hBout2
  rw [hα', hβ']
  ring

end BandCollapse