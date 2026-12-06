import ContourKernelBlocks
import ContourPBlock

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The Fubini identification of the P block

The kernel of the P block is

  Pkernel N s z = PN N s z / ((1+s)(1+conj z)),
  PN N s z = (2/phi) * sum_{chi odd} gchi N chi s * conj (gchi N chi z),

with phi = N.totient.  This file proves the Fubini identification of the P block: the
quadratic form of Pkernel is the odd-character P-block quadratic form built from the
two-line contour functional Pslot.  Concretely, inserting Pkernel into TapplyKernel
and exchanging the finite character sum with the one-dimensional integrals gives

  TquadFormKernel Pkernel alpha beta h
     = (2/phi) * sum_{chi odd} |Lambda_chi|^2,

where Lambda_chi = Pslot is the two-line g_chi contour functional.  The only analytic
inputs are the integrability of the one-dimensional pieces; every exchange of a sum
and an integral is a finite sum over the Fintype of Dirichlet characters, and is
handled by integral_finsetSum.  In particular no genuine two-dimensional Fubini
A theorem is needed: TapplyKernel/TquadFormKernel already separate the two integrations.

The precise identity proved below is the conjugate form
TquadFormKernel Pkernel alpha beta h = PquadForm N alpha beta (conjContour h):
the kernel contains conj (gchi N chi z) in its second slot and the outer pairing
conjugates the action, so the resulting Lambda_chi is the one of the *conjugated*
test function.  For a real-valued contour element (starRingEnd (h_i t) = h_i t) this
is exactly PquadForm N alpha beta h, which is the statement requested; see
TquadFormKernel_Pkernel_eq_PquadForm.
-/

noncomputable section
open MeasureTheory
open scoped Topology BigOperators

namespace BandCollapse

attribute [local instance] Classical.propDecidable

/-- Componentwise conjugation of a contour element. -/
def conjContour (h : ContourFun) : ContourFun :=
  (fun t : ℝ => starRingEnd ℂ (h.1 t), fun t : ℝ => starRingEnd ℂ (h.2 t))

/-- The chi-summand of the P kernel, with the 2/phi prefactor and the odd character
filter removed. -/
noncomputable def PkernelTerm (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s z : ℂ) : ℂ :=
  gchi N χ s * starRingEnd ℂ (gchi N χ z) / ((1 + s) * (1 + starRingEnd ℂ z))

/-- One line of the Lambda_chi functional applied to conj h. -/
noncomputable def PslotLine (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (σ : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, gchi N χ (onLine σ t) * starRingEnd ℂ (g t) / (1 + onLine σ t)

/-- One line of the conjugate Lambda_chi functional (the one produced by the outer
pairing of TquadFormKernel). -/
noncomputable def PslotLineConj (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (σ : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
    / (1 + starRingEnd ℂ (onLine σ t))

/-- The prefactor 2/phi is real. -/
lemma conj_two_div_totient (N : ℕ) :
    starRingEnd ℂ (2 / (Nat.totient N : ℂ)) = 2 / (Nat.totient N : ℂ) := by
  have h := Complex.conj_ofReal ((2 : ℝ) / (Nat.totient N : ℝ))
  simpa using h

/-- Decomposition of the P kernel into characters. -/
lemma Pkernel_eq_sum {N : ℕ} [NeZero N] (s z : ℂ) :
    Pkernel N s z = (2 / (Nat.totient N : ℂ)) *
      ∑ χ : DirichletCharacter ℂ N, if χ.Odd then PkernelTerm N χ s z else 0 := by
  unfold Pkernel PN PkernelTerm
  conv_lhs => rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  by_cases h : χ.Odd <;> simp [h]

/-- A division rearrangement used when extracting the one-dimensional factors. -/
lemma kernelTerm_mul_eq (a b c d e : ℂ) :
    a * c / (b * d) * e = (a / b) * (c * e / d) := by
  rw [div_mul_eq_mul_div, div_mul_div_comm]
  ring

/-- Integrability transfers from gchi * conj g / (1 + line) to the conjugated
integrand conj gchi * g / (1 + conj line). -/
lemma integrable_conj_PslotLine {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {σ : ℝ} {g : ℝ → ℂ}
    (h : Integrable (fun t : ℝ => gchi N χ (onLine σ t) * starRingEnd ℂ (g t)
      / (1 + onLine σ t))) :
    Integrable (fun t : ℝ => starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
      / (1 + starRingEnd ℂ (onLine σ t))) := by
  refine (integrable_conj h).congr (Filter.Eventually.of_forall (fun t => ?_))
  simp only [map_div₀, map_add, map_mul, map_one, starRingEnd_self_apply]

/-- One line of the action of Pkernel.  Pulling the finite character sum out of
the one-dimensional integral leaves the conjugated Pslot component. -/
lemma integral_Pkernel_mul_eq {N : ℕ} [NeZero N] (σ : ℝ) {s : ℂ} (g : ℝ → ℂ)
    (hint : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine σ t) * starRingEnd ℂ (g t)
        / (1 + onLine σ t))) :
    (∫ t : ℝ, Pkernel N s (onLine σ t) * g t)
      = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then (gchi N χ s * PslotLineConj N χ σ g) / (1 + s) else 0 := by
  classical
  have hbase : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
        / (1 + starRingEnd ℂ (onLine σ t))) :=
    fun χ => integrable_conj_PslotLine (hint χ)
  have hfun : ∀ χ : DirichletCharacter ℂ N,
      (fun t : ℝ => PkernelTerm N χ s (onLine σ t) * g t)
        = fun t : ℝ => (gchi N χ s / (1 + s)) *
            (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
              / (1 + starRingEnd ℂ (onLine σ t))) := by
    intro χ
    funext t
    rw [PkernelTerm]
    exact kernelTerm_mul_eq _ _ _ _ _
  have hInt : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => (if χ.Odd then PkernelTerm N χ s (onLine σ t) else 0) * g t) := by
    intro χ
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      rw [hfun χ]
      exact (hbase χ).const_mul _
    · simp [hχ]
  calc
    (∫ t : ℝ, Pkernel N s (onLine σ t) * g t)
        = ∫ t : ℝ, (2 / (Nat.totient N : ℂ)) *
            ((∑ χ : DirichletCharacter ℂ N,
              if χ.Odd then PkernelTerm N χ s (onLine σ t) else 0) * g t) := by
          apply integral_congr_ae
          filter_upwards with t
          rw [Pkernel_eq_sum]
          ring
    _ = (2 / (Nat.totient N : ℂ)) *
          ∫ t : ℝ, (∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then PkernelTerm N χ s (onLine σ t) else 0) * g t := by
          rw [integral_const_mul]
    _ = (2 / (Nat.totient N : ℂ)) *
          ∫ t : ℝ, ∑ χ : DirichletCharacter ℂ N,
            (if χ.Odd then PkernelTerm N χ s (onLine σ t) else 0) * g t := by
          congr 1
          apply integral_congr_ae
          filter_upwards with t
          rw [Finset.sum_mul]
    _ = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            ∫ t : ℝ, (if χ.Odd then PkernelTerm N χ s (onLine σ t) else 0) * g t := by
          congr 1
          exact integral_finsetSum Finset.univ (fun χ _ => hInt χ)
    _ = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then (gchi N χ s * PslotLineConj N χ σ g) / (1 + s) else 0 := by
          congr 1
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          by_cases hχ : χ.Odd
          · simp only [hχ, ite_true]
            rw [hfun χ, integral_const_mul]
            unfold PslotLineConj
            rw [div_mul_eq_mul_div]
          · simp [hχ]

/-- The action of Pkernel on the two-line contour. -/
lemma TapplyKernel_Pkernel_eq {N : ℕ} [NeZero N] {α β : ℝ} (h : ContourFun) {s : ℂ}
    (hintα : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine α t) * starRingEnd ℂ (h.1 t)
        / (1 + onLine α t)))
    (hintβ : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine β t) * starRingEnd ℂ (h.2 t)
        / (1 + onLine β t))) :
    TapplyKernel (fun s z => Pkernel N s z) α β s h
      = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then
              (gchi N χ s * (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)) / (1 + s)
            else 0 := by
  unfold TapplyKernel
  rw [integral_Pkernel_mul_eq α h.1 hintα, integral_Pkernel_mul_eq β h.2 hintβ]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  by_cases hχ : χ.Odd
  · simp only [hχ, ite_true]
    rw [← add_div, mul_add]
  · simp [hχ]

/-- The conjugated one-line functional is the conjugate of the one-line functional. -/
lemma PslotLineConj_eq_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} {g : ℝ → ℂ} :
    PslotLineConj N χ σ g = starRingEnd ℂ (PslotLine N χ σ g) := by
  unfold PslotLineConj PslotLine
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_div₀, map_add, map_mul, map_one, starRingEnd_self_apply]

/-- The conjugate of the two-line functional. -/
lemma Jchi_eq_conj {N : ℕ} [NeZero N] {α β : ℝ} (h : ContourFun)
    (χ : DirichletCharacter ℂ N) :
    PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2
      = starRingEnd ℂ (PslotLine N χ α h.1 + PslotLine N χ β h.2) := by
  rw [PslotLineConj_eq_conj, PslotLineConj_eq_conj, map_add]

/-- Pslot of conjContour h is the sum of the two one-line functionals. -/
lemma Pslot_conjContour {N : ℕ} [NeZero N] {α β : ℝ} (h : ContourFun)
    (χ : DirichletCharacter ℂ N) :
    PslotLine N χ α h.1 + PslotLine N χ β h.2 = Pslot N α β (conjContour h) χ := by
  have h1 : (conjContour h).1 = fun t : ℝ => starRingEnd ℂ (h.1 t) := by
    simp [conjContour]
  have h2 : (conjContour h).2 = fun t : ℝ => starRingEnd ℂ (h.2 t) := by
    simp [conjContour]
  unfold PslotLine Pslot
  simp only [h1, h2, onLine, add_assoc]

/-- One outer line of the quadratic form. -/
lemma outer_line_eq {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    {σ : ℝ} (g : ℝ → ℂ)
    (hintα : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine α t) * starRingEnd ℂ (h.1 t)
        / (1 + onLine α t)))
    (hintβ : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine β t) * starRingEnd ℂ (h.2 t)
        / (1 + onLine β t)))
    (hout : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
        / (1 + starRingEnd ℂ (onLine σ t)))) :
    (∫ t : ℝ, starRingEnd ℂ (TapplyKernel (fun s z => Pkernel N s z) α β (onLine σ t) h)
        * g t)
      = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then
              starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
                * (PslotLineConj N χ σ g)
            else 0 := by
  classical
  have hpoint : ∀ t : ℝ,
      starRingEnd ℂ (TapplyKernel (fun s z => Pkernel N s z) α β (onLine σ t) h) * g t
        = (2 / (Nat.totient N : ℂ)) *
            ∑ χ : DirichletCharacter ℂ N,
              if χ.Odd then
                starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
                  * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
                      / (1 + starRingEnd ℂ (onLine σ t)))
              else 0 := by
    intro t
    rw [TapplyKernel_Pkernel_eq h hintα hintβ]
    rw [map_mul, conj_two_div_totient, map_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      simp only [map_div₀, map_mul, map_add, map_one]
      ring
    · simp [hχ]
  have hInt : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => if χ.Odd then
        starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
          * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
              / (1 + starRingEnd ℂ (onLine σ t)))
        else 0) := by
    intro χ
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      exact (hout χ).const_mul _
    · simp [hχ]
  have hIntEq : (∫ t : ℝ,
        starRingEnd ℂ (TapplyKernel (fun s z => Pkernel N s z) α β (onLine σ t) h) * g t)
      = ∫ t : ℝ, (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then
              starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
                * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
                    / (1 + starRingEnd ℂ (onLine σ t)))
            else 0 := by
    apply integral_congr_ae
    filter_upwards with t
    exact hpoint t
  rw [hIntEq, integral_const_mul]
  congr 1
  have hsum : (∫ t : ℝ, ∑ χ : DirichletCharacter ℂ N, if χ.Odd then
        starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
          * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
              / (1 + starRingEnd ℂ (onLine σ t)))
        else 0)
      = ∑ χ : DirichletCharacter ℂ N, if χ.Odd then
          starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
            * PslotLineConj N χ σ g
        else 0 := by
    rw [integral_finsetSum (s := Finset.univ) (f := fun χ (t : ℝ) => if χ.Odd then
        starRingEnd ℂ (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
          * (starRingEnd ℂ (gchi N χ (onLine σ t)) * g t
              / (1 + starRingEnd ℂ (onLine σ t)))
        else 0) (fun χ _ => hInt χ)]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      rw [integral_const_mul]
      rfl
    · simp [hχ]
  rw [hsum]

/-- The quadratic form of Pkernel is the P-block quadratic form of the conjugated
contour element. -/
theorem TquadFormKernel_Pkernel_eq_PquadForm_conj {N : ℕ} [NeZero N] {α β : ℝ}
    {h : ContourFun}
    (hintα : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine α t) * starRingEnd ℂ (h.1 t)
        / (1 + onLine α t)))
    (hintβ : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine β t) * starRingEnd ℂ (h.2 t)
        / (1 + onLine β t))) :
    TquadFormKernel (fun s z => Pkernel N s z) α β h
      = PquadForm N α β (conjContour h) := by
  classical
  have houtα : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => starRingEnd ℂ (gchi N χ (onLine α t)) * h.1 t
        / (1 + starRingEnd ℂ (onLine α t))) :=
    fun χ => integrable_conj_PslotLine (hintα χ)
  have houtβ : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => starRingEnd ℂ (gchi N χ (onLine β t)) * h.2 t
        / (1 + starRingEnd ℂ (onLine β t))) :=
    fun χ => integrable_conj_PslotLine (hintβ χ)
  have key : TquadFormKernel (fun s z => Pkernel N s z) α β h
      = (2 / (Nat.totient N : ℂ)) *
          ∑ χ : DirichletCharacter ℂ N,
            if χ.Odd then
              (PslotLine N χ α h.1 + PslotLine N χ β h.2)
                * (PslotLineConj N χ α h.1 + PslotLineConj N χ β h.2)
            else 0 := by
    unfold TquadFormKernel
    rw [outer_line_eq (σ := α) h.1 hintα hintβ houtα,
      outer_line_eq (σ := β) h.2 hintα hintβ houtβ]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases hχ : χ.Odd
    · simp only [hχ, ite_true]
      rw [← mul_add, Jchi_eq_conj h χ, starRingEnd_self_apply]
    · simp [hχ]
  rw [key]
  unfold PquadForm
  congr 1
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  by_cases hχ : χ.Odd
  · simp only [hχ, ite_true]
    rw [Pslot_conjContour h χ, Jchi_eq_conj h χ, Pslot_conjContour h χ]
    exact RCLike.mul_conj _
  · simp [hχ]

/-- The P-block Fubini identification.  On the band-limited class, with the
one-dimensional integrability of the g_chi products, the quadratic form of the
P kernel is the odd-character P-block quadratic form.

The reality hypothesis hconj is what identifies the conjugated contour element with
h itself; without it the correct identity is
TquadFormKernel_Pkernel_eq_PquadForm_conj. -/
theorem TquadFormKernel_Pkernel_eq_PquadForm {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ} {h : ContourFun}
    (_B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h)
    (_hN : 1 ≤ N) (_hα : 0 < α) (_hβ : 0 < β) (_hαc : α ≤ c) (_hβc : β ≤ c)
    (_hc : 1 / 2 < c) (_hCI : 0 ≤ C_I) (_hC2 : 0 ≤ C_h2) (_hC4 : 0 ≤ C_h4)
    (_hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (_hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hintα : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine α t) * starRingEnd ℂ (h.1 t)
        / (1 + onLine α t)))
    (hintβ : ∀ χ : DirichletCharacter ℂ N,
      Integrable (fun t : ℝ => gchi N χ (onLine β t) * starRingEnd ℂ (h.2 t)
        / (1 + onLine β t)))
    (hconj : ∀ t : ℝ, starRingEnd ℂ (h.1 t) = h.1 t ∧ starRingEnd ℂ (h.2 t) = h.2 t) :
    TquadFormKernel (fun s z => Pkernel N s z) α β h = PquadForm N α β h := by
  rw [TquadFormKernel_Pkernel_eq_PquadForm_conj hintα hintβ]
  have hconj_eq : conjContour h = h := by
    have h1 : (fun t : ℝ => starRingEnd ℂ (h.1 t)) = h.1 :=
      funext (fun t => (hconj t).1)
    have h2 : (fun t : ℝ => starRingEnd ℂ (h.2 t)) = h.2 :=
      funext (fun t => (hconj t).2)
    unfold conjContour
    rw [h1, h2]
  rw [hconj_eq]

end BandCollapse

end
