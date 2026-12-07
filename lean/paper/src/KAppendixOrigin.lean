import KAppendixEuler
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The square-root contribution to Appendix K3 at the origin -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace BandCollapse

/-- The bottom part of the autocorrelation of a square-root germ. -/
def originRootOverlap (δ A : ℝ) : ℝ := ∫ x in 0..δ, Real.sqrt x * Real.sqrt (x+A)

private def rootLoss (A x : ℝ) : ℝ :=
  Real.sqrt x * (2*Real.sqrt (x+A)-Real.sqrt x-Real.sqrt (x+2*A))

/-- Rationalizing twice exposes the second difference without
differentiating a singular integrand at x=0. -/
private theorem rootLoss_identity {x A : ℝ} (hx : 0 ≤ x) (ha : 0<A) :
    rootLoss A x = 2*A^2*Real.sqrt x /
      ((Real.sqrt x+Real.sqrt (x+A))*(Real.sqrt (x+A)+Real.sqrt (x+2*A))*
        (Real.sqrt x+Real.sqrt (x+2*A))) := by
  set u := Real.sqrt x
  set v := Real.sqrt (x+A)
  set w := Real.sqrt (x+2*A)
  have u0 : 0≤u := Real.sqrt_nonneg _
  have vp : 0<v := Real.sqrt_pos.mpr (by linarith)
  have wp : 0<w := Real.sqrt_pos.mpr (by linarith)
  have U : u^2=x := Real.sq_sqrt hx
  have V : v^2=x+A := Real.sq_sqrt (by linarith)
  have W : w^2=x+2*A := Real.sq_sqrt (by linarith)
  have h1 : (v-u)*(u+v)=A := by nlinarith only [U,V]
  have h2 : (w-v)*(v+w)=A := by nlinarith only [V,W]
  have h3 : (w-u)*(u+w)=2*A := by nlinarith only [U,W]
  have eq : (2*v-u-w)*(u+v)*(v+w)=A*(w-u) := calc
    _ = (v-u)*(u+v)*(v+w)-(w-v)*(v+w)*(u+v) := by ring
    _ = A*(w-u) := by rw [h1,h2]; ring
  change u*(2*v-u-w)=_
  apply (eq_div_iff (by positivity : (u+v)*(v+w)*(u+w)≠0)).mpr
  calc _ = u*(((2*v-u-w)*(u+v)*(v+w))*(u+w)) := by ring
       _ = _ := by rw [eq,mul_assoc A,h3]; ring

private theorem rootLoss_lower {x A : ℝ} (ha : 0<A) (hax : A≤x) :
    (A^2/32)*x⁻¹ ≤ rootLoss A x := by
  have xp : 0 < x := ha.trans_le hax
  have rp : 0 < Real.sqrt x := Real.sqrt_pos.mpr xp
  have u := Real.sq_sqrt xp.le
  have w : Real.sqrt (x+2*A) ≤ 2*Real.sqrt x :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [u,hax,xp]⟩
  have v : Real.sqrt (x+A) ≤ 2*Real.sqrt x := (Real.sqrt_le_sqrt (by linarith)).trans w
  have wp : 0 < Real.sqrt (x+2*A) := Real.sqrt_pos.mpr (by linarith)
  have vp : 0 < Real.sqrt (x+A) := Real.sqrt_pos.mpr (by linarith)
  let D := (Real.sqrt x+Real.sqrt (x+A))*(Real.sqrt (x+A)+Real.sqrt (x+2*A))*(Real.sqrt x+Real.sqrt (x+2*A))
  have dp : 0<D := by dsimp [D]; positivity
  have dcap : D ≤ 64*(Real.sqrt x)*x := calc
    D ≤ (4*Real.sqrt x)*(4*Real.sqrt x)*(4*Real.sqrt x) := by
      dsimp [D]
      gcongr <;> linarith
    _ = _ := by nlinarith only [congrArg (· * Real.sqrt x) u]
  rw [rootLoss_identity xp.le ha]
  change _ ≤ 2*A^2*Real.sqrt x/D
  rw [←div_eq_mul_inv,div_div,(div_le_div_iff₀ (by positivity : 0<32*x) dp)]
  nlinarith only [mul_le_mul_of_nonneg_left dcap (sq_nonneg A)]

/-- The second difference on the positive side is at least a logarithm
times A² in magnitude for every 0<A≤δ. -/
theorem originRootOverlap_log_lower {A δ : ℝ} (ha : 0<A) (had : A≤δ) :
    (A^2/32)*Real.log (δ/A) ≤ 2*originRootOverlap δ A-originRootOverlap δ 0-originRootOverlap δ (2*A) := by
  have cont (a : ℝ) : Continuous (fun x : ℝ => Real.sqrt x*Real.sqrt (x+a)) := by fun_prop
  have loss : Continuous (rootLoss A) := by unfold rootLoss; fun_prop
  have ratio : IntervalIntegrable (fun x : ℝ => (A^2/32)*x⁻¹) volume A δ := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply continuousOn_id.inv₀
    intro x hx
    rw [uIcc_of_le had] at hx
    exact (ha.trans_le hx.1).ne'
  have lower := intervalIntegral.integral_mono_on had ratio (loss.intervalIntegrable A δ)
    (fun x hx => rootLoss_lower ha hx.1)
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha (ha.trans_le had)] at lower
  have widen : (∫ x in A..δ, rootLoss A x) ≤ ∫ x in 0..δ, rootLoss A x := by
    apply intervalIntegral.integral_mono_interval ha.le had le_rfl _ (loss.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [rootLoss_identity hx.1.le ha]
    positivity
  apply (lower.trans widen).trans_eq
  let g (a x : ℝ) := Real.sqrt x * Real.sqrt (x+a)
  have int (a : ℝ) : IntervalIntegrable (g a) volume 0 δ := (cont a).intervalIntegrable _ _
  have td : IntervalIntegrable (fun x => 2*g A x) volume 0 δ := (int A).const_mul 2
  calc
    (∫ x in 0..δ, rootLoss A x) =
        ∫ x in 0..δ, ((2*g A x-g 0 x)-g (2*A) x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [rootLoss,g]
      rw [add_zero]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (td.sub (int 0)) (int (2*A)),
        intervalIntegral.integral_sub td (int 0),intervalIntegral.integral_const_mul]
      rfl

/-- The normalized right second difference grows without bound. -/
theorem tendsto_originRootOverlap_loss {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun A => (2*originRootOverlap δ A-originRootOverlap δ 0-originRootOverlap δ (2*A))/A^2)
      (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have small := Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log δ-32*M)
  filter_upwards [small,self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with A low pos below
  have ha : 0<A := pos
  have had : A<δ := below
  have bound := originRootOverlap_log_lower ha had.le
  rw [Real.log_div hd.ne' ha.ne'] at bound
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  have h : M ≤ (Real.log δ-Real.log A)/32 := by linarith only [low]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg A),bound]

/-- Every scalar function that is twice continuously differentiable on
a right interval has quadratically bounded forward second differences. -/
theorem right_second_difference_le_of_contDiffOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (smooth : ContDiffOn ℝ 2 f (Icc 0 b)) :
    ∃ K : ℝ, ∀ A, 0 < A → 2*A ≤ b → (2*f A-f 0-f (2*A))/A^2 ≤ K := by
  obtain ⟨C,bound⟩ := exists_taylor_mean_remainder_bound (n:=1) hb.le smooth
  refine ⟨6*C,fun A ha hh => ?_⟩
  have h1 := bound A ⟨ha.le,by linarith⟩
  have h2 := bound (2*A) ⟨by linarith,hh⟩
  rw [taylorWithinEval_succ f 0] at h1 h2
  simp only [taylor_within_zero_eval, Nat.cast_zero,zero_add,Nat.factorial_zero,
    one_mul,sub_zero,pow_one,smul_eq_mul,Real.norm_eq_abs] at h1 h2
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  nlinarith only [(abs_le.mp h1).2,(abs_le.mp h2).1]

/-- The square-root contribution itself cannot have C² regularity on
any right interval at zero, however small that interval is. -/
theorem not_contDiffOn_originRootOverlap {δ b : ℝ} (hd : 0<δ) (hb : 0<b) :
    ¬ ContDiffOn ℝ 2 (originRootOverlap δ) (Icc 0 b) := by
  intro sm
  obtain ⟨C,bound⟩ := right_second_difference_le_of_contDiffOn hb sm
  have large := (tendsto_originRootOverlap_loss hd).eventually_gt_atTop C
  have pos : ∀ᶠ A : ℝ in 𝓝[>] 0, 0<A := self_mem_nhdsWithin
  have small : ∀ᶠ A : ℝ in 𝓝[>] 0, A < b/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  obtain ⟨A,grow,hpos,hsm⟩ := (large.and (pos.and small)).exists
  exact (not_lt_of_ge (bound A hpos (by linarith))) grow


/-- Real part of the small-x piece of the integral in
`I1_eq_integral_weightedLplus`, before any differentiation. -/
def originI1Part (g : ℝ → ℂ) (δ A : ℝ) : ℝ :=
  ∫ x in 0..δ, (starRingEnd ℂ (g x) * g (x+A)).re

theorem originI1Part_eq_root {g : ℝ → ℂ} {δ A a : ℝ} {C : ℂ}
    (hd : 0 ≤ δ) (ha : 0 ≤ A) (cutoff : δ+A<a) (germ : ∀ x<a, g x=C*(Real.sqrt x:ℂ)) :
    originI1Part g δ A = Complex.normSq C * originRootOverlap δ A := by
  unfold originI1Part originRootOverlap
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hd] at hx
  dsimp only
  rw [germ x (by linarith [hx.2]),germ (x+A) (by linarith [hx.2])]
  simp only [map_mul,Complex.conj_ofReal,Complex.normSq_apply,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The lower piece of the genuine I1 autocorrelation is not C² whenever
the square-root coefficient is nonzero. -/
theorem not_contDiffOn_originI1Part {g : ℝ → ℂ} {δ b a : ℝ} {C : ℂ}
    (hd : 0 < δ) (hb : 0<b) (cutoff : δ+b<a) (hC : C≠0)
    (germ : ∀ x<a, g x=C*(Real.sqrt x:ℂ)) :
    ¬ ContDiffOn ℝ 2 (originI1Part g δ) (Icc 0 b) := by
  intro sm
  have nz : Complex.normSq C ≠ 0 := (Complex.normSq_pos.mpr hC).ne'
  apply not_contDiffOn_originRootOverlap hd hb
  apply ((contDiffOn_const (c:=(Complex.normSq C)⁻¹)).mul sm).congr
  intro A hA
  rw [originI1Part_eq_root hd.le hA.1 (by linarith [hA.2]) germ]
  field_simp

end BandCollapse
