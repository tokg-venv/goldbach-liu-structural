import GreenWindowLoad
import ContourHilbertOperator

/-! # Physical Dirichlet energy and the reciprocal-weight measure -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace BandCollapse

private def intervalDensity (W : ℝ → ℝ) (a b : ℝ) (x : ℝ) : ℝ :=
  (Set.Icc a b).indicator (fun y => (W y)⁻¹) x

/-- Reciprocal-weight measure, extended by zero off the interval. -/
def dirichletMeasure (W : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (intervalDensity W a b x))

private theorem intervalDensity_measurable {W : ℝ → ℝ} (hW : Continuous W) (a b : ℝ) :
    Measurable (intervalDensity W a b) := hW.measurable.inv.indicator measurableSet_Icc

private theorem intervalDensity_nonneg {W : ℝ → ℝ} (hp : ∀ x, 0 < W x) (a b x : ℝ) :
    0 ≤ intervalDensity W a b x :=
  Set.indicator_nonneg (fun y _ => (inv_pos.mpr (hp y)).le) _

theorem dirichletMeasure_isFinite {W : ℝ → ℝ} (hW : Continuous W) (hp : ∀ x, 0 < W x) (a b : ℝ) :
    IsFiniteMeasure (dirichletMeasure W a b) := by
  have hi : Integrable (intervalDensity W a b) := (integrable_indicator_iff measurableSet_Icc).mpr
    ((hW.inv₀ (fun y => (hp y).ne')).continuousOn.integrableOn_compact isCompact_Icc)
  constructor
  rw [dirichletMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ((lintegral_ofReal_ne_top_iff_integrable (intervalDensity_measurable hW a b).aestronglyMeasurable
    (ae_of_all _ (intervalDensity_nonneg hp a b))).2 hi).lt_top

instance (W : ℝ → ℝ) (a b : ℝ) : NullSingletonClass (dirichletMeasure W a b) := by
  unfold dirichletMeasure; infer_instance

/-- Derivative-coordinate representation for a primitive whose real
slope has finite weighted energy and zero mean. The representative may
have jumps at interpolation nodes. -/
theorem exists_weighted_slope_window {W ψ q : ℝ → ℝ} {a b : ℝ}
    (hW : Continuous W) (hp : ∀ x, 0 < W x)
    (hout : ∀ x, x ∉ Set.Icc a b → q x = 0)
    (hD : MemLp (fun x => W x*q x) 2 (dirichletMeasure W a b))
    (hprim : ∀ x, (∫ y in Set.Iic x, q y) = ψ x) (hzero : (∫ y, q y) = 0) :
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite hW hp a b
    ∃ v : dirichletEnergySpace μ, (∀ x, greenWindow μ v x = Real.sqrt x * ψ x) ∧
      ‖v‖^2 = ∫ x, W x * (q x)^2 := by
  let μ := dirichletMeasure W a b
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW hp a b
  let d := fun x => W x*q x
  let V := hD.toLp d
  have hV : ⇑V =ᵐ[μ] d := hD.coeFn_toLp
  have hval (x : ℝ) : intervalDensity W a b x*d x = q x := by
    by_cases h : x ∈ Set.Icc a b
    · simp [intervalDensity,h,d,(hp x).ne']
    simp [intervalDensity,h,hout x h]
  have int (S : Set ℝ) (hS : MeasurableSet S) (F : ℝ → ℝ) :
      (∫ x in S, F x ∂μ) = ∫ x in S, intervalDensity W a b x * F x := by
    dsimp only [μ,dirichletMeasure]
    have hm : Measurable (fun x => ENNReal.ofReal (intervalDensity W a b x)) :=
      ENNReal.measurable_ofReal.comp (intervalDensity_measurable hW a b)
    rw [restrict_withDensity hS,integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) F]
    simp only [ENNReal.toReal_ofReal (intervalDensity_nonneg hp a b _),smul_eq_mul]
  have setV (S : Set ℝ) (hS : MeasurableSet S) : (∫ x in S, V x ∂μ) = ∫ x in S, q x := by
    rw [integral_congr_ae (ae_restrict_of_ae hV),int S hS d]; simp_rw [hval]
  have hz : (∫ x, V x ∂μ) = 0 := by
    rw [← setIntegral_univ, setV _ MeasurableSet.univ,setIntegral_univ]
    exact hzero
  have hker : V ∈ dirichletEnergySpace μ := by
    change inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1:ℝ)) V = 0
    rwa [L2.inner_indicatorConstLp_one,setIntegral_univ]
  refine ⟨⟨V,hker⟩,?_,?_⟩
  · intro x
    change Real.sqrt x*(∫ y in Set.Iic x, V y ∂μ) = _
    rw [setV _ measurableSet_Iic,hprim]
  · change ‖V‖^2 = _
    rw [← real_inner_self_eq_norm_sq V,L2.inner_def]
    simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial,← pow_two]
    have he : (fun x => (V x)^2) =ᵐ[μ] fun x => (d x)^2 := by
      filter_upwards [hV] with x hx; rw [hx]
    rw [integral_congr_ae he,← setIntegral_univ,int _ MeasurableSet.univ,setIntegral_univ]
    apply integral_congr_ae
    filter_upwards with x
    rw [pow_two,← mul_assoc,hval]; dsimp [d]; ring

/-- Embedding of a smooth compactly supported physical primitive into the
zero-mean derivative space. Its primitive is recovered pointwise and its squared
norm is precisely the integral of W times the squared derivative. -/
theorem exists_weighted_derivative_window {W ψ : ℝ → ℝ} {a b : ℝ}
    (hW : Continuous W) (hp : ∀ x, 0 < W x)
    (hψ : ContDiff ℝ 1 ψ) (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0) :
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite hW hp a b
    ∃ v : dirichletEnergySpace μ, (∀ x, greenWindow μ v x = Real.sqrt x * ψ x) ∧
      ‖v‖^2 = ∫ x, W x * (deriv ψ x)^2 := by
  let μ := dirichletMeasure W a b
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW hp a b
  let d := fun x => W x*deriv ψ x
  have hd : Continuous d := hW.mul (hψ.continuous_deriv le_rfl)
  have hc : HasCompactSupport ψ := HasCompactSupport.intro isCompact_Icc hs
  have hdc : HasCompactSupport d := hc.deriv.mul_left (f := W)
  have hD : MemLp d 2 μ := hd.memLp_of_hasCompactSupport hdc
  have hsupp : tsupport ψ ⊆ Set.Icc a b := closure_minimal (fun x hx => by by_contra h; exact hx (hs x h)) isClosed_Icc
  have hout (x : ℝ) (hx : x ∉ Set.Icc a b) : deriv ψ x = 0 := by
    by_contra hn; exact hx (hsupp (support_deriv_subset hn))
  apply exists_weighted_slope_window hW hp hout hD (hc.integral_Iic_deriv_eq hψ)
  have heq : (∫ x in Set.Iic b, deriv ψ x) = ∫ x, deriv ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x h => hout x (fun he => h he.2))
  rw [← heq,hc.integral_Iic_deriv_eq hψ]
  by_contra hn; exact (window_mem_open_of_ne_zero hψ.continuous hs hn).2.false

/-- The two-line energy weight, extended constantly below the lower
endpoint of the positive interval. -/
def rieszIntervalWeight (N α β a x : ℝ) : ℝ :=
  let u := max a x
  (N*u)^(2*α)*u^3/(1+(N*u)^(-2*(β-α)))

theorem rieszIntervalWeight_pos {N a : ℝ} (hN : 0 < N) (ha : 0 < a) (α β x : ℝ) :
    0 < rieszIntervalWeight N α β a x := by
  unfold rieszIntervalWeight
  have h := ha.trans_le (le_max_left a x)
  positivity

theorem rieszIntervalWeight_continuous {N a : ℝ} (hN : 0 < N) (ha : 0 < a) (α β : ℝ) :
    Continuous (rieszIntervalWeight N α β a) := by
  unfold rieszIntervalWeight
  have h (x : ℝ) : 0 < N*max a x := mul_pos hN (ha.trans_le (le_max_left ..))
  have hc : Continuous (fun x => max a x) := continuous_const.max continuous_id
  have hr (r : ℝ) : Continuous (fun x => (N*max a x)^r) :=
    (continuous_const.mul hc).rpow_const (fun x => Or.inl (h x).ne')
  exact ((hr _).mul (hc.pow 3)).div (continuous_const.add (hr _))
    (fun x => (add_pos zero_lt_one (Real.rpow_pos_of_pos (h x) _)).ne')

private theorem contDiff_physical_primitive {a b : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hs : ∀ u, u ∉ Set.Icc a b → g u = 0) :
    ContDiff ℝ 1 (fun x => g x / Real.sqrt x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · exact (hg.of_le (by norm_cast)).contDiffAt.div (contDiffAt_id.sqrt hx.ne') (Real.sqrt_pos.mpr hx).ne'
  have he : (fun y => g y/Real.sqrt y) =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds ((le_of_not_gt hx).trans_lt ha)] with y hy
    simp [hs y (fun h => hy.not_ge h.1)]
  exact contDiffAt_const.congr_of_eventuallyEq he

/-- Every smooth physical window on a compact positive interval lies in
the completed derivative space for the exact reciprocal Hardy weight. Its
norm agrees with the two-line Dirichlet energy including the 2π factor. -/
theorem exists_riesz_green_coordinate {N α β a b : ℝ} {g : ℝ → ℝ}
    (hN : 0 < N) (ha : 0 < a) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ x, x ∉ Set.Icc a b → g x = 0) :
    let W := rieszIntervalWeight N α β a
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hN ha α β) (rieszIntervalWeight_pos hN ha α β) a b
    ∃ v : dirichletEnergySpace μ, greenWindow μ v = g ∧
      (1/(2*Real.pi))*‖v‖^2 = rieszWindowEnergy N α β g := by
  let ψ := fun x => g x/Real.sqrt x
  let W := rieszIntervalWeight N α β a
  have hW := rieszIntervalWeight_continuous hN ha α β
  have hP := rieszIntervalWeight_pos hN ha α β
  have hψ : ContDiff ℝ 1 ψ := contDiff_physical_primitive ha hg hs
  have hψs (x : ℝ) (hx : x ∉ Set.Icc a b) : ψ x = 0 := by simp [ψ,hs x hx]
  obtain ⟨v,hv,hn⟩ := exists_weighted_derivative_window hW hP hψ hψs
  refine ⟨v,?_,?_⟩
  · funext x
    rw [hv]
    by_cases h : x ∈ Set.Icc a b
    · dsimp only [ψ]; field_simp [(Real.sqrt_pos.mpr (ha.trans_le h.1)).ne']
    simp [hψs x h,hs x h]
  · have ht : tsupport ψ ⊆ Set.Icc a b := closure_minimal (fun x hx => by by_contra h; exact hx (hψs x h)) isClosed_Icc
    have hz (x : ℝ) (hx : x ∉ Set.Icc a b) : deriv ψ x = 0 := by
      by_contra h; exact hx (ht (support_deriv_subset h))
    rw [hn,rieszWindowEnergy]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0:ℝ))
      (μ := volume) (f := fun x => W x*(deriv ψ x)^2) (by
        intro x hx; rw [hz x (fun h => hx (ha.trans_le h.1))]; ring)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change W x*(deriv ψ x)^2 = _*(deriv ψ x)^2
    by_cases hx : x ∈ Set.Icc a b
    · simp [W,rieszIntervalWeight,max_eq_right hx.1]
    rw [hz x hx]; ring

/-- The Green loads give the matrix element of the continued operator for
each smooth admissible window. The derivative vector has the physical
Dirichlet energy and its Green primitive recovers the second window. -/
theorem residual_matrix_green_load {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ} {f g : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    let hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    let ha' : 0 < ag := ha.trans (hfa.trans_lt hsep)
    let μ := dirichletMeasure (rieszIntervalWeight N α β ag) ag bg
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn ha' α β) (rieszIntervalWeight_pos hn ha' α β) ag bg
    let p := fun y => (rieszAngularProfile N α β f y : ℂ)
    let q := fun y => (rieszAngularProfile N α β g y : ℂ)
    let K := ⌈bf+bg⌉₊-1
    ∃ v : dirichletEnergySpace μ, greenWindow μ v = g ∧
      (1/(2*Real.pi))*‖v‖^2 = rieszWindowEnergy N α β g ∧
      contourMatrix (kernel N (KNc N)) α β (fun t => UH p (onLine α t),fun t => UH p (onLine β t))
        (fun t => UH q (onLine α t),fun t => UH q (onLine β t)) =
      ((inner ℝ (arithmeticGreenLoad μ N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f - modelGreenLoad μ N K f) v : ℝ):ℂ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let _ : IsFiniteMeasure (dirichletMeasure (rieszIntervalWeight N α β ag) ag bg) :=
    dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn (ha.trans (hfa.trans_lt hsep)) α β)
      (rieszIntervalWeight_pos hn (ha.trans (hfa.trans_lt hsep)) α β) ag bg
  obtain ⟨v,hv,hsq⟩ := exists_riesz_green_coordinate (α := α) (β := β) hn (ha.trans (hfa.trans_lt hsep)) hg hsg
  refine ⟨v,hv,hsq,?_⟩
  have hfc : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc hsf
  rw [inner_sub_left,arithmeticGreenLoad_inner,modelGreenLoad_inner _ _ _ hf.continuous hfc,hv]
  exact riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab ha hfa hsep hgb hf hg hsf hsg

/-- The reciprocal-weight measure is carried by the open interval, since
point masses at the two endpoints vanish. -/
theorem ae_mem_dirichletInterval {W : ℝ → ℝ} (hW : Continuous W) (a b : ℝ) :
    ∀ᵐ x ∂dirichletMeasure W a b, x ∈ Set.Ioo a b := by
  have hm : Measurable (fun x => ENNReal.ofReal (intervalDensity W a b x)) :=
    ENNReal.measurable_ofReal.comp (intervalDensity_measurable hW a b)
  have hs : ∀ᵐ x ∂dirichletMeasure W a b, x ∈ Set.Icc a b := by
    apply (ae_withDensity_iff hm).2
    filter_upwards with x hx
    by_contra hn
    exact hx (by simp [intervalDensity,hn])
  filter_upwards [hs,(dirichletMeasure W a b).ae_ne a,(dirichletMeasure W a b).ae_ne b] with x h hl hr
  exact ⟨lt_of_le_of_ne h.1 hl.symm,lt_of_le_of_ne h.2 hr⟩

/-- On a window supported inside the interval, integration against the
reciprocal-weight measure divides its integrand by the physical weight. -/
theorem dirichletMeasure_setIntegral {W w : ℝ → ℝ} {a b : ℝ} (hW : Continuous W)
    (hp : ∀ x, 0 < W x) (hs : ∀ x, x ∉ Set.Icc a b → w x = 0) (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ x in S, w x ∂dirichletMeasure W a b) = ∫ x in S, w x / W x := by
  have hm : Measurable (fun x => ENNReal.ofReal (intervalDensity W a b x)) :=
    ENNReal.measurable_ofReal.comp (intervalDensity_measurable hW a b)
  rw [dirichletMeasure,restrict_withDensity hS,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) w]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (intervalDensity_nonneg hp a b x),smul_eq_mul,div_eq_inv_mul]
  by_cases h : x ∈ Set.Icc a b
  · simp [intervalDensity,h]
  simp [hs x h]

/-- Lipschitz primitives of compact support have a derivative-coordinate
vector with the a.e. slope energy. This includes continuous piecewise
linear primitives and allows different one-sided slopes at the knots. -/
theorem exists_lipschitz_derivative_window {W ψ : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hW : Continuous W) (hp : ∀ x, 0 < W x)
    (hψ : LipschitzWith L ψ) (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0) :
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite hW hp a b
    ∃ v : dirichletEnergySpace μ, (∀ x, greenWindow μ v x = Real.sqrt x * ψ x) ∧
      ‖v‖^2 = ∫ x, W x * (deriv ψ x)^2 := by
  let μ := dirichletMeasure W a b
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW hp a b
  have hsup : tsupport ψ ⊆ Set.Icc a b := closure_minimal (fun x hx => by by_contra hn; exact hx (hs x hn)) isClosed_Icc
  have hout (x : ℝ) (hx : x ∉ Set.Icc a b) : deriv ψ x = 0 := by
    by_contra h; exact hx (hsup (support_deriv_subset h))
  have ac (x y : ℝ) : AbsolutelyContinuousOnInterval ψ x y :=
    hψ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hi : Integrable (deriv ψ) := by
    have he : (Set.Icc a b).indicator (deriv ψ) = deriv ψ := by
      funext x; by_cases h : x ∈ Set.Icc a b <;> simp [h,hout]
    rw [← he,integrable_indicator_iff measurableSet_Icc,integrableOn_Icc_iff_integrableOn_Ioc]
    exact (ac a b).intervalIntegrable_deriv.1
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (show ContinuousOn (fun x => ‖W x‖) (Set.Icc a b) from hW.norm.continuousOn)
  have hm : MemLp (fun x => W x*deriv ψ x) 2 μ := by
    apply MemLp.mono_exponent (q := ⊤) _ le_top
    apply memLp_top_of_bound (hW.measurable.mul (measurable_deriv ψ)).aestronglyMeasurable (max C 0 * L)
    filter_upwards with x
    change ‖W x * deriv ψ x‖ ≤ max C 0 * L
    by_cases h : x ∈ Set.Icc a b
    · rw [norm_mul]
      exact mul_le_mul ((hC (Set.mem_image_of_mem _ h)).trans (le_max_left ..))
        (norm_deriv_le_of_lipschitz hψ) (norm_nonneg _) (le_max_right ..)
    simp only [hout x h,mul_zero,norm_zero]; positivity
  have hleft : (∫ y in Set.Iic (a-1), deriv ψ y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx; exact hout x (fun h => by have : x ≤ a-1 := hx; linarith [h.1])
  have prim (x : ℝ) : (∫ y in Set.Iic x, deriv ψ y) = ψ x := by
    have he := intervalIntegral.integral_Iic_sub_Iic (a := a-1) (b := x) hi.integrableOn hi.integrableOn
    rw [hleft,sub_zero,(ac _ _).integral_deriv_eq_sub,hs (a-1) (fun h => by linarith [h.1]),sub_zero] at he
    exact he
  refine exists_weighted_slope_window hW hp hout hm prim ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Iic (b+1))
    (μ := volume) (f := deriv ψ) (fun x h => hout x (fun he => h (by change x ≤ b+1; linarith [he.2]))),
    prim,hs (b+1) (fun h => by linarith [h.2])]

end BandCollapse
