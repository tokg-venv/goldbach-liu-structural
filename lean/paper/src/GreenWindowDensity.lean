import WeightedGreenWindow

/-! # Smooth vectors in the Dirichlet interval space -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

/-- Smooth compactly supported functions are dense among L² classes of
a finite measure carried by an open interval. -/
private def smoothIntervalClasses (μ : Measure ℝ) (a b : ℝ) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∃ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
    (∀ x, x ∉ Set.Icc a b → w x = 0) ∧ ⇑v =ᵐ[μ] w}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,fun _ _ => rfl,Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro v z ⟨f,hf,hfc,hfs,he⟩ ⟨g,hg,hgc,hgs,hj⟩
    refine ⟨f+g,hf.add hg,hfc.add hgc,fun x hx => by simp [hfs x hx,hgs x hx],?_⟩
    filter_upwards [Lp.coeFn_add v z,he,hj] with x h h1 h2
    simpa [h1,h2] using h
  smul_mem' := by
    rintro c v ⟨f,hf,hfc,hfs,he⟩
    refine ⟨c • f,contDiff_const.smul hf,hfc.smul_left,fun x hx => by simp [hfs x hx],?_⟩
    filter_upwards [Lp.coeFn_smul c v,he] with x h h1
    simpa [h1] using h

private theorem smoothIntervalClasses_dense {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b) :
    Dense ((smoothIntervalClasses μ a b : Submodule ℝ (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ)) := by
  intro v
  rw [← Submodule.topologicalClosure_coe]
  change v ∈ (smoothIntervalClasses μ a b).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).2
  intro z hz
  have he : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b → z x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp z).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro w hw hc hs
    have hm : MemLp w 2 μ := hw.continuous.memLp_of_hasCompactSupport hc
    have H := ((smoothIntervalClasses μ a b).mem_orthogonal z).1 hz (hm.toLp _)
      (show hm.toLp _ ∈ smoothIntervalClasses μ a b from ⟨w,hw,hc,fun x hx => by
        by_contra hn; exact hx ((hs (subset_tsupport w hn)).imp le_of_lt le_of_lt),hm.coeFn_toLp⟩)
    rw [L2.inner_def] at H
    rw [← H]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with u hu
    simp [RCLike.inner_apply,hu,mul_comm]
  have hzero : z = 0 := Lp.ext (by
    filter_upwards [he,hμ,Lp.coeFn_zero ℝ 2 μ] with u hu hm h0; rw [h0]; exact hu hm)
  simp [hzero]

/-- A dense linear test space stays dense inside a homogeneous scalar
constraint. The correction subtracts a scalar multiple of a single test
vector on which the constraint is nonzero. -/
theorem dense_linear_tests_in_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (D : Dense (S : Set E)) (L : E →L[ℝ] ℝ) :
    Dense {v : L.ker | (v:E) ∈ S} := by
  intro v
  rw [closure_subtype]
  by_cases hz : ∀ a ∈ S, L a = 0
  · apply closure_mono (s := (S:Set E)) _ (D (v:E))
    intro a ha
    exact ⟨⟨a,hz a ha⟩,ha,rfl⟩
  push Not at hz
  obtain ⟨z,hz,hL⟩ := hz
  let P := fun x : E => x-(L x / L z) • z
  have hc : Continuous P := continuous_id.sub ((L.continuous.div_const _).smul continuous_const)
  have hfix : P v = v := by have hv : L v = 0 := v.2; simp [P,hv]
  rw [← hfix]
  apply closure_mono _ (mem_closure_image hc.continuousAt (D (v:E)))
  rintro _ ⟨x,hx,rfl⟩
  have hLP : L (P x) = 0 := by simp [P,hL]
  exact ⟨⟨P x,hLP⟩,S.sub_mem hx (S.smul_mem _ hz),rfl⟩

private theorem smoothWeightedWindow {N α β a b : ℝ} (hN : 0 < N) (ha : 0 < a)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : ∀ x, x ∉ Set.Icc a b → w x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => w x / rieszIntervalWeight N α β a x) := by
  let W := fun x : ℝ => (N*x)^(2*α)*x^3/(1+(N*x)^(-2*(β-α)))
  have he : (fun x => w x/rieszIntervalWeight N α β a x) = fun x => w x/W x := by
    funext x
    by_cases h : a ≤ x
    · simp [W,rieszIntervalWeight,max_eq_right h]
    simp [hs x (fun hx => h hx.1)]
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => N*y) x := contDiffAt_const.mul contDiffAt_id
    have hr (s : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => (N*y)^s) x :=
      hc.rpow_const_of_ne (mul_pos hN hx).ne'
    have hw' : ContDiffAt ℝ (⊤ : ℕ∞) W x := ((hr _).mul (contDiffAt_id.pow 3)).div
      (contDiffAt_const.add (hr _)) (by change 1 + (N*x)^(-2*(β-α)) ≠ 0; positivity)
    apply hw.contDiffAt.div hw'
    dsimp only [W]; positivity
  have hz : (fun y => w y/W y) =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds ((le_of_not_gt hx).trans_lt ha)] with y hy
    simp [hs y (fun h => hy.not_ge h.1)]
  exact contDiffAt_const.congr_of_eventuallyEq hz

/-- The Green primitive of a smooth derivative-coordinate representative
is a smooth physical window on the same interval. -/
private theorem smooth_of_coordinate {N α β a b : ℝ} (hN : 0 < N) (ha : 0 < a) :
    let W := rieszIntervalWeight N α β a
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hN ha α β) (rieszIntervalWeight_pos hN ha α β) a b
    ∀ v : dirichletEnergySpace μ, (v : Lp ℝ 2 μ) ∈ smoothIntervalClasses μ a b →
      ContDiff ℝ (⊤ : ℕ∞) (greenWindow μ v) ∧ ∀ x, x ∉ Set.Icc a b → greenWindow μ v x = 0 := by
  let W := rieszIntervalWeight N α β a
  let μ := dirichletMeasure W a b
  have hW := rieszIntervalWeight_continuous hN ha α β
  have hp := rieszIntervalWeight_pos hN ha α β
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW hp a b
  dsimp only
  intro v hs
  obtain ⟨w,hw,hc,hws,hv⟩ := hs
  let F := fun x => ∫ y in Set.Iic x, (v : Lp ℝ 2 μ) y ∂μ
  let d := fun x => w x/W x
  have hds : ContDiff ℝ (⊤ : ℕ∞) d := smoothWeightedWindow hN ha hw hws
  have hd : Integrable d := hds.continuous.integrable_of_hasCompactSupport (hc.mul_right (f' := fun x => (W x)⁻¹))
  have hF (x : ℝ) : F x = ∫ y in Set.Iic x, d y := by
    unfold F; rw [integral_congr_ae (ae_restrict_of_ae hv)]
    exact dirichletMeasure_setIntegral hW hp hws _ measurableSet_Iic
  have he (x : ℝ) : F x = (∫ y in (0:ℝ)..x, d y) + F 0 := by
    rw [hF,hF,← intervalIntegral.integral_Iic_sub_Iic hd.integrableOn hd.integrableOn]; ring
  have hderiv (x : ℝ) : HasDerivAt F (d x) x := by
    rw [funext he]
    simpa using (intervalIntegral.integral_hasDerivAt_right (hds.continuous.intervalIntegrable _ _)
      hds.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hds.continuous.continuousAt).add_const (F 0)
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hderiv x).differentiableAt, (funext (fun x => (hderiv x).deriv)) ▸ hds⟩
  have hm : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b := ae_mem_dirichletInterval hW a b
  have hzero : ∫ y, (v : Lp ℝ 2 μ) y ∂μ = 0 := by
    have h : inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1:ℝ)) (v : Lp ℝ 2 μ) = 0 := v.2
    rwa [L2.inner_indicatorConstLp_one,setIntegral_univ] at h
  have out (x : ℝ) (hx : x ∉ Set.Icc a b) : F x = 0 := by
    by_cases h : x < a
    · have hn : μ (Set.Iic x) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hm] with y hy using (h.trans hy.1).not_ge
      simp [F,Measure.restrict_eq_zero.mpr hn]
    have hb : b < x := lt_of_not_ge (fun hb => hx ⟨le_of_not_gt h,hb⟩)
    have hh : ∀ᵐ y ∂μ, y ∈ Set.Iic x := hm.mono (fun y hy => (hy.2.trans hb).le)
    simpa [F,Measure.restrict_eq_self_of_ae_mem hh] using hzero
  refine ⟨?_,fun x hx => by change Real.sqrt x*F x=0; rw [out x hx,mul_zero]⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · exact (contDiffAt_id.sqrt hx.ne').mul hFs.contDiffAt
  have he' : greenWindow μ v =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds ((le_of_not_gt hx).trans_lt ha)] with y hy
    change Real.sqrt y*F y=0; rw [out y (fun h => hy.not_ge h.1),mul_zero]
  exact contDiffAt_const.congr_of_eventuallyEq he'

private def smoothPhysicalCore (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    Submodule ℝ (dirichletEnergySpace μ) where
  carrier := {v | ContDiff ℝ (⊤ : ℕ∞) (greenWindow μ v) ∧
    ∀ x, x ∉ Set.Icc a b → greenWindow μ v x = 0}
  zero_mem' := by
    have h : greenWindow μ 0 = 0 := by
      funext x; simp only [greenWindow,← greenEvaluation_inner,inner_zero_right,mul_zero,Pi.zero_apply]
    rw [Set.mem_ofPred_eq,h]; exact ⟨contDiff_const,fun _ _ => rfl⟩
  add_mem' := by
    intro v w hv hw
    have h : greenWindow μ (v+w) = greenWindow μ v + greenWindow μ w := by
      funext x; simp only [greenWindow,← greenEvaluation_inner,inner_add_right,Pi.add_apply,mul_add]
    change ContDiff ℝ (⊤ : ℕ∞) _ ∧ _
    rw [h]; exact ⟨hv.1.add hw.1,fun x hx => by simp [hv.2 x hx,hw.2 x hx]⟩
  smul_mem' := by
    intro c v hv
    have h : greenWindow μ (c • v) = c • greenWindow μ v := by
      funext x
      simp only [greenWindow,← greenEvaluation_inner,Pi.smul_apply,smul_eq_mul]
      rw [real_inner_smul_right (greenEvaluation μ x) v c]; ring
    change ContDiff ℝ (⊤ : ℕ∞) _ ∧ _
    rw [h]; exact ⟨contDiff_const.smul hv.1,fun x hx => by simp [hv.2 x hx]⟩

private theorem smoothPhysicalCore_dense {N α β a b : ℝ} (hN : 0 < N) (ha : 0 < a) :
    let W := rieszIntervalWeight N α β a
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hN ha α β) (rieszIntervalWeight_pos hN ha α β) a b
    Dense ((smoothPhysicalCore μ a b) : Set (dirichletEnergySpace μ)) := by
  let W := rieszIntervalWeight N α β a
  let μ := dirichletMeasure W a b
  have hW := rieszIntervalWeight_continuous hN ha α β
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW (rieszIntervalWeight_pos hN ha α β) a b
  let L := innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1:ℝ))
  have hd := dense_linear_tests_in_kernel (smoothIntervalClasses μ a b)
    (smoothIntervalClasses_dense (ae_mem_dirichletInterval hW a b)) L
  exact hd.mono (fun v hv => smooth_of_coordinate hN ha v hv)

/-- Smooth physical windows are dense in the completed two-line energy
space on each fixed compact positive support interval. -/
theorem dense_smooth_energy_windows {N α β a b : ℝ} (hN : 0 < N) (ha : 0 < a) :
    let W := rieszIntervalWeight N α β a
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hN ha α β)
      (rieszIntervalWeight_pos hN ha α β) a b
    Dense {v : dirichletEnergySpace μ | ContDiff ℝ (⊤ : ℕ∞) (greenWindow μ v) ∧
      ∀ x, x ∉ Set.Icc a b → greenWindow μ v x = 0} :=
  smoothPhysicalCore_dense hN ha

private theorem smooth_core_supremum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (hS : Dense (S : Set E)) (a b : E) :
    sSup {q : ℝ | ∃ x : E, x ∈ S ∧ inner ℝ b x = 0 ∧ ‖x‖ ≤ 1 ∧ q = (inner ℝ a x)^2} =
      ‖a‖^2-(inner ℝ a b)^2/‖b‖^2 := by
  let U := {q : ℝ | ∃ x : E, x ∈ S ∧ inner ℝ b x = 0 ∧ ‖x‖ ≤ 1 ∧ q = (inner ℝ a x)^2}
  have hG := isGreatest_orthogonal_functional_sq a b
  have hne : U.Nonempty := ⟨0,0,S.zero_mem,by simp,by simp,by simp⟩
  have hu (q : ℝ) (hq : q ∈ U) : q ≤ ‖a‖^2-(inner ℝ a b)^2/‖b‖^2 := by
    rcases hq with ⟨x,_,hz,hn,he⟩; exact hG.2 ⟨x,hz,hn,he⟩
  have hb : BddAbove U := ⟨_,fun q hq => hu q hq⟩
  apply le_antisymm (csSup_le hne (fun q hq => hu q hq))
  rcases hG.1 with ⟨w,hw,hn,he⟩
  let L := innerSL ℝ b
  let R := fun x : L.ker => (max 1 ‖(x:E)‖)⁻¹ • (x:E)
  have hpos (x : L.ker) : 0 < max 1 ‖(x:E)‖ := zero_lt_one.trans_le (le_max_left ..)
  have hcont : Continuous R := ((continuous_const.max continuous_subtype_val.norm).inv₀
    (fun x => (hpos x).ne')).smul continuous_subtype_val
  let F := fun x : L.ker => (inner ℝ a (R x))^2
  have hc : Continuous F := (continuous_const.inner hcont).pow 2
  let w' : L.ker := ⟨w,hw⟩
  have hr : R w' = w := by simp [R,w',max_eq_left hn]
  have hm := mem_closure_image (f := F) hc.continuousAt ((dense_linear_tests_in_kernel S hS L) w')
  have hle : closure (F '' {v : L.ker | (v:E) ∈ S}) ⊆ Set.Iic (sSup U) := by
    apply closure_minimal _ isClosed_Iic
    rintro _ ⟨x,hx,rfl⟩
    apply le_csSup hb
    refine ⟨R x,S.smul_mem _ hx,?_,?_,rfl⟩
    · change inner ℝ b ((max 1 ‖(x:E)‖)⁻¹ • (x:E)) = 0
      rw [real_inner_smul_right,show inner ℝ b (x:E) = 0 from x.2,mul_zero]
    · rw [show ‖R x‖ = (max 1 ‖(x:E)‖)⁻¹ * ‖(x:E)‖ by
        dsimp only [R]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos x))]]
      rw [← div_eq_inv_mul]; exact (div_le_one (hpos x)).mpr (le_max_right ..)
  have h := hle hm
  change (inner ℝ a (R w'))^2 ≤ sSup U at h
  rwa [hr,← he] at h

theorem greenWindow_injective {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < x) :
    Function.Injective (greenWindow μ) := by
  intro v w he
  let V := (v : Lp ℝ 2 μ)
  let W := (w : Lp ℝ 2 μ)
  have int (f : Lp ℝ 2 μ) : Integrable (⇑f) μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num)))
  have whole (z : dirichletEnergySpace μ) : (∫ x, (z : Lp ℝ 2 μ) x ∂μ) = 0 := by
    have h : inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1:ℝ)) (z : Lp ℝ 2 μ) = 0 := z.2
    rwa [L2.inner_indicatorConstLp_one,setIntegral_univ] at h
  have hh (x : ℝ) : (∫ u in Set.Iic x, V u ∂μ) = ∫ u in Set.Iic x, W u ∂μ := by
    by_cases hx : 0 < x
    · exact mul_left_cancel₀ (Real.sqrt_pos.mpr hx).ne' (congrFun he x)
    have hz : μ (Set.Iic x) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hμ.mono (fun y hy => ((le_of_not_gt hx).trans_lt hy).not_ge))
    simp [Measure.restrict_eq_zero.mpr hz]
  apply Subtype.ext
  apply Lp.ext
  apply Lp.ae_eq_of_forall_setIntegral_eq V W (by norm_num) (by norm_num)
    (fun _ _ _ => (int V).integrableOn) (fun _ _ _ => (int W).integrableOn)
  intro S hS _
  refine MeasurableSpace.induction_on_inter (C := fun s _ => (∫ u in s, V u ∂μ) = ∫ u in s, W u ∂μ)
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic (by simp) ?_ ?_ ?_ S hS
  · rintro _ ⟨x,rfl⟩; exact hh x
  · intro s hs h
    rw [setIntegral_compl hs (int V),setIntegral_compl hs (int W),h,whole v,whole w]
  · intro s hdis hm h
    rw [integral_iUnion hm hdis (int V).integrableOn,integral_iUnion hm hdis (int W).integrableOn]
    exact tsum_congr h

/-- Smooth-window constrained supremum in physical coordinates. The unit
energy constraint is 2π times the squared two-line norm. The model functional
vanishes, as in the one-constraint Green optimization. -/
theorem smooth_window_green_supremum {N α β a b : ℝ} (hN : 0 < N) (ha : 0 < a)
    (N₀ M Lp Lm K : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    let W := rieszIntervalWeight N α β a
    let μ := dirichletMeasure W a b
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hN ha α β) (rieszIntervalWeight_pos hN ha α β) a b
    let A := arithmeticGreenLoad μ N₀ M Lp Lm f
    let B := modelGreenLoad μ N₀ K f
    sSup {q : ℝ | ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ u, u ∉ Set.Icc a b → g u = 0) ∧
      modelSum N₀ K (fun k => Jfun f g k) = 0 ∧ 2*Real.pi*rieszWindowEnergy N α β g ≤ 1 ∧
      q = (lambdaSum N₀ M Lp Lm f g - modelSum N₀ K (fun k => Jfun f g k))^2} =
        ‖A‖^2 - (inner ℝ A B)^2/‖B‖^2 := by
  let W := rieszIntervalWeight N α β a
  let μ := dirichletMeasure W a b
  have hW := rieszIntervalWeight_continuous hN ha α β
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW (rieszIntervalWeight_pos hN ha α β) a b
  let S := smoothPhysicalCore μ a b
  let A := arithmeticGreenLoad μ N₀ M Lp Lm f
  let B := modelGreenLoad μ N₀ K f
  have hB (v : dirichletEnergySpace μ) : inner ℝ B v = modelSum N₀ K (fun k => Jfun f (greenWindow μ v) k) :=
    modelGreenLoad_inner μ _ _ hf hfs v
  have hA (v : dirichletEnergySpace μ) : inner ℝ A v = lambdaSum N₀ M Lp Lm f (greenWindow μ v) :=
    arithmeticGreenLoad_inner ..
  have hm : ∀ᵐ x ∂μ, 0 < x := (ae_mem_dirichletInterval hW a b).mono (fun x hx => ha.trans hx.1)
  have hn (v : dirichletEnergySpace μ) {g : ℝ → ℝ} (he : greenWindow μ v = g)
      (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hs : ∀ u, u ∉ Set.Icc a b → g u = 0) :
      ‖v‖ ≤ 1 ↔ 2*Real.pi*rieszWindowEnergy N α β g ≤ 1 := by
    obtain ⟨z,hz,hz'⟩ := exists_riesz_green_coordinate (α := α) (β := β) hN ha hg hs
    have eq : v=z := greenWindow_injective hm (he.trans hz.symm)
    rw [← hz',← mul_assoc,show 2*Real.pi*(1/(2*Real.pi))=1 by field_simp,one_mul,← eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg v]
  dsimp only
  rw [← smooth_core_supremum S (smoothPhysicalCore_dense hN ha) A B]
  congr 1
  ext q
  constructor
  · rintro ⟨g,hg,hs,h0,hE,hq⟩
    obtain ⟨v,hv,_⟩ := exists_riesz_green_coordinate (α := α) (β := β) hN ha hg hs
    refine ⟨v,?_,?_,(hn v hv hg hs).2 hE,?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞) (greenWindow μ v) ∧ _
      rw [hv]; exact ⟨hg,hs⟩
    · rwa [hB,hv]
    · rwa [hA,hv,← sub_zero (lambdaSum _ _ _ _ _ _),← h0]
  · rintro ⟨v,hv,hz,h1,hq⟩
    obtain ⟨hg,hs⟩ := hv
    refine ⟨greenWindow μ v,hg,hs,?_,(hn v rfl hg hs).1 h1,?_⟩
    · rwa [← hB]
    · rwa [← hB,hz,sub_zero,← hA]

/-- The Green supremum for the actual continued contour matrix elements on
smooth separated windows. The second window runs through the unit derivative
energy ball subject to the vanishing model moment. -/
theorem smooth_residual_matrix_supremum {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ} {f : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) :
    let hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    let hgpos := ha.trans (hfa.trans_lt hsep)
    let μ := dirichletMeasure (rieszIntervalWeight N α β ag) ag bg
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn hgpos α β) (rieszIntervalWeight_pos hn hgpos α β) ag bg
    let K := ⌈bf+bg⌉₊-1
    let A := arithmeticGreenLoad μ N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f
    let B := modelGreenLoad μ N K f
    let trace := fun (g : ℝ → ℝ) =>
      let p := fun y => (rieszAngularProfile N α β g y : ℂ)
      ((fun t => UH p (onLine α t)),(fun t => UH p (onLine β t)))
    sSup {q : ℝ | ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ u, u ∉ Set.Icc ag bg → g u = 0) ∧
      modelSum N K (fun k => Jfun f g k) = 0 ∧ 2*Real.pi*rieszWindowEnergy N α β g ≤ 1 ∧
      q = ‖contourMatrix (kernel N (KNc N)) α β (trace f) (trace g)‖^2} =
        ‖A‖^2-(inner ℝ A B)^2/‖B‖^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hgc := ha.trans (hfa.trans_lt hsep)
  have hfc : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc hsf
  dsimp only
  rw [← smooth_window_green_supremum (α := α) (β := β) (b := bg) hn hgc N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1)
    (⌈bf+bg⌉₊-1) (⌈bf+bg⌉₊-1) hf.continuous hfc]
  congr 1
  ext q
  constructor <;> rintro ⟨g,hg,hs,h0,hE,hq⟩ <;> refine ⟨g,hg,hs,h0,hE,?_⟩
  · simpa only [riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab ha hfa hsep hgb hf hg hsf hs,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] using hq
  · simpa only [riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab ha hfa hsep hgb hf hg hsf hs,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] using hq

end BandCollapse
