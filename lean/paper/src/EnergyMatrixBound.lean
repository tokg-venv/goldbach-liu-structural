import GreenWindowDensity
import HardyWindowNorm

/-! # The residual matrix bound on the completed Dirichlet window spaces -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

private theorem greenWindow_point_inner {μ : Measure ℝ} [IsFiniteMeasure μ] (u : ℝ) (v : dirichletEnergySpace μ) :
    inner ℝ (windowEvaluation μ u) v = greenWindow μ v u := by
  change inner ℝ (Real.sqrt u • greenEvaluation μ u) v = _
  rw [real_inner_smul_left (greenEvaluation μ u) v _,greenEvaluation_inner,greenWindow]

theorem greenWindow_continuous {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (v : dirichletEnergySpace μ) : Continuous (greenWindow μ v) := by
  simp_rw [← funext (fun u => greenWindow_point_inner u v)]
  exact (Real.continuous_sqrt.smul (continuous_greenEvaluation μ)).inner continuous_const

theorem greenWindow_supported {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b)
    (v : dirichletEnergySpace μ) (u : ℝ) (hu : u ∉ Set.Icc a b) : greenWindow μ v u = 0 := by
  unfold greenWindow
  by_cases h : u < a
  · have hn : μ (Set.Iic u) = 0 := measure_eq_zero_iff_ae_notMem.mpr (hμ.mono fun x hx => (h.trans hx.1).not_ge)
    simp [Measure.restrict_eq_zero.mpr hn]
  have hb : b < u := lt_of_not_ge (fun hb => hu ⟨le_of_not_gt h,hb⟩)
  have hh : ∀ᵐ x ∂μ, x ∈ Set.Iic u := hμ.mono fun x hx => (hx.2.trans hb).le
  have hz : inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1:ℝ)) (v : Lp ℝ 2 μ) = 0 := v.2
  rw [L2.inner_indicatorConstLp_one,setIntegral_univ] at hz
  rw [Measure.restrict_eq_self_of_ae_mem hh,hz,mul_zero]

private theorem continuous_model_first {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b) (N K : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun v : dirichletEnergySpace μ => modelSum N K (fun k => Jfun (greenWindow μ v) g k)) := by
  let _ : CompleteSpace (dirichletEnergySpace μ) := by
    unfold dirichletEnergySpace; exact ContinuousLinearMap.isClosed_ker _ |>.completeSpace_coe
  have he : Continuous (windowEvaluation μ) := Real.continuous_sqrt.smul (continuous_greenEvaluation μ)
  let d := fun (k u : ℝ) => g (u+k)-g (k-u)
  let R := fun (k : ℝ) => ∫ u in Set.Icc a b, d k u • windowEvaluation μ u
  have rep (k : ℝ) (v : dirichletEnergySpace μ) : Jfun (greenWindow μ v) g k = inner ℝ v (R k) := by
    have h : IntegrableOn (fun u => d k u • windowEvaluation μ u) (Set.Icc a b) :=
      (((hg.comp (continuous_id.add continuous_const)).sub (hg.comp (continuous_const.sub continuous_id))).smul he).continuousOn.integrableOn_compact isCompact_Icc
    unfold Jfun
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)
      (fun u hu => by rw [greenWindow_supported hμ v u hu,zero_mul])]
    dsimp only [R]
    rw [← integral_inner h]
    apply integral_congr_ae
    filter_upwards with u
    rw [real_inner_smul_right v (windowEvaluation μ u) _,real_inner_comm (windowEvaluation μ u) v,greenWindow_point_inner,mul_comm]
  unfold modelSum
  simp_rw [rep]
  fun_prop

private theorem continuous_arith_first {μ : Measure ℝ} [IsFiniteMeasure μ] (N M Lp Lm : ℕ) (g : ℝ → ℝ) :
    Continuous (fun v : dirichletEnergySpace μ => lambdaSum N M Lp Lm (greenWindow μ v) g) := by
  unfold lambdaSum
  simp_rw [← greenWindow_point_inner]
  fun_prop

private theorem continuous_physical_second {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (N M Lp Lm K : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun w : dirichletEnergySpace μ => lambdaSum N M Lp Lm f (greenWindow μ w) -
      modelSum N K (fun k => Jfun f (greenWindow μ w) k)) := by
  simp_rw [← arithmeticGreenLoad_inner μ,← modelGreenLoad_inner μ N K hf hs]
  exact (continuous_const.inner continuous_id).sub (continuous_const.inner continuous_id)

private theorem smooth_energy_norm {N α β a b : ℝ} (hN : 0 < N) (ha : 0 < a) :
    let μ := dirichletMeasure (rieszIntervalWeight N α β a) a b
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hN ha α β) (rieszIntervalWeight_pos hN ha α β) a b
    ∀ v : dirichletEnergySpace μ, ContDiff ℝ (⊤ : ℕ∞) (greenWindow μ v) →
      (∀ x, x ∉ Set.Icc a b → greenWindow μ v x = 0) →
      2*Real.pi*rieszWindowEnergy N α β (greenWindow μ v) = ‖v‖^2 := by
  have hW := rieszIntervalWeight_continuous hN ha α β
  let μ := dirichletMeasure (rieszIntervalWeight N α β a) a b
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hW (rieszIntervalWeight_pos hN ha α β) a b
  dsimp only
  intro v hs hb
  obtain ⟨z,hz,hz'⟩ := exists_riesz_green_coordinate (α := α) (β := β) hN ha hs hb
  have hm : ∀ᵐ x ∂μ, 0 < x := (ae_mem_dirichletInterval hW a b).mono (fun x hx => ha.trans hx.1)
  have he : z=v := greenWindow_injective hm hz
  rw [← hz',he,← mul_assoc,show 2*Real.pi*(1/(2*Real.pi))=1 by field_simp,one_mul]

/-- An upper bound for the signed matrix form on smooth positive separated
windows with the two prescribed support intervals. -/
def SmoothWindowMatrixBound (N : ℕ) (α β af bf ag bg C : ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
    (∀ u, u ∉ Set.Icc af bf → f u = 0) → (∀ u, u ∉ Set.Icc ag bg → g u = 0) →
    |lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) (⌈bf+bg⌉₊-1) f g -
      modelSum N (⌈bf+bg⌉₊-1) (fun j => Jfun f g j)| ≤
      C * Real.sqrt (rieszWindowEnergy N α β g) * Real.sqrt (rieszWindowEnergy N α β f)

/-- The fixed-window lower-bound test extends continuously to every
element of both completed weighted Dirichlet spaces. The truncations only
depend on the two support intervals. -/
theorem completed_energy_bound_of_smooth {N : ℕ} {α β af bf ag bg : ℝ}
    (hN : 2 < N) (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag)
    {C : ℝ} (hTest : SmoothWindowMatrixBound N α β af bf ag bg C) :
    let hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    let hg := ha.trans (hfa.trans_lt hsep)
    let μ := dirichletMeasure (rieszIntervalWeight N α β af) af bf
    let ν := dirichletMeasure (rieszIntervalWeight N α β ag) ag bg
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn ha α β) (rieszIntervalWeight_pos hn ha α β) af bf
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn hg α β) (rieszIntervalWeight_pos hn hg α β) ag bg
    let K := ⌈bf+bg⌉₊-1
    ∀ (v : dirichletEnergySpace μ) (w : dirichletEnergySpace ν),
      2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K (greenWindow μ v) (greenWindow ν w) -
        modelSum N K (fun k => Jfun (greenWindow μ v) (greenWindow ν w) k)| ≤
        C * ‖w‖ * ‖v‖ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hg := ha.trans (hfa.trans_lt hsep)
  let μ := dirichletMeasure (rieszIntervalWeight N α β af) af bf
  let ν := dirichletMeasure (rieszIntervalWeight N α β ag) ag bg
  have hWf := rieszIntervalWeight_continuous hn ha α β
  have hWg := rieszIntervalWeight_continuous hn hg α β
  let _ : IsFiniteMeasure μ := dirichletMeasure_isFinite hWf (rieszIntervalWeight_pos hn ha α β) af bf
  let _ : IsFiniteMeasure ν := dirichletMeasure_isFinite hWg (rieszIntervalWeight_pos hn hg α β) ag bg
  have hm : ∀ᵐ x ∂μ, x ∈ Set.Ioo af bf := ae_mem_dirichletInterval hWf af bf
  let K := ⌈bf+bg⌉₊-1
  let M := ⌊bf*N⌋₊
  let P := ⌈bg-af⌉₊-1
  let F := fun (v : dirichletEnergySpace μ) (w : dirichletEnergySpace ν) =>
    lambdaSum N M P K (greenWindow μ v) (greenWindow ν w) -
      modelSum N K (fun k => Jfun (greenWindow μ v) (greenWindow ν w) k)
  let A := {v : dirichletEnergySpace μ | ContDiff ℝ (⊤ : ℕ∞) (greenWindow μ v) ∧
    ∀ x, x ∉ Set.Icc af bf → greenWindow μ v x=0}
  let B := {w : dirichletEnergySpace ν | ContDiff ℝ (⊤ : ℕ∞) (greenWindow ν w) ∧
    ∀ x, x ∉ Set.Icc ag bg → greenWindow ν w x=0}
  have hA : Dense A := dense_smooth_energy_windows hn ha
  have hB : Dense B := dense_smooth_energy_windows hn hg
  have ht : 0 < 2*Real.pi := by positivity
  have sm (v : dirichletEnergySpace μ) (hv : v ∈ A) (w : dirichletEnergySpace ν) (hw : w ∈ B) :
      2*Real.pi*|F v w| ≤ C*‖w‖*‖v‖ := by
    have e := hTest _ _ hv.1 hw.1 hv.2 hw.2
    have fv := congrArg Real.sqrt (smooth_energy_norm hn ha v hv.1 hv.2)
    have gw := congrArg Real.sqrt (smooth_energy_norm hn hg w hw.1 hw.2)
    rw [Real.sqrt_mul ht.le,Real.sqrt_sq (norm_nonneg _)] at fv gw
    change Real.sqrt (2*Real.pi) * Real.sqrt (rieszWindowEnergy N α β (greenWindow μ v)) = ‖v‖ at fv
    change Real.sqrt (2*Real.pi) * Real.sqrt (rieszWindowEnergy N α β (greenWindow ν w)) = ‖w‖ at gw
    rw [← fv,← gw]
    calc
      _ ≤ (2*Real.pi)*(C*Real.sqrt (rieszWindowEnergy N α β (greenWindow ν w))*Real.sqrt (rieszWindowEnergy N α β (greenWindow μ v))) :=
        mul_le_mul_of_nonneg_left e ht.le
      _ = _ := by linear_combination (norm := ring_nf) -(C*Real.sqrt (rieszWindowEnergy N α β (greenWindow ν w))*
        Real.sqrt (rieszWindowEnergy N α β (greenWindow μ v))) * Real.sq_sqrt ht.le
  have second (v : dirichletEnergySpace μ) (hv : v ∈ A) (w : dirichletEnergySpace ν) :
      2*Real.pi*|F v w| ≤ C*‖w‖*‖v‖ := by
    have hfc : HasCompactSupport (greenWindow μ v) := HasCompactSupport.intro isCompact_Icc hv.2
    have hf : Continuous (F v) := continuous_physical_second N M P K K (greenWindow_continuous v) hfc
    apply closure_minimal (s := B) (t := {w | 2*Real.pi*|F v w| ≤ C*‖w‖*‖v‖}) (fun _ hw => sm v hv _ hw)
      (isClosed_le (continuous_const.mul hf.abs) ((continuous_const.mul continuous_norm).mul continuous_const)) (hB w)
  dsimp only
  intro v w
  have hf : Continuous (fun v => F v w) := (continuous_arith_first N M P K _).sub
    (continuous_model_first hm N K (greenWindow_continuous w))
  exact closure_minimal (s := A) (t := {v | 2*Real.pi*|F v w| ≤ C*‖w‖*‖v‖}) (fun _ hv => second _ hv w)
    (isClosed_le (continuous_const.mul hf.abs) (continuous_const.mul continuous_norm)) (hA v)

/-- Completed energy estimate for the full two-line contour operator. -/
theorem completed_energy_matrix_bound {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg) :
    let hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    let hg := ha.trans (hfa.trans_lt hsep)
    let μ := dirichletMeasure (rieszIntervalWeight N α β af) af bf
    let ν := dirichletMeasure (rieszIntervalWeight N α β ag) ag bg
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn ha α β) (rieszIntervalWeight_pos hn ha α β) af bf
    letI := dirichletMeasure_isFinite (rieszIntervalWeight_continuous hn hg α β) (rieszIntervalWeight_pos hn hg α β) ag bg
    let K := ⌈bf+bg⌉₊-1
    ∀ (v : dirichletEnergySpace μ) (w : dirichletEnergySpace ν),
      2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K (greenWindow μ v) (greenWindow ν w) -
        modelSum N K (fun k => Jfun (greenWindow μ v) (greenWindow ν w) k)| ≤
        ‖residualContourOperator N hα hβ hα' hβ'‖ * ‖w‖ * ‖v‖ :=
  completed_energy_bound_of_smooth hN ha hfa hsep (fun _ _ => arithmetic_model_le_residual_opNorm hN hα hβ hα' hβ' hab ha hfa hsep hgb)

/-- Computable norm test for compactly supported Lipschitz primitives,
including piecewise linear interpolation. All energies use their a.e.
slopes; endpoint choices at finitely many knots do not enter the integrals. -/
private theorem lipschitz_bound_of_smooth {N : ℕ} {α β af bf ag bg : ℝ}
    {ψ χ : ℝ → ℝ} {Lψ Lχ : NNReal}
    (hN : 2 < N) (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag)
    {C : ℝ} (hTest : SmoothWindowMatrixBound N α β af bf ag bg C)
    (hψ : LipschitzWith Lψ ψ) (hχ : LipschitzWith Lχ χ)
    (hsψ : ∀ u, u ∉ Set.Icc af bf → ψ u = 0) (hsχ : ∀ u, u ∉ Set.Icc ag bg → χ u = 0) :
    let K := ⌈bf+bg⌉₊-1
    let f := fun u => Real.sqrt u * ψ u
    let g := fun u => Real.sqrt u * χ u
    2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f g - modelSum N K (fun k => Jfun f g k)| ≤
      C *
        Real.sqrt (∫ u, rieszIntervalWeight N α β ag u * (deriv χ u)^2) *
        Real.sqrt (∫ u, rieszIntervalWeight N α β af u * (deriv ψ u)^2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hg := ha.trans (hfa.trans_lt hsep)
  obtain ⟨v,hv,he⟩ := exists_lipschitz_derivative_window (rieszIntervalWeight_continuous hn ha α β)
    (rieszIntervalWeight_pos hn ha α β) hψ hsψ
  obtain ⟨w,hw,he'⟩ := exists_lipschitz_derivative_window (rieszIntervalWeight_continuous hn hg α β)
    (rieszIntervalWeight_pos hn hg α β) hχ hsχ
  have h := completed_energy_bound_of_smooth hN ha hfa hsep hTest v w
  rw [funext hv,funext hw] at h
  dsimp only
  rwa [← he,← he',Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

/-- Computable norm test for compactly supported Lipschitz primitives,
including piecewise linear interpolation. All energies use their a.e.
slopes; endpoint choices at finitely many knots do not enter the integrals. -/
theorem lipschitz_window_matrix_bound {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ}
    {ψ χ : ℝ → ℝ} {Lψ Lχ : NNReal}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hψ : LipschitzWith Lψ ψ) (hχ : LipschitzWith Lχ χ)
    (hsψ : ∀ u, u ∉ Set.Icc af bf → ψ u = 0) (hsχ : ∀ u, u ∉ Set.Icc ag bg → χ u = 0) :
    let K := ⌈bf+bg⌉₊-1
    let f := fun u => Real.sqrt u * ψ u
    let g := fun u => Real.sqrt u * χ u
    2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f g - modelSum N K (fun k => Jfun f g k)| ≤
      ‖residualContourOperator N hα hβ hα' hβ'‖ *
        Real.sqrt (∫ u, rieszIntervalWeight N α β ag u * (deriv χ u)^2) *
        Real.sqrt (∫ u, rieszIntervalWeight N α β af u * (deriv ψ u)^2) :=
  lipschitz_bound_of_smooth hN ha hfa hsep (fun _ _ => arithmetic_model_le_residual_opNorm hN hα hβ hα' hβ' hab ha hfa hsep hgb) hψ hχ hsψ hsχ

/-- Division by the square root preserves Lipschitz regularity for physical
windows with compact support at strictly positive scales. -/
theorem lipschitz_div_sqrt_of_window {a b : ℝ} {f : ℝ → ℝ} {L : NNReal}
    (ha : 0 < a) (hab : a ≤ b) (hf : LipschitzWith L f)
    (hs : ∀ u, u ∉ Set.Icc a b → f u = 0) :
    ∃ K, LipschitzWith K (fun u => f u / Real.sqrt u) := by
  have hc : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc hs
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  let S := Set.Icc a b ×ˢ Set.Icc (-C) C
  let F := fun p : ℝ × ℝ => p.2 / Real.sqrt p.1
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < p.1 := ha.trans_le hp.1.1
  have hd : ContDiffOn ℝ 1 F S := by
    apply contDiff_snd.contDiffOn.div
    · exact contDiff_fst.contDiffOn.sqrt (fun p hp => (hpos p hp).ne')
    · exact fun p hp => (Real.sqrt_pos.2 (hpos p hp)).ne'
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc a b).prod (convex_Icc (-C) C)) (isCompact_Icc.prod isCompact_Icc)
  let H := fun x => ((Set.projIcc a b hab x : ℝ), f x)
  have hl := (((LipschitzWith.subtype_val (Set.Icc a b)).comp (LipschitzWith.projIcc hab)).prodMk hf)
  have hm (x : ℝ) : H x ∈ S := ⟨(Set.projIcc a b hab x).2,abs_le.mp (by simpa only [Real.norm_eq_abs] using hC x)⟩
  have he (x : ℝ) : F (H x) = f x / Real.sqrt x := by
    by_cases hx : x ∈ Set.Icc a b
    · simp [F,H,Set.projIcc_of_mem,hx]
    simp [F,H,hs x hx]
  refine ⟨K * max (1 * 1) L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [← he x, ← he y,NNReal.coe_mul,mul_assoc]
  exact (hK.dist_le_mul (H x) (hm x) (H y) (hm y)).trans (mul_le_mul_of_nonneg_left (hl.dist_le_mul x y) K.coe_nonneg)

/-- The two window encodings used in the numerical certificates: the first
window is interpolated directly, the second after division by the square
root. Piecewise linear physical windows and primitives are admissible. -/
private theorem interpolated_bound_of_smooth {N : ℕ} {α β af bf ag bg : ℝ}
    {f χ : ℝ → ℝ} {Lf Lχ : NNReal}
    (hN : 2 < N) (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag)
    {C : ℝ} (hTest : SmoothWindowMatrixBound N α β af bf ag bg C)
    (hf : LipschitzWith Lf f) (hχ : LipschitzWith Lχ χ)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsχ : ∀ u, u ∉ Set.Icc ag bg → χ u = 0) :
    let K := ⌈bf+bg⌉₊-1
    let g := fun u => Real.sqrt u * χ u
    2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f g - modelSum N K (fun k => Jfun f g k)| ≤
      C *
        Real.sqrt (∫ u, rieszIntervalWeight N α β ag u * (deriv χ u)^2) *
        Real.sqrt (∫ u, rieszIntervalWeight N α β af u * (deriv (fun x => f x / Real.sqrt x) u)^2) := by
  obtain ⟨L,hL⟩ := lipschitz_div_sqrt_of_window ha hfa hf hsf
  have hs (x : ℝ) (hx : x ∉ Set.Icc af bf) : f x / Real.sqrt x = 0 := by simp [hsf x hx]
  have he : (fun x => Real.sqrt x * (f x / Real.sqrt x)) = f := by
    funext x
    by_cases hx : x ∈ Set.Icc af bf
    · field_simp [(Real.sqrt_pos.mpr (ha.trans_le hx.1)).ne']
    simp [hsf x hx]
  simpa only [he] using lipschitz_bound_of_smooth hN ha hfa hsep hTest hL hχ hs hsχ

/-- The two window encodings used in the numerical certificates: the first
window is interpolated directly, the second after division by the square
root. Piecewise linear physical windows and primitives are admissible. -/
theorem interpolated_window_matrix_bound {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ}
    {f χ : ℝ → ℝ} {Lf Lχ : NNReal}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : LipschitzWith Lf f) (hχ : LipschitzWith Lχ χ)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsχ : ∀ u, u ∉ Set.Icc ag bg → χ u = 0) :
    let K := ⌈bf+bg⌉₊-1
    let g := fun u => Real.sqrt u * χ u
    2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f g - modelSum N K (fun k => Jfun f g k)| ≤
      ‖residualContourOperator N hα hβ hα' hβ'‖ *
        Real.sqrt (∫ u, rieszIntervalWeight N α β ag u * (deriv χ u)^2) *
        Real.sqrt (∫ u, rieszIntervalWeight N α β af u * (deriv (fun x => f x / Real.sqrt x) u)^2) :=
  interpolated_bound_of_smooth hN ha hfa hsep (fun _ _ => arithmetic_model_le_residual_opNorm hN hα hβ hα' hβ' hab ha hfa hsep hgb) hf hχ hsf hsχ

/-- The two interpolated certificate windows test the operator compressed
to the boundary traces of the ordered Hardy strip. -/
theorem hardy_interpolated_window_matrix_bound {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ}
    {f χ : ℝ → ℝ} {Lf Lχ : NNReal}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α < β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : LipschitzWith Lf f) (hχ : LipschitzWith Lχ χ)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsχ : ∀ u, u ∉ Set.Icc ag bg → χ u = 0) :
    let K := ⌈bf+bg⌉₊-1
    let g := fun u => Real.sqrt u * χ u
    2*Real.pi*|lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f g - modelSum N K (fun k => Jfun f g k)| ≤
      ‖hardyResidualOperator N hα hβ hα' hβ'‖ *
        Real.sqrt (∫ u, rieszIntervalWeight N α β ag u * (deriv χ u)^2) *
        Real.sqrt (∫ u, rieszIntervalWeight N α β af u * (deriv (fun x => f x / Real.sqrt x) u)^2) :=
  interpolated_bound_of_smooth hN ha hfa hsep (fun _ _ => arithmetic_model_le_hardy_opNorm hN hα hβ hα' hβ' hab ha hfa hsep hgb) hf hχ hsf hsχ

end BandCollapse
