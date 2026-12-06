/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixQuadraticBound

/-! # The continued quadratic form on L² contour classes -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

private abbrev LineSpace := Lp ℂ 2 (volume : Measure ℝ)
private abbrev PlaneSpace := Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))

theorem norm_Lp_two_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private def tensor (f g : LineSpace) : PlaneSpace :=
  (memLp_two_mul_prod (Lp.memLp f) (Lp.memLp g)).toLp _

private theorem tensor_ae (f g : LineSpace) :
    ⇑(tensor f g) =ᵐ[volume.prod volume] fun p => f p.1 * g p.2 :=
  (memLp_two_mul_prod (Lp.memLp f) (Lp.memLp g)).coeFn_toLp

private theorem norm_tensor (f g : LineSpace) : ‖tensor f g‖ = ‖f‖*‖g‖ := by
  have hsq : ‖tensor f g‖^2 = (‖f‖*‖g‖)^2 := by
    rw [mul_pow, norm_Lp_two_sq_eq_integral, norm_Lp_two_sq_eq_integral f, norm_Lp_two_sq_eq_integral g,
      ← integral_prod_mul (fun x => ‖f x‖^2) (fun y => ‖g y‖^2)]
    exact integral_congr_ae (by filter_upwards [tensor_ae f g] with p hp; rw [hp,norm_mul,mul_pow])
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private def tensorCLM : LineSpace →L[ℂ] LineSpace →L[ℂ] PlaneSpace := by
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).tendsto_ae
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).tendsto_ae
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ tensor ?_ ?_ ?_ ?_) 1 (fun f g => ?_)
  · intro f j g; apply Lp.ext
    filter_upwards [tensor_ae (f+j) g, Lp.coeFn_add (tensor f g) (tensor j g), tensor_ae f g, tensor_ae j g,
      hfst.eventually (Lp.coeFn_add f j)] with p h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h5 h2
    rw [h1,h2,h3,h4,h5,add_mul]
  · intro c f g; apply Lp.ext
    filter_upwards [tensor_ae (c • f) g, Lp.coeFn_smul c (tensor f g), tensor_ae f g,
      hfst.eventually (Lp.coeFn_smul c f)] with p h1 h2 h3 h4
    simp only [Pi.smul_apply,smul_eq_mul] at h4 h2
    rw [h1,h2,h3,h4]; ring
  · intro f g j; apply Lp.ext
    filter_upwards [tensor_ae f (g+j), Lp.coeFn_add (tensor f g) (tensor f j), tensor_ae f g, tensor_ae f j,
      hsnd.eventually (Lp.coeFn_add g j)] with p h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h5 h2
    rw [h1,h2,h3,h4,h5,mul_add]
  · intro c f g; apply Lp.ext
    filter_upwards [tensor_ae f (c • g), Lp.coeFn_smul c (tensor f g), tensor_ae f g,
      hsnd.eventually (Lp.coeFn_smul c g)] with p h1 h2 h3 h4
    simp only [Pi.smul_apply,smul_eq_mul] at h4 h2
    rw [h1,h2,h3,h4]; ring
  · change ‖tensor f g‖ ≤ 1 * ‖f‖ * ‖g‖
    rw [norm_tensor,one_mul]

private def conjugateLine (g : LineSpace) : LineSpace := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp g

private theorem conjugateLine_ae (g : LineSpace) :
    ⇑(conjugateLine g) =ᵐ[volume] fun y => starRingEnd ℂ (g y) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp g

private theorem continuous_conjugateLine : Continuous conjugateLine :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure ℝ)).continuous

private def slotPairing (k : PlaneSpace) (f g : LineSpace) : ℂ :=
  inner ℂ k (tensorCLM f (conjugateLine g))

private theorem continuous_slotPairing (k : PlaneSpace) :
    Continuous (fun p : LineSpace × LineSpace => slotPairing k p.1 p.2) :=
  continuous_const.inner ((tensorCLM.continuous.comp continuous_fst).clm_apply
    (continuous_conjugateLine.comp continuous_snd))

private theorem slotPairing_spec {k : ℝ × ℝ → ℂ} (hk : MemLp k 2 (volume.prod volume))
    (f g : LineSpace) {f' g' : ℝ → ℂ} (hf : ⇑f =ᵐ[volume] f') (hg : ⇑g =ᵐ[volume] g') :
    let r := fun t : ℝ => starRingEnd ℂ (∫ u, k (t,u)*g' u) * f' t
    Integrable r ∧ slotPairing (hk.toLp _) f g = ∫ t, r t := by
  dsimp only
  let G := tensor f (conjugateLine g)
  let J := fun p : ℝ × ℝ => starRingEnd ℂ (k p*g' p.2)*f' p.1
  have he : (fun p => inner ℂ ((hk.toLp k) p) (G p)) =ᵐ[volume.prod volume] J := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).tendsto_ae
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).tendsto_ae
    filter_upwards [hk.coeFn_toLp, tensor_ae f (conjugateLine g), hfst.eventually hf, hsnd.eventually hg,
      hsnd.eventually (conjugateLine_ae g)] with p h1 h2 h3 h4 h5
    change inner ℂ _ ((tensor f (conjugateLine g)) p) = _
    rw [RCLike.inner_apply,h1,h2,h3,h5,h4]
    dsimp [J]; rw [map_mul]; ring
  have hi : Integrable J (volume.prod volume) := (L2.integrable_inner (hk.toLp _) G).congr he
  have hrow (t : ℝ) : (∫ u, J (t,u)) = starRingEnd ℂ (∫ u, k (t,u)*g' u)*f' t := by
    dsimp only [J]; rw [integral_mul_const,integral_conj]
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ hrow), ?_⟩
  change inner ℂ (hk.toLp k) G = _
  rw [L2.inner_def,integral_congr_ae he,integral_prod J hi]
  simp_rw [hrow]


private theorem continuous_fourSlots {E : Type*} [TopologicalSpace E]
    {a b c d : E × E → ℂ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun p : E × E => (a (p.1,p.1) + b p) + (c (p.2,p.1) + d (p.2,p.2))) :=
  ((ha.comp (show Continuous (fun p : E × E => (p.1,p.1)) from continuous_fst.prodMk continuous_fst)).add hb).add
    ((hc.comp (show Continuous (fun p : E × E => (p.2,p.1)) from continuous_snd.prodMk continuous_fst)).add
    (hd.comp (show Continuous (fun p : E × E => (p.2,p.2)) from continuous_snd.prodMk continuous_snd)))

/-- A Hilbert–Schmidt kernel on every pair of lines gives a continuous
quadratic form in the two L² classes, equal to the original iterated integral. -/
theorem exists_continuous_kernelForm_L2 {α β : ℝ} (k : ℂ → ℂ → ℂ)
    (kaa : MemLp (fun p : ℝ × ℝ => k (onLine α p.1) (onLine α p.2)) 2 (volume.prod volume))
    (kab : MemLp (fun p : ℝ × ℝ => k (onLine α p.1) (onLine β p.2)) 2 (volume.prod volume))
    (kba : MemLp (fun p : ℝ × ℝ => k (onLine β p.1) (onLine α p.2)) 2 (volume.prod volume))
    (kbb : MemLp (fun p : ℝ × ℝ => k (onLine β p.1) (onLine β p.2)) 2 (volume.prod volume)) :
    ∃ Q : ContourSpace → ℂ, Continuous Q ∧ ∀ (v : ContourSpace) (h : ContourFun),
      ⇑v.1 =ᵐ[volume] h.1 → ⇑v.2 =ᵐ[volume] h.2 → Q v = TquadFormKernel k α β h := by
  refine ⟨fun v =>
    (slotPairing (kaa.toLp _) v.1 v.1 + slotPairing (kab.toLp _) v.1 v.2) +
    (slotPairing (kba.toLp _) v.2 v.1 + slotPairing (kbb.toLp _) v.2 v.2), ?_, ?_⟩
  · exact continuous_fourSlots (continuous_slotPairing (kaa.toLp _)) (continuous_slotPairing (kab.toLp _))
      (continuous_slotPairing (kba.toLp _)) (continuous_slotPairing (kbb.toLp _))
  intro v h hv hw
  have aa := slotPairing_spec kaa v.1 v.1 hv hv
  have ab := slotPairing_spec kab v.1 v.2 hv hw
  have ba := slotPairing_spec kba v.2 v.1 hw hv
  have bb := slotPairing_spec kbb v.2 v.2 hw hw
  simp only [TquadFormKernel, TapplyKernel, map_add,add_mul,
    integral_add aa.1 ab.1, integral_add ba.1 bb.1,aa.2,ab.2,ba.2,bb.2]

/-- The iterated K quadratic form descends to a continuous function of the
two L² classes; the identity holds for every pair of representatives. -/
theorem exists_continuous_KquadFormBlockC_L2 {N : ℕ} [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    ∃ Q : ContourSpace → ℂ, Continuous Q ∧ ∀ (v : ContourSpace) (h : ContourFun),
      ⇑v.1 =ᵐ[volume] h.1 → ⇑v.2 =ᵐ[volume] h.2 → Q v = KquadFormBlockC N α β h :=
  exists_continuous_kernelForm_L2 _ (memLp_KkernelC_two hα hα hα' hα')
    (memLp_KkernelC_two hα hβ hα' hβ') (memLp_KkernelC_two hβ hα hβ' hα')
    (memLp_KkernelC_two hβ hβ hβ' hβ')

/-- Mixed matrix element, conjugate-linear in the input to the integral
operator and linear in the outer test vector. -/
def contourMatrix (k : ℂ → ℂ → ℂ) (α β : ℝ) (f g : ContourFun) : ℂ :=
  (∫ t, starRingEnd ℂ (TapplyKernel k α β (onLine α t) g) * f.1 t) +
  (∫ t, starRingEnd ℂ (TapplyKernel k α β (onLine β t) g) * f.2 t)

/-- The linear combination of the representatives on both vertical lines. -/
def contourMix (f g : ContourFun) (z : ℂ) : ContourFun :=
  (fun t => f.1 t + z*g.1 t, fun t => f.2 t + z*g.2 t)

private theorem conjugateLine_mix (f g : LineSpace) (c : ℂ) :
    conjugateLine (f+c • g) = conjugateLine f + (starRingEnd ℂ c) • conjugateLine g := by
  apply Lp.ext
  filter_upwards [conjugateLine_ae (f+c • g), Lp.coeFn_add f (c • g), Lp.coeFn_smul c g,
    Lp.coeFn_add (conjugateLine f) (starRingEnd ℂ c • conjugateLine g),
    Lp.coeFn_smul (starRingEnd ℂ c) (conjugateLine g),conjugateLine_ae f,conjugateLine_ae g]
    with t h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [h1,h2,h3,h4,h5,h6,h7,map_add,map_mul]

private theorem slotPairing_mix (k : PlaneSpace) (f g h j : LineSpace) (c : ℂ) :
    slotPairing k (f+c • g) (h+c • j) =
      slotPairing k f h + starRingEnd ℂ c * slotPairing k f j +
      c * slotPairing k g h + c*starRingEnd ℂ c * slotPairing k g j := by
  simp only [slotPairing,conjugateLine_mix,map_add,map_smul,add_apply,
    smul_apply,inner_add_right,inner_smul_right]
  ring

private theorem lineMix_ae (f g : LineSpace) {f' g' : ℝ → ℂ}
    (hf : ⇑f =ᵐ[volume] f') (hg : ⇑g =ᵐ[volume] g') (c : ℂ) :
    ⇑(f+c • g) =ᵐ[volume] fun t => f' t+c*g' t := by
  filter_upwards [Lp.coeFn_add f (c • g), Lp.coeFn_smul c g,hf,hg] with t h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [h1,h2,h3,h4]

/-- Polarization on a Hilbert–Schmidt contour kernel, for arbitrary L²
representatives on both lines. The coefficient of the conjugate parameter is
the matrix element with the second window as operator input. -/
theorem contourMatrix_mix_expansion {α β : ℝ} (k : ℂ → ℂ → ℂ)
    (hk : ∀ σ ∈ ({α,β} : Finset ℝ), ∀ τ ∈ ({α,β} : Finset ℝ),
      MemLp (fun p : ℝ × ℝ => k (onLine σ p.1) (onLine τ p.2)) 2 (volume.prod volume))
    {f g : ContourFun} (hf : MemLp f.1 2 volume ∧ MemLp f.2 2 volume)
    (hg : MemLp g.1 2 volume ∧ MemLp g.2 2 volume) (c : ℂ) :
    TquadFormKernel k α β (contourMix f g c) =
      TquadFormKernel k α β f + starRingEnd ℂ c * contourMatrix k α β f g +
      c*contourMatrix k α β g f + c*starRingEnd ℂ c * TquadFormKernel k α β g := by
  have haa := hk α (by simp) α (by simp)
  have hab := hk α (by simp) β (by simp)
  have hba := hk β (by simp) α (by simp)
  have hbb := hk β (by simp) β (by simp)
  let S := fun (x y : ContourSpace) =>
    (slotPairing (haa.toLp _) x.1 y.1 + slotPairing (hab.toLp _) x.1 y.2) +
    (slotPairing (hba.toLp _) x.2 y.1 + slotPairing (hbb.toLp _) x.2 y.2)
  have eqM (x y : ContourSpace) (u v : ContourFun) (hx : ⇑x.1 =ᵐ[volume] u.1 ∧ ⇑x.2 =ᵐ[volume] u.2)
      (hy : ⇑y.1 =ᵐ[volume] v.1 ∧ ⇑y.2 =ᵐ[volume] v.2) : contourMatrix k α β u v = S x y := by
    have aa := slotPairing_spec haa x.1 y.1 hx.1 hy.1
    have ab := slotPairing_spec hab x.1 y.2 hx.1 hy.2
    have ba := slotPairing_spec hba x.2 y.1 hx.2 hy.1
    have bb := slotPairing_spec hbb x.2 y.2 hx.2 hy.2
    simp only [S,contourMatrix,TapplyKernel,map_add,add_mul,integral_add aa.1 ab.1,
      integral_add ba.1 bb.1,aa.2,ab.2,ba.2,bb.2]
  let F : ContourSpace := (hf.1.toLp _,hf.2.toLp _)
  let G : ContourSpace := (hg.1.toLp _,hg.2.toLp _)
  have hF : ⇑F.1 =ᵐ[volume] f.1 ∧ ⇑F.2 =ᵐ[volume] f.2 := ⟨hf.1.coeFn_toLp,hf.2.coeFn_toLp⟩
  have hG : ⇑G.1 =ᵐ[volume] g.1 ∧ ⇑G.2 =ᵐ[volume] g.2 := ⟨hg.1.coeFn_toLp,hg.2.coeFn_toLp⟩
  let M : ContourSpace := (F.1+c • G.1,F.2+c • G.2)
  have hM : ⇑M.1 =ᵐ[volume] (contourMix f g c).1 ∧ ⇑M.2 =ᵐ[volume] (contourMix f g c).2 :=
    ⟨lineMix_ae _ _ hF.1 hG.1 c,lineMix_ae _ _ hF.2 hG.2 c⟩
  change contourMatrix _ _ _ _ _ = contourMatrix _ _ _ f f + _ * contourMatrix _ _ _ f g +
    _ * contourMatrix _ _ _ g f + _ * contourMatrix _ _ _ g g
  rw [eqM _ _ _ _ hM hM,eqM _ _ _ _ hF hF,eqM _ _ _ _ hF hG,eqM _ _ _ _ hG hF,eqM _ _ _ _ hG hG]
  dsimp only [S,M]
  simp only [slotPairing_mix]
  ring

private def conjugateLineMap : LineSpace →L⋆[ℂ] LineSpace where
  toFun := conjugateLine
  map_add' f g := by simpa using conjugateLine_mix f g 1
  map_smul' c g := by
    have hz : conjugateLine 0 = 0 := by
      apply Lp.ext
      filter_upwards [conjugateLine_ae 0,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht ht'
      rw [ht,ht']; exact map_zero _
    simpa [hz] using conjugateLine_mix 0 g c
  cont := continuous_conjugateLine

/-- A plane L² kernel acts as a bounded complex-linear operator from its
input line to its output line; the Riesz representative reproduces the
iterated integral on every choice of L² boundary representatives. -/
theorem exists_line_kernel_operator {k : ℝ × ℝ → ℂ} (hk : MemLp k 2 (volume.prod volume)) :
    ∃ T : LineSpace →L[ℂ] LineSpace, ∀ (f g : LineSpace) {f' g' : ℝ → ℂ}
      (_ : ⇑f =ᵐ[volume] f') (_ : ⇑g =ᵐ[volume] g'),
      Integrable (fun t => starRingEnd ℂ (∫ u, k (t,u)*g' u)*f' t) ∧
      inner ℂ (T g) f = ∫ t, starRingEnd ℂ (∫ u, k (t,u)*g' u)*f' t := by
  let B := ((ContinuousLinearMap.compL ℂ LineSpace PlaneSpace ℂ) (innerSL ℂ (hk.toLp _))).comp
    (tensorCLM.flip.comp conjugateLineMap)
  let T : LineSpace →L[ℂ] LineSpace := (InnerProductSpace.toDual ℂ LineSpace).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B
  refine ⟨T,fun f g f' g' hf hg => ?_⟩
  have he : inner ℂ (T g) f = slotPairing (hk.toLp _) f g :=
    InnerProductSpace.toDual_symm_apply
  rw [he]; exact slotPairing_spec hk f g hf hg

end BandCollapse
