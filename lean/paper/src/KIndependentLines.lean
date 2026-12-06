import PDContourAssembly
import KAppendixHardyExtension

/-! # The K-block threshold for independent smooth line data -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse
/-- A common smooth profile representing the sum of the two arithmetic
line transforms of independent smooth profiles. Each exponential weight
is positive, so their sum has no zeros. -/
private theorem exists_common_KscaleLine {α β Ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Φ Ψ : ℝ → ℂ} (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΦb : ∀ x, bandRadius Ξ < |x| → Φ x = 0) (hΨb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    ∃ G : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧ (∀ x, bandRadius Ξ < |x| → G x = 0) ∧
      ∀ x : ℝ, 0 < x →
        KscaleLine α (fun t => holBand Φ (onLine α t)) x + KscaleLine β (fun t => holBand Ψ (onLine β t)) x =
        KscaleLine α (fun t => holBand G (onLine α t)) x + KscaleLine β (fun t => holBand G (onLine β t)) x := by
  let w := fun (σ y : ℝ) => Real.exp ((1+2*σ)*(2*Real.pi*y))
  let W := fun (σ y : ℝ) => (w σ y : ℂ)
  let G := fun y => (Φ y * W α y + Ψ y * W β y) / (W α y+W β y)
  have hn (y : ℝ) : W α y + W β y ≠ 0 := by
    change (w α y:ℂ) + (w β y:ℂ) ≠ 0
    rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hr (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (w σ) := by dsimp [w]; fun_prop
  have hw (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (W σ) := Complex.ofRealCLM.contDiff.comp (hr σ)
  have hrinv : ContDiff ℝ (⊤ : ℕ∞) (fun y => (w α y + w β y)⁻¹) :=
    ((hr α).add (hr β)).inv (fun y => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')
  have hsG : ContDiff ℝ (⊤ : ℕ∞) G := by
    have hcast : ContDiff ℝ (⊤ : ℕ∞) (fun y => (((w α y + w β y)⁻¹ : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hrinv
    simp only [Complex.ofReal_inv,Complex.ofReal_add] at hcast
    simpa only [G,div_eq_mul_inv] using ((hΦs.mul (hw α)).add (hΨs.mul (hw β))).mul hcast
  have hbG (y : ℝ) (hy : bandRadius Ξ < |y|) : G y = 0 := by simp [G,hΦb y hy,hΨb y hy]
  have comp {f : ℝ → ℂ} (hb : ∀ y, bandRadius Ξ < |y| → f y = 0) : HasCompactSupport f :=
    HasCompactSupport.intro (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)) isCompact_Icc
      (fun y hy => hb y (lt_of_not_ge fun h => hy (abs_le.mp h)))
  refine ⟨G,hsG,hbG,fun x hx => ?_⟩
  simp only [KscaleLine,KlineReal_holBand_eq_profile (by linarith : -1<α) hx (comp hΦb) hΦs hΦb,
    KlineReal_holBand_eq_profile (by linarith : -1<β) hx (comp hΨb) hΨs hΨb,
    KlineReal_holBand_eq_profile (by linarith : -1<α) hx (comp hbG) hsG hbG,
    KlineReal_holBand_eq_profile (by linarith : -1<β) hx (comp hbG) hsG hbG,← mul_add]
  congr 1
  let S := Set.Icc (-Ξ) (min Ξ (-Real.log x))
  have hi {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (σ : ℝ) : IntegrableOn
      (fun y => f (y/(2*Real.pi))*(Real.exp ((1+2*σ)*y):ℂ)) S :=
    ((hf.continuous.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_add (hi hΦs α) (hi hΨs β), ← integral_add (hi hsG α) (hi hsG β)]
  apply integral_congr_ae
  filter_upwards with y
  let q := y/(2*Real.pi)
  have hwq (σ : ℝ) : W σ q = (Real.exp ((1+2*σ)*y):ℂ) := by
    dsimp [W,w,q]
    rw [show 2*Real.pi*(y/(2*Real.pi)) = y by field_simp]
  change Φ q * _ + Ψ q * _ = G q * _ + G q * _
  rw [← hwq α, ← hwq β,← mul_add]
  dsimp only [G]
  rw [div_mul_cancel₀ _ (hn q)]


/-- On independent smooth profiles, the K block has the same value as on one
common profile obtained by matching the two weighted line transforms. -/
theorem Kkernel_vanishes_of_densities {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ ≤ (N:ℝ)/2)
    {Φ Ψ : ℝ → ℂ} (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΦb : ∀ x, bandRadius Ξ < |x| → Φ x = 0) (hΨb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
    KquadFormBlockC N α β h = 0 := by
  obtain ⟨G,hGs,hGb,hline⟩ := exists_common_KscaleLine hα hβ hΦs hΨs hΦb hΨb
  have comp {f : ℝ → ℂ} (hb : ∀ y, bandRadius Ξ < |y| → f y = 0) : HasCompactSupport f :=
    HasCompactSupport.intro (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ)) isCompact_Icc
      (fun y hy => hb y (lt_of_not_ge fun h => hy (abs_le.mp h)))
  let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
  let g : ContourFun := (fun t => holBand G (onLine α t),fun t => holBand G (onLine β t))
  have B : AppendixBand α β Ξ G g := ⟨hGs,comp hGb,hΞ,hGb,rfl,rfl⟩
  have hc {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb : ∀ y, bandRadius Ξ < |y| → f y = 0) (σ : ℝ) :
      Measurable (fun t => holBand f (onLine σ t)) :=
    (((show Differentiable ℂ (holBand f) from holBand_differentiableAt (comp hb) hf).continuous).comp
      (by unfold onLine; fun_prop)).measurable
  have hi1 := holBand_integrable_line (comp hΦb) hΦs α
  have hi2 := holBand_integrable_line (comp hΨb) hΨs β
  have hm1 := hc hΦs hΦb α
  have hm2 := hc hΨs hΨb β
  have hs (x : ℝ) (hx : 0 < x) : KscaleLine α h.1 x + KscaleLine β h.2 x =
      Lplus Ξ α β (appendixProfileOfDensity G) x :=
    (hline x hx).trans (KscaleLine_sum_eq_Lplus B (by linarith) (by linarith) hab hx)
  have eql : (fun p : ℝ × ℝ => TquadFormKernel (etaScaleContourKernel N p.1 p.2) α β h) =ᶠ[etaScaleLimit]
      (fun p => TquadFormKernel (etaScaleContourKernel N p.1 p.2) α β g) := by
    have hp : ∀ᶠ p in etaScaleLimit, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := eventually_mem_nhdsWithin
    filter_upwards [hp] with p hp
    have hn := Nat.pos_of_ne_zero (NeZero.ne N)
    have H := (etaScaleKernel_quadForm_eq_of_line_sum (h := h) hα hβ hα' hβ' hm1 hm2 hi1 hi2 hs hn hp.1 hp.2.1 hp.2.2).2
    have J := (etaScaleKernel_quadForm_eq B hα hβ hα' hβ' hab hn hp.1 hp.2.1 hp.2.2).2
    change TquadFormKernel (fun s z => etaScaleContourKernel N p.1 p.2 s z) α β h = TquadFormKernel (fun s z => etaScaleContourKernel N p.1 p.2 s z) α β g
    simp only [etaScaleContourKernel,neg_div,TquadFormKernel_neg]
    exact congrArg Neg.neg (H.trans J.symm)
  let _ : etaScaleLimit.NeBot := by rw [etaScaleLimit,nhdsWithin_prod_eq,nhdsWithin_Icc_eq_nhdsLE zero_lt_one]; infer_instance
  have L := etaScaleContour_quadForm_tendsto_of_lines (N := N) (h := h) hm1 hm2 hi1 hi2 hα hβ hα' hβ'
  exact (tendsto_nhds_unique (L.congr' eql) (etaScaleContour_quadForm_tendsto B hα hβ hα' hβ')).trans
    (KquadFormBlockC_vanishes_at_half B hα hβ hα' hβ' hab hband)

end BandCollapse
