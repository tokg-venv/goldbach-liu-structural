import PDContourAssembly
import ContourKernelHS
import KAppendixHardyExtension

/-! # The P and D arithmetic formulas for independently band-limited L² data -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform SchwartzMap
namespace BandCollapse

/-- The repository's L² functional is exactly the original conjugate-data
line integral for every representative, at each positive integer. -/
theorem Hline_eq_HlineAt_conj {σ : ℝ} (hσ : 0 < 1+σ) {n : ℕ} (hn : 0 < n)
    (f : Lp ℂ 2 (volume : Measure ℝ)) {g : ℝ → ℂ} (hg : ⇑f =ᵐ[volume] g) :
    Hline hσ n f = HlineAt (fun t => starRingEnd ℂ (g t)) σ n := by
  simp only [Hline,L2.inner_def,← integral_const_mul,HlineAt]
  apply integral_congr_ae
  filter_upwards [hg,(memLp_lineKernel hσ n).coeFn_toLp] with t ht ht'
  rw [RCLike.inner_apply,ht,ht',cpow_line_eq σ t hn]
  have hp : ((Real.rpow (n:ℝ) (-σ):ℝ):ℂ) = (n:ℂ)^(-(σ:ℂ)) := by
    simpa only [Real.rpow_eq_pow,Complex.ofReal_natCast,Complex.ofReal_neg] using Complex.ofReal_cpow (Nat.cast_nonneg n : (0:ℝ) ≤ n) (-σ)
  rw [hp]
  unfold lineKernel
  push_cast
  rw [show -(Complex.I*(Complex.log (n:ℂ)*(t:ℂ))) = (-(t:ℂ)*Complex.log (n:ℂ))*Complex.I by ring]
  ring_nf

/-- The contour arithmetic functional is continuous in the pair of L² classes. -/
theorem continuous_Hcontour {α β : ℝ} (ha : 0 < 1+α) (hb : 0 < 1+β) (n : ℕ) :
    Continuous (Hcontour ha hb n) := by
  unfold Hcontour Hline
  exact (continuous_const.mul (continuous_fst.inner continuous_const)).add
    (continuous_const.mul (continuous_snd.inner continuous_const))

/-- Lift any smooth compactly supported Fourier profile on a given line to
a holBand density without changing its frequency support. -/
theorem exists_density_of_smooth_fourier {Ξ σ : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    {g : ℝ → ℂ} (hg : AppendixProfile (bandRadius Ξ) g) (he : ⇑f =ᵐ[volume] g) :
    ∃ Φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ x, bandRadius Ξ < |x| → Φ x = 0) ∧
      ⇑(𝓕⁻ f : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun t => holBand Φ (onLine σ t) := by
  let Φ := holBandDensity g (-σ)
  refine ⟨Φ,contDiff_holBandDensity hg.smooth _,fun x hx => by simp [Φ,holBandDensity,hg.support x hx],?_⟩
  let S : 𝓢(ℝ,ℂ) := hg.compact.toSchwartzMap hg.smooth
  have hS : f = S.toLp 2 := Lp.ext (he.trans (S.coeFn_toLp 2).symm)
  rw [hS,SchwartzMap.toLp_fourierInv_eq]
  apply ((𝓕⁻ S : 𝓢(ℝ,ℂ)).coeFn_toLp 2 volume).trans
  have hinv : holBandDensity Φ σ = g := by
    ext x
    simp only [Φ,holBandDensity,Complex.ofReal_neg,mul_assoc,← Complex.exp_add]
    rw [show (2*((Real.pi:ℂ)*((x:ℂ)* -(σ:ℂ))))+(2*((Real.pi:ℂ)*((x:ℂ)*σ)))=0 by ring,Complex.exp_zero,mul_one]
  refine ae_of_all _ fun t => ?_
  change (𝓕⁻ S : 𝓢(ℝ,ℂ)) t = holBand Φ ((σ:ℂ)+(t:ℂ)*Complex.I)
  rw [holBand_line_eq_fourierInv,hinv,SchwartzMap.fourierInv_coe]
  rfl

private abbrev FourierLine := Lp ℂ 2 (volume : Measure ℝ)

private def inverseFourierPair (v : ContourSpace) : ContourSpace :=
  ((𝓕⁻ v.1 : FourierLine), (𝓕⁻ v.2 : FourierLine))

private theorem continuous_inverseFourierPair : Continuous inverseFourierPair :=
  (((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous).comp continuous_fst).prodMk
    (((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous).comp continuous_snd)

private theorem inverseFourierPair_fourier (v : ContourSpace) :
    inverseFourierPair ((𝓕 v.1 : FourierLine),(𝓕 v.2 : FourierLine)) = v :=
  Prod.ext ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply v.1) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply v.2)

private def smoothFrequencyClass (Ξ : ℝ) : Set FourierLine :=
  {f | ∃ g : ℝ → ℂ, AppendixProfile (bandRadius Ξ) g ∧ ⇑f =ᵐ[volume] g}

private theorem frequencyPair_mem_closure {Ξ : ℝ} (f j : FourierLine)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → f x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → j x = 0) :
    (f,j) ∈ closure (smoothFrequencyClass Ξ ×ˢ smoothFrequencyClass Ξ) := by
  rw [closure_prod_eq]
  exact ⟨mem_closure_smoothProfiles f ha,mem_closure_smoothProfiles j hb⟩

private theorem smoothPair_mapsTo {α β Ξ : ℝ} {Z : Set ContourSpace}
    (htest : ∀ (v : ContourSpace) {Φ Ψ : ℝ → ℂ},
      ContDiff ℝ (⊤ : ℕ∞) Φ → ContDiff ℝ (⊤ : ℕ∞) Ψ →
      (∀ x, bandRadius Ξ < |x| → Φ x = 0) → (∀ x, bandRadius Ξ < |x| → Ψ x = 0) →
      ⇑v.1 =ᵐ[volume] (fun t => holBand Φ (onLine α t)) →
      ⇑v.2 =ᵐ[volume] (fun t => holBand Ψ (onLine β t)) → v ∈ Z) :
    Set.MapsTo inverseFourierPair (smoothFrequencyClass Ξ ×ˢ smoothFrequencyClass Ξ) Z := by
  intro z hz
  obtain ⟨u,hu,heu⟩ := hz.1
  obtain ⟨w,hw,hew⟩ := hz.2
  obtain ⟨Φ,hsΦ,hbΦ,eΦ⟩ := exists_density_of_smooth_fourier (σ := α) hu heu
  obtain ⟨Ψ,hsΨ,hbΨ,eΨ⟩ := exists_density_of_smooth_fourier (σ := β) hw hew
  exact htest (inverseFourierPair z) (Φ := Φ) (Ψ := Ψ) hsΦ hsΨ hbΦ hbΨ eΦ eΨ

/-- To prove a closed property for two L² functions with Fourier support in a
fixed band, it suffices to test independent smooth densities on the two lines. -/
theorem contour_fourier_band_induction {α β Ξ : ℝ} {Z : Set ContourSpace} (hZ : IsClosed Z)
    (htest : ∀ (v : ContourSpace) {Φ Ψ : ℝ → ℂ},
      ContDiff ℝ (⊤ : ℕ∞) Φ → ContDiff ℝ (⊤ : ℕ∞) Ψ →
      (∀ x, bandRadius Ξ < |x| → Φ x = 0) → (∀ x, bandRadius Ξ < |x| → Ψ x = 0) →
      ⇑v.1 =ᵐ[volume] (fun t => holBand Φ (onLine α t)) →
      ⇑v.2 =ᵐ[volume] (fun t => holBand Ψ (onLine β t)) → v ∈ Z)
    (v : ContourSpace)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) : v ∈ Z := by
  have hm := (smoothPair_mapsTo htest).closure_left continuous_inverseFourierPair hZ
  have hresult := hm (frequencyPair_mem_closure (𝓕 v.1) (𝓕 v.2) ha hb)
  rwa [inverseFourierPair_fourier] at hresult

/-- Exact arithmetic formulas for the P and D kernels on arbitrary L² contour
data whose two L² Fourier transforms are supported in the prescribed band.
The two component densities are independent. -/
theorem PD_formulas_on_fourier_band {N M : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hcut : Real.exp Ξ < (M:ℝ)+1)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    let H := fun n => Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n v
    TquadFormKernel (Pkernel N) α β h = quadForm M H (charFactorNat N) ∧
      -DquadForm N α β h = ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n N),
        (ArithmeticFunction.vonMangoldt n : ℂ)^2 / (n:ℂ) * H n * starRingEnd ℂ (H n) := by
  obtain ⟨P,hP,repP⟩ := exists_continuous_kernelForm_L2 (Pkernel N)
    (memLp_Pkernel_two hα hα) (memLp_Pkernel_two hα hβ) (memLp_Pkernel_two hβ hα) (memLp_Pkernel_two hβ hβ)
  obtain ⟨D,hD,repD⟩ := exists_continuous_kernelForm_L2 (DkernelC N)
    (memLp_DkernelC_two hα hα) (memLp_DkernelC_two hα hβ) (memLp_DkernelC_two hβ hα) (memLp_DkernelC_two hβ hβ)
  have ha1 : 0 < 1+α := by linarith
  have hb1 : 0 < 1+β := by linarith
  let H := fun (z : ContourSpace) n => Hcontour ha1 hb1 n z
  let A := fun z => quadForm M (H z) (charFactorNat N)
  let B := fun z => ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n N),
        (ArithmeticFunction.vonMangoldt n : ℂ)^2 / (n:ℂ) * H z n * starRingEnd ℂ (H z n)
  have hH (n : ℕ) : Continuous (fun z => H z n) := continuous_Hcontour _ _ _
  have hA : Continuous A := continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ =>
    (((continuous_const.mul (hH m)).mul (Complex.continuous_conj.comp (hH n))).mul continuous_const)
  have hB : Continuous B := continuous_finsetSum _ fun n _ =>
    (continuous_const.mul (hH n)).mul (Complex.continuous_conj.comp (hH n))
  let Z := {z : ContourSpace | P z = A z ∧ -D z = B z}
  have hZ : IsClosed Z := (isClosed_eq hP hA).inter (isClosed_eq hD.neg hB)
  have hres : v ∈ Z := by
    apply contour_fourier_band_induction (α := α) (β := β) hZ _ v ha hb
    intro z Φ Ψ hsΦ hsΨ hbΦ hbΨ eΦ eΨ
    let g : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
    have eP := repP z g eΦ eΨ
    have eD := repD z g eΦ eΨ
    have heH {n : ℕ} (hn : 0 < n) : H z n = HcontourAt (conjContour g) α β n :=
      congrArg₂ (·+·) (Hline_eq_HlineAt_conj ha1 hn _ eΦ) (Hline_eq_HlineAt_conj hb1 hn _ eΨ)
    obtain ⟨_,_,evP,evD⟩ := PD_formulas_of_densities (N := N) hα hβ hΞ hcut hsΦ hsΨ hbΦ hbΨ
    change P z = A z ∧ -D z = B z
    refine ⟨(eP.trans evP).trans ?_, ((congrArg Neg.neg eD).trans evD).trans ?_⟩
    · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      rw [← heH (Finset.mem_Icc.mp hm).1, ← heH (Finset.mem_Icc.mp hn).1]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [← heH (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1]
  exact ⟨(repP v h h1 h2).symm.trans hres.1, (congrArg Neg.neg (repD v h h1 h2)).symm.trans hres.2⟩

/-- Theorem 3.1 below the half-band threshold, for all Fourier-band-limited
L² contour pairs. The positive diagonal sum is written with its exact finite cutoff. -/
theorem PD_diagonal_on_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ < (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    let H := fun n => Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n v
    TquadFormKernel (Pkernel N) α β h = -DquadForm N α β h ∧
      -DquadForm N α β h = ∑ n ∈ (Finset.Icc 1 ⌊Real.exp Ξ⌋₊).filter (fun n => Nat.Coprime n N),
        (ArithmeticFunction.vonMangoldt n : ℂ)^2 / (n:ℂ) * H n * starRingEnd ℂ (H n) := by
  have hMN : 2*⌊Real.exp Ξ⌋₊ < N := by
    have hr : 2*(⌊Real.exp Ξ⌋₊ : ℝ) < N := by linarith [Nat.floor_le (Real.exp_pos Ξ).le]
    exact_mod_cast hr
  obtain ⟨hP,hD⟩ := PD_formulas_on_fourier_band (N := N) hα hβ hΞ (Nat.lt_floor_add_one _) v h h1 h2 ha hb
  exact ⟨((hP.trans (quadForm_diagonal (Nat.pos_of_ne_zero (NeZero.ne N)) hMN _)).trans hD.symm),hD⟩

/-- The arithmetic contour functional vanishes above the band for every L²
representative, with support interpreted using the unitary L² Fourier transform. -/
theorem Hcontour_eq_zero_above_fourier_band {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (v : ContourSpace)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    {n : ℕ} (hn : Real.exp Ξ < n) :
    Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n v = 0 := by
  have hn0 : 0 < n := by exact_mod_cast (Real.exp_pos Ξ).trans hn
  apply contour_fourier_band_induction (α := α) (β := β)
    (Z := {z | Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n z = 0})
    (isClosed_eq (continuous_Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n) continuous_const) _ v ha hb
  intro z Φ Ψ hsΦ hsΨ hbΦ hbΨ eΦ eΨ
  have hz {σ : ℝ} (hσ : 0 < σ) {G : ℝ → ℂ} (hGs : ContDiff ℝ (⊤ : ℕ∞) G)
      (hGb : ∀ x, bandRadius Ξ < |x| → G x = 0) (f : Lp ℂ 2 (volume : Measure ℝ))
      (he : ⇑f =ᵐ[volume] fun t => holBand G (onLine σ t)) : Hline (by linarith : 0 < 1+σ) n f = 0 := by
    have hc := HasCompactSupport.intro (f := G) (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
      isCompact_Icc (fun t ht => hGb t (lt_of_not_ge fun h => ht (abs_le.mp h)))
    rw [Hline_eq_HlineAt_conj _ hn0 f he,HlineAt_eq_Hweighted]
    exact Hweighted_eq_zero_of_integrable (by linarith) (integrable_conj (holBand_integrable_line hc hGs σ))
      (FourierSupported_conj (holBand_fourierSupported_line hc hGs hΞ hGb σ)) hn
  change Hline _ n z.1 + Hline _ n z.2 = 0
  rw [hz hα hsΦ hbΦ z.1 eΦ,hz hβ hsΨ hbΨ z.2 eΨ,add_zero]

/-- Theorem 3.1 with the unrestricted arithmetic sum of the paper. Coprimality
is encoded by a zero coefficient at integers not coprime to N. -/
theorem PD_diagonal_tsum_on_fourier_band {N : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hband : Real.exp Ξ < (N:ℝ)/2)
    (v : ContourSpace) (h : ContourFun) (h1 : ⇑v.1 =ᵐ[volume] h.1) (h2 : ⇑v.2 =ᵐ[volume] h.2)
    (ha : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.1 : Lp ℂ 2 (volume : Measure ℝ)) x = 0)
    (hb : ∀ᵐ x ∂volume, bandRadius Ξ < |x| → (𝓕 v.2 : Lp ℂ 2 (volume : Measure ℝ)) x = 0) :
    let H := fun n => Hcontour (by linarith : 0 < 1+α) (by linarith : 0 < 1+β) n v
    TquadFormKernel (Pkernel N) α β h = -DquadForm N α β h ∧ -DquadForm N α β h =
      ∑' n : ℕ, if Nat.Coprime n N then (ArithmeticFunction.vonMangoldt n : ℂ)^2 / (n:ℂ) *
        H n * starRingEnd ℂ (H n) else 0 := by
  obtain ⟨he,hd⟩ := PD_diagonal_on_fourier_band (N := N) hα hβ hΞ hband v h h1 h2 ha hb
  refine ⟨he,hd.trans ?_⟩
  rw [Finset.sum_filter]
  symm
  apply tsum_eq_sum_Icc_of_zero
  · simp
  · intro n hn
    have hx : Real.exp Ξ < (n:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hn)
    simp [Hcontour_eq_zero_above_fourier_band hα hβ hΞ v ha hb hx]

end BandCollapse
