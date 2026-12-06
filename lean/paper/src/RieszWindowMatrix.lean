import RieszWindowForm
import IntJ

/-! # Mixed correlations of smooth physical windows -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology
namespace BandCollapse

private def overlap (J : ℝ → ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ u, f u * starRingEnd ℂ (g (J u))

/-- Two translates and the reflected correlation for two distinct windows. -/
def mixedWindowModel (f g : ℝ → ℂ) (k : ℝ) : ℂ :=
  overlap (·+k) f g + starRingEnd ℂ (overlap (·+k) g f) - overlap (k-·) f g

theorem mixedWindowModel_self (v : ℝ → ℂ) (k : ℝ) :
    mixedWindowModel v v k = (windowModel v k : ℂ) := by
  have hc (J : ℝ → ℝ) : starRingEnd ℂ (overlap J v v) =
      ∫ u, starRingEnd ℂ (v u)*v (J u) := by
    unfold overlap
    rw [← integral_conj]
    simp only [map_mul,starRingEnd_self_apply]
  have hr : starRingEnd ℂ (overlap (k-·) v v) = overlap (k-·) v v := by
    rw [hc,overlap]
    let H := fun u : ℝ => v u * starRingEnd ℂ (v (k-u))
    calc
      _ = ∫ u : ℝ, H (k-u) := by
        apply integral_congr_ae; filter_upwards with u
        dsimp [H]; rw [sub_sub_cancel]; ring
      _ = ∫ u : ℝ, H u := by
        simp only [sub_eq_add_neg]
        calc
          _ = ∫ u : ℝ, H (-u) := by
            simpa only [neg_add_rev,neg_neg] using
              (integral_add_right_eq_self (fun x : ℝ => H (-x)) (-k) (μ := volume))
          _ = _ := integral_neg_eq_self H volume
  unfold windowModel mixedWindowModel
  rw [← hc,← hc]
  have hi := congrArg Complex.im hr
  simp only [Complex.conj_im] at hi
  apply Complex.ext <;> simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> linarith

/-- A linear combination of two physical windows. -/
def windowMix (f g : ℝ → ℂ) (c : ℂ) (u : ℝ) : ℂ := f u + c*g u

private theorem overlap_mix {J : ℝ → ℝ} (hJ : Continuous J)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) (c : ℂ) :
    overlap J (windowMix f g c) (windowMix f g c) =
      overlap J f f + starRingEnd ℂ c*overlap J f g +
      c*overlap J g f + c*starRingEnd ℂ c*overlap J g g := by
  let A := fun (p q : ℝ → ℂ) (x : ℝ) => p x * starRingEnd ℂ (q (J x))
  have hi {p q : ℝ → ℂ} (hp : Continuous p) (hq : Continuous q) (hs : HasCompactSupport p) :
      Integrable (A p q) := (hp.mul (Complex.continuous_conj.comp (hq.comp hJ))).integrable_of_hasCompactSupport
        (hs.mul_right (f' := fun x => starRingEnd ℂ (q (J x))))
  have h (x : ℝ) : windowMix f g c x * starRingEnd ℂ (windowMix f g c (J x)) =
      A f f x + starRingEnd ℂ c*A f g x + c*A g f x + (c*starRingEnd ℂ c)*A g g x := by
    simp only [windowMix,A,map_add,map_mul]; ring
  unfold overlap
  simp_rw [h]
  have h1 := (hi hf hg hsf).const_mul (starRingEnd ℂ c)
  have h2 := (hi hg hf hsg).const_mul c
  have h3 := (hi hg hg hsg).const_mul (c*starRingEnd ℂ c)
  have t1 : Integrable (fun x => A f f x + starRingEnd ℂ c*A f g x) := (hi hf hf hsf).add h1
  have t2 : Integrable (fun x => A f f x + starRingEnd ℂ c*A f g x + c*A g f x) := t1.add h2
  rw [integral_add t2 h3,integral_add t1 h2,integral_add (hi hf hf hsf) h1]
  simp only [integral_const_mul,A]

theorem mixedWindowModel_mix {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) (c : ℂ) (k : ℝ) :
    mixedWindowModel (windowMix f g c) (windowMix f g c) k =
      mixedWindowModel f f k + starRingEnd ℂ c*mixedWindowModel f g k +
      c*mixedWindowModel g f k + c*starRingEnd ℂ c*mixedWindowModel g g k := by
  simp only [mixedWindowModel,overlap_mix (show Continuous (·+k) by fun_prop) hf hg hsf hsg,
    overlap_mix (show Continuous (k-·) by fun_prop) hf hg hsf hsg,map_add,map_mul,starRingEnd_self_apply]
  ring

private def polarValue (c A B C D : ℂ) : ℂ :=
  A + starRingEnd ℂ c*B + c*C + c*starRingEnd ℂ c*D

private theorem polarValue_mul (w c A B C D : ℂ) :
    w*polarValue c A B C D = polarValue c (w*A) (w*B) (w*C) (w*D) := by unfold polarValue; ring

private theorem sum_polarValue {ι : Type*} (S : Finset ι) (c : ℂ) (A B C D : ι → ℂ) :
    (∑ i ∈ S, polarValue c (A i) (B i) (C i) (D i)) =
      polarValue c (∑ i ∈ S, A i) (∑ i ∈ S, B i) (∑ i ∈ S, C i) (∑ i ∈ S, D i) := by
  simp only [polarValue,Finset.sum_add_distrib,Finset.mul_sum]

private theorem windowArithmetic_mix (N M : ℕ) (f g : ℝ → ℂ) (c : ℂ) :
    windowArithmetic N M (windowMix f g c) (windowMix f g c) =
      polarValue c (windowArithmetic N M f f) (windowArithmetic N M f g)
        (windowArithmetic N M g f) (windowArithmetic N M g g) := by
  let A := fun (f g : ℝ → ℂ) (p : ℕ × ℕ) =>
    (ArithmeticFunction.vonMangoldt p.1 : ℂ)*(ArithmeticFunction.vonMangoldt p.2 : ℂ)*
      starRingEnd ℂ (g ((p.1:ℝ)/N))*f ((p.2:ℝ)/N)*charFactorNat N p.1 p.2
  have h (p : ℕ × ℕ) : A (windowMix f g c) (windowMix f g c) p =
      polarValue c (A f f p) (A f g p) (A g f p) (A g g p) := by
    simp only [A,windowMix,polarValue,map_add,map_mul]; ring
  change (N:ℂ)⁻¹*(∑ p ∈ quantitativePairs N M, A _ _ p) = _
  simp_rw [h]
  rw [sum_polarValue,polarValue_mul]
  rfl

/-- Finite sesquilinear form in physical coordinates, before indexing the
congruence classes by their positive shifts. -/
def physicalWindowForm (N M K : ℕ) (f g : ℝ → ℂ) : ℂ :=
  windowArithmetic N M f g -
    ∑ k ∈ Finset.range K, (singularSeries ((k+1)*N):ℂ)*mixedWindowModel f g (k+1)

private theorem physicalWindowForm_mix (N M K : ℕ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) (c : ℂ) :
    physicalWindowForm N M K (windowMix f g c) (windowMix f g c) =
      polarValue c (physicalWindowForm N M K f f) (physicalWindowForm N M K f g)
        (physicalWindowForm N M K g f) (physicalWindowForm N M K g g) := by
  have hm (k : ℕ) : mixedWindowModel (windowMix f g c) (windowMix f g c) (k+1) =
      polarValue c (mixedWindowModel f f (k+1)) (mixedWindowModel f g (k+1))
        (mixedWindowModel g f (k+1)) (mixedWindowModel g g (k+1)) :=
    mixedWindowModel_mix hf hg hsf hsg c _
  unfold physicalWindowForm
  rw [windowArithmetic_mix]
  simp_rw [hm,polarValue_mul]
  rw [sum_polarValue]
  unfold polarValue
  ring

private theorem polarValue_unique {A B C D A' B' C' D' : ℂ}
    (h : ∀ c, polarValue c A B C D = polarValue c A' B' C' D') : B = B' := by
  have h1 := h 1
  have hn := h (-1)
  have hi := h Complex.I
  have hj := h (-Complex.I)
  simp only [polarValue,map_neg,map_one,Complex.conj_I,neg_neg] at h1 hn hi hj
  linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring)) (h1-hn+Complex.I*(hi-hj))/4

private theorem appendixProfile_mix {Ξ : ℝ} {f g : ℝ → ℂ}
    (hf : AppendixProfile Ξ f) (hg : AppendixProfile Ξ g) (c : ℂ) :
    AppendixProfile Ξ (windowMix f g c) := by
  refine ⟨hf.smooth.add (contDiff_const.mul hg.smooth), HasCompactSupport.intro (K := Set.Icc (-Ξ) Ξ) isCompact_Icc (fun u hu => by
    have ht : Ξ < |u| := lt_of_not_ge (fun h => hu (abs_le.mp h))
    simp [windowMix,hf.support u ht,hg.support u ht]), ?_⟩
  intro u hu
  simp [windowMix,hf.support u hu,hg.support u hu]

private theorem Lplus_mix {Ξ α β : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (c : ℂ) (x : ℝ) :
    Lplus Ξ α β (windowMix f g c) x = Lplus Ξ α β f x + c*Lplus Ξ α β g x := by
  let W := fun (σ y : ℝ) => (Real.exp ((1+2*σ)*y):ℂ)
  have hw (σ : ℝ) : Continuous (W σ) := by dsimp [W]; fun_prop
  have eqI (σ : ℝ) : (∫ y in Set.Icc (-Ξ) (min Ξ (-Real.log x)), windowMix f g c y*W σ y) =
      (∫ y in Set.Icc (-Ξ) (min Ξ (-Real.log x)), f y*W σ y) +
      c*(∫ y in Set.Icc (-Ξ) (min Ξ (-Real.log x)), g y*W σ y) := by
    simp only [windowMix,add_mul,mul_assoc]
    have hi {p : ℝ → ℂ} (hp : Continuous p) :
        IntegrableOn (fun y => p y * W σ y) (Set.Icc (-Ξ) (min Ξ (-Real.log x))) :=
      (hp.mul (hw σ)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add (hi hf) ((hi hg).const_mul c),integral_const_mul]
  unfold Lplus
  change _ * (∑ σ ∈ ({α,β} : Finset ℝ), ∫ y in _, windowMix f g c y*W σ y) = _
  simp_rw [eqI]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  dsimp [W]; ring

private theorem UH_mix {Ξ : ℝ} {f g : ℝ → ℂ} (hf : AppendixProfile Ξ f) (hg : AppendixProfile Ξ g)
    (c s : ℂ) : UH (windowMix f g c) s = UH f s + c*UH g s := by
  let W := fun y : ℝ => Complex.exp (s*y)
  have hw : Continuous W := by dsimp [W]; fun_prop
  have hi {p : ℝ → ℂ} (hp : AppendixProfile Ξ p) : Integrable (fun y => p y*W y) :=
    (hp.smooth.continuous.mul hw).integrable_of_hasCompactSupport (hp.compact.mul_right (f' := W))
  unfold UH
  simp only [windowMix,add_mul,mul_assoc]
  rw [integral_add (hi hf) ((hi hg).const_mul c),integral_const_mul]
  ring

private theorem contour_memLp_of_profile {Ξ α β : ℝ} {p : ℝ → ℂ} (hp : AppendixProfile Ξ p) :
    MemLp (appendixContour α β p).1 2 volume ∧ MemLp (appendixContour α β p).2 2 volume := by
  have hm : MemLp p 2 (volume : Measure ℝ) := hp.smooth.continuous.memLp_of_hasCompactSupport hp.compact
  have line (σ : ℝ) : MemLp (fun t => holBand (appendixDensity p) (onLine σ t)) 2 volume :=
    (memLp_congr_ae (bandLineL2_ae (σ := σ) (hm.toLp _) hm.coeFn_toLp
      (Filter.Eventually.of_forall hp.support))).1 (Lp.memLp _)
  exact ⟨line α,line β⟩

/-- The residual matrix element for two complex physical windows supported
in a common positive compact interval and reconstructed by band profiles. -/
theorem contourMatrix_physical_windows {N M K : ℕ} [NeZero N] {α β Ξ b : ℝ} {p q f g : ℝ → ℂ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (hΞ : 0 ≤ Ξ) (hcut : Real.exp Ξ < (M:ℝ)+1) (hK : 2*b < (K:ℝ)+1)
    (hp : AppendixProfile Ξ p) (hq : AppendixProfile Ξ q)
    (hf : Continuous f) (hg : Continuous g) (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hfb : ∀ u, f u ≠ 0 → 0 < u ∧ u ≤ b) (hgb : ∀ u, g u ≠ 0 → 0 < u ∧ u ≤ b)
    (hLf : ∀ x, 0 < x → Lplus Ξ α β p x = (Real.sqrt (x/N) : ℂ)*f (x/N))
    (hLg : ∀ x, 0 < x → Lplus Ξ α β q x = (Real.sqrt (x/N) : ℂ)*g (x/N)) :
    contourMatrix (kernel N (KNc N)) α β (appendixContour α β p) (appendixContour α β q) =
      physicalWindowForm N M K f g := by
  let k := kernel N (KNc N)
  let F := appendixContour α β p
  let G := appendixContour α β q
  have strip {σ : ℝ} (h : σ ∈ ({α,β}:Finset ℝ)) : 0 < σ ∧ σ < 1/2 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h
    · rw [h]; exact ⟨hα,hα'⟩
    · rw [h]; exact ⟨hβ,hβ'⟩
  have hs := fun σ h τ h' => memLp_residualKernel_two (N := N) (strip (σ := σ) h).1 (strip (σ := τ) h').1
    (strip h).2 (strip h').2
  apply polarValue_unique (A := TquadFormKernel k α β F) (C := contourMatrix k α β G F)
    (D := TquadFormKernel k α β G) (A' := physicalWindowForm N M K f f)
    (C' := physicalWindowForm N M K g f) (D' := physicalWindowForm N M K g g)
  intro c
  have he : appendixContour α β (windowMix p q c) = contourMix F G c := by
    apply Prod.ext <;> funext t <;>
      simp only [F,G,appendixContour,contourMix,holBand_appendixDensity_eq_UH,UH_mix hp hq]
  have hv (u : ℝ) (hu : windowMix f g c u ≠ 0) : 0 < u ∧ u ≤ b := by
    by_cases hx : f u = 0
    · apply hgb u; intro hg; exact hu (by simp [windowMix,hx,hg])
    exact hfb u hx
  have L (x : ℝ) (hx : 0 < x) : Lplus Ξ α β (windowMix p q c) x =
      (Real.sqrt (x/N) : ℂ)*windowMix f g c (x/N) := by
    rw [Lplus_mix hp.smooth.continuous hq.smooth.continuous,hLf x hx,hLg x hx,windowMix]
    ring
  have hdiag := residual_form_of_window hN hα hβ hα' hβ' hab hΞ hcut (appendixProfile_mix hp hq c)
    (fun u hu => by by_contra hn; exact (hv u hn).1.not_ge hu) L
  rw [windowModel_tsum_eq_finite hv hK] at hdiag
  rw [← physicalWindowForm_mix N M K hf hg hsf hsg c]
  change TquadFormKernel k α β F + _ * contourMatrix k α β F G + _ * contourMatrix k α β G F +
    _ * TquadFormKernel k α β G = _
  rw [← contourMatrix_mix_expansion k hs (contour_memLp_of_profile hp) (contour_memLp_of_profile hq),← he]
  simpa only [k,TquadForm_eq_kernel,physicalWindowForm,mixedWindowModel_self] using hdiag

/-- Nonzero values of a continuous window lie strictly between the
endpoints of any closed interval supporting it. -/
theorem window_mem_open_of_ne_zero {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ u, u ∉ Set.Icc a b → f u = 0) {u : ℝ} (hu : f u ≠ 0) : u ∈ Set.Ioo a b := by
  have h : Function.support f ⊆ Set.Icc a b := fun x hx => by by_contra hn; exact hx (hs x hn)
  rw [← interior_Icc]
  exact (interior_mono h) (hf.isOpen_support.interior_eq.symm ▸ (show u ∈ Function.support f from hu))

private theorem overlap_real (J f g : ℝ → ℝ) :
    overlap J (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) = ((∫ u, f u*g (J u) : ℝ):ℂ) := by
  unfold overlap
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal]

/-- The cross correlation reduces to the signed translate-minus-reflection
integral for ordered disjoint real windows at every nonnegative shift. -/
theorem mixedWindowModel_eq_Jfun {af bf ag bg k : ℝ} {f g : ℝ → ℝ} (hk : 0 ≤ k)
    (hsep : bf < ag) (hf : Continuous f) (hg : Continuous g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    mixedWindowModel (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) k = (Jfun f g k:ℂ) := by
  have hv (u : ℝ) : g u * f (u+k) = 0 := by
    by_cases h : g u = 0
    · simp [h]
    rw [hsf _ (fun h' => by linarith [h'.2,(window_mem_open_of_ne_zero hg hsg h).1]),mul_zero]
  have hs := HasCompactSupport.intro (f := f) (K := Set.Icc af bf) isCompact_Icc hsf
  have hi {J : ℝ → ℝ} (hJ : Continuous J) : Integrable (fun u => f u*g (J u)) :=
    (hf.mul (hg.comp hJ)).integrable_of_hasCompactSupport (hs.mul_right (f' := fun u => g (J u)))
  simp only [mixedWindowModel,overlap_real,funext hv,integral_zero,Complex.ofReal_zero,map_zero,add_zero]
  rw [Jfun]
  simp_rw [mul_sub]
  rw [integral_sub (hi (J := (·+k)) (by fun_prop)) (hi (J := (k-·)) (by fun_prop)),Complex.ofReal_sub]

theorem Jfun_eq_zero_of_large_shift {af bf ag bg k : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < af) (hk : bf+bg ≤ k) (hf : Continuous f) (hg : Continuous g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    Jfun f g k = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with u
  by_cases h : f u = 0
  · simp [h]
  have hu := window_mem_open_of_ne_zero hf hsf h
  have h1 : g (u+k) = 0 := by by_contra hn; linarith [hu.1,hu.2,(window_mem_open_of_ne_zero hg hsg hn).2]
  have h2 : g (k-u) = 0 := by by_contra hn; linarith [hu.2,(window_mem_open_of_ne_zero hg hsg hn).2]
  simp [h1,h2]

private theorem range_eq_modelSum {N K L : ℕ} {J : ℝ → ℝ}
    (hKL : L ≤ K) (h : ∀ j : ℕ, L < j → J j = 0) :
    (∑ k ∈ Finset.range K, (singularSeries ((k+1)*N):ℂ)*(J (k+1):ℂ)) = (modelSum N L (fun j => J j):ℂ) := by
  let F := fun k : ℕ => (singularSeries (k*N):ℂ)*(J k:ℂ)
  simp_rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]
  change (∑ k ∈ Finset.range K, F (k+1)) = _
  have ht := Finset.sum_subset (Finset.range_mono hKL) (f := fun k => F (k+1)) (by
    intro k _ hk
    have hlt : L < k+1 := by simp only [Finset.mem_range,not_lt] at hk; omega
    unfold F; rw [h _ hlt,Complex.ofReal_zero,mul_zero])
  rw [← ht]
  unfold modelSum
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  change (∑ k ∈ Finset.range L, F (k+1)) = ∑ k ∈ Finset.Icc 1 L, F k
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- The actual matrix element of the continued residual operator for two
real Riesz windows. The model has the strict cutoff of Theorem 6.1. -/
theorem residual_matrix_riesz_windows {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ} {f g : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    let p := fun y => (rieszAngularProfile N α β f y : ℂ)
    let q := fun y => (rieszAngularProfile N α β g y : ℂ)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Ξ ≥ B,
      contourMatrix (kernel N (KNc N)) α β
        (fun t => UH p (onLine α t),fun t => UH p (onLine β t))
        (fun t => UH q (onLine α t),fun t => UH q (onLine β t)) =
      windowArithmetic N ⌊Real.exp Ξ⌋₊ (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) -
        (modelSum N (⌈bf+bg⌉₊-1) (fun j => Jfun f g j):ℂ) := by
  dsimp only
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨B,hB,H⟩ := exists_riesz_window_band hn ha hab hf hsf
  obtain ⟨C,_,H'⟩ := exists_riesz_window_band hn (ha.trans (hfa.trans_lt hsep)) hab hg hsg
  refine ⟨max B C,hB.trans (le_max_left ..),fun Ξ hΞ => ?_⟩
  obtain ⟨hp,hpL⟩ := H Ξ ((le_max_left ..).trans hΞ)
  obtain ⟨hq,hqL⟩ := H' Ξ ((le_max_right ..).trans hΞ)
  let L := ⌈bf+bg⌉₊-1
  let K := max L ⌊2*bg⌋₊
  have hK : 2*bg < (K:ℝ)+1 := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
    exact_mod_cast Nat.add_le_add_right (le_max_right L ⌊2*bg⌋₊) 1)
  have support {a b : ℝ} {v : ℝ → ℝ} (hs : ∀ u, u ∉ Set.Icc a b → v u = 0) :
      HasCompactSupport (fun u => (v u:ℂ)) := HasCompactSupport.intro (K := Set.Icc a b) isCompact_Icc
        (fun u hu => by simp [hs u hu])
  have bound {a b : ℝ} {v : ℝ → ℝ} (hs : ∀ u, u ∉ Set.Icc a b → v u = 0)
      (ha : 0 < a) (hb : b ≤ bg) (u : ℝ) (hu : (v u:ℂ) ≠ 0) : 0 < u ∧ u ≤ bg := by
    have h : u ∈ Set.Icc a b := by by_contra h; exact hu (by simp [hs u h])
    exact ⟨ha.trans_le h.1,h.2.trans hb⟩
  have eqM := contourMatrix_physical_windows hN hα hβ hα' hβ' hab
    ((hB.trans (le_max_left ..)).trans hΞ) (Nat.lt_floor_add_one _) hK hp hq
    (Complex.continuous_ofReal.comp hf.continuous) (Complex.continuous_ofReal.comp hg.continuous)
    (support hsf) (support hsg) (bound hsf ha (hsep.le.trans hgb))
    (bound hsg (ha.trans (hfa.trans_lt hsep)) le_rfl) hpL hqL
  simp only [appendixContour, holBand_appendixDensity_eq_UH,physicalWindowForm] at eqM
  rw [eqM]
  congr 1
  have eqJ (k : ℕ) := mixedWindowModel_eq_Jfun (by positivity : 0 ≤ (k:ℝ)+1) hsep hf.continuous hg.continuous hsf hsg
  change (∑ k ∈ Finset.range K, (singularSeries ((k+1)*N):ℂ)*mixedWindowModel (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) ((k:ℝ)+1)) = _
  simp_rw [eqJ]
  apply range_eq_modelSum (le_max_left ..)
  intro j hj
  have hn : ⌈bf+bg⌉₊ ≤ j := by dsimp [L] at hj; omega
  exact Jfun_eq_zero_of_large_shift ha ((Nat.le_ceil _).trans (by exact_mod_cast hn)) hf.continuous hg.continuous hsf hsg

end BandCollapse
