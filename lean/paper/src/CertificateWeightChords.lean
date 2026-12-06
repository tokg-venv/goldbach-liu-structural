import CertificateCellMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Slope

/-! # Secant enclosures for the Section 7 weights -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

private theorem harmonic_le_test {x y : ℝ} (hx : 0<x) (hy : 0<y) (s : ℝ) :
    x*y/(x+y) ≤ x*s^2+y*(1-s)^2 := by
  apply (div_le_iff₀ (add_pos hx hy)).mpr
  nlinarith only [sq_nonneg ((x+y)*s-y)]

/-- The weight a*b/(a+b), with a=x^p and b=x^q, is concave on the
positive half-line when the two exponents lie in [0,1]. -/
theorem concaveOn_harmonic_powers {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => x^p*x^q/(x^p+x^q)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy u v hu hv huv
  let z := u*x+v*y
  have hz : 0<z := by
    change 0 < u*x+v*y
    rcases hu.eq_or_lt with he|h
    · rw [← he,zero_mul,zero_add]; exact mul_pos (by linarith) hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)
  let s := z^q/(z^p+z^q)
  have he : z^p*s^2+z^q*(1-s)^2 = z^p*z^q/(z^p+z^q) := by
    dsimp only [s]; field_simp [(add_pos (Real.rpow_pos_of_pos hz p) (Real.rpow_pos_of_pos hz q)).ne']; ring
  have hix : x ∈ Set.Ici (0:ℝ) := (show 0<x from hx).le
  have hiy : y ∈ Set.Ici (0:ℝ) := (show 0<y from hy).le
  have hpx := (Real.concaveOn_rpow hp.1 hp.2).2 hix hiy hu hv huv
  have hqx := (Real.concaveOn_rpow hq.1 hq.2).2 hix hiy hu hv huv
  simp only [smul_eq_mul] at hpx hqx ⊢
  change _ ≤ z^p*z^q/(z^p+z^q)
  rw [← he]
  calc
    _ ≤ u*(x^p*s^2+x^q*(1-s)^2)+v*(y^p*s^2+y^q*(1-s)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (harmonic_le_test (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _) s) hu)
        (mul_le_mul_of_nonneg_left (harmonic_le_test (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hy _) s) hv)
    _ = (u*x^p+v*y^p)*s^2+(u*x^q+v*y^q)*(1-s)^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hpx (sq_nonneg _)) (mul_le_mul_of_nonneg_right hqx (sq_nonneg _))

theorem concaveOn_certificate_weight {α β : ℝ} (hα : 2*α ∈ Set.Icc 0 1) (hβ : 2*β ∈ Set.Icc 0 1) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => x^(2*α)/(1+x^(-2*(β-α)))) := by
  apply (concaveOn_harmonic_powers hα hβ).congr
  intro x hx
  change _ = x^(2*α)/(1+x^(-2*(β-α)))
  rw [show -2*(β-α)=2*α-2*β by ring,Real.rpow_sub hx]
  have hb := (Real.rpow_pos_of_pos hx (2*β)).ne'
  rw [show 1+x^(2*α)/x^(2*β)=(x^(2*α)+x^(2*β))/x^(2*β) by field_simp; ring,div_div_eq_mul_div]

/-- On [a,b], the chord underestimates the weight and the preceding
chord, extended beyond a, overestimates it. Endpoints may be enclosures. -/
theorem secant_enclosure_of_concave {W : ℝ → ℝ} (hw : ConcaveOn ℝ (Set.Ioi 0) W)
    {c a b x lc la lb ua : ℝ} (hc : 0<c) (hca : c<a) (hab : a<b)
    (hx : x ∈ Set.Icc a b) (hC : lc ≤ W c) (hA : la ≤ W a) (hB : lb ≤ W b) (hU : W a ≤ ua) :
    (b-x)/(b-a)*la+(x-a)/(b-a)*lb ≤ W x ∧
      W x ≤ ua+(x-a)*((ua-lc)/(a-c)) := by
  have hden := sub_pos.mpr hab
  have hden' := sub_pos.mpr hca
  have hu := div_nonneg (sub_nonneg.mpr hx.2) hden.le
  have hv := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hsum : (b-x)/(b-a)+(x-a)/(b-a)=1 := by field_simp; ring
  have he : (b-x)/(b-a)*a+(x-a)/(b-a)*b=x := by field_simp; ring
  have hl := hw.2 (hc.trans hca) (hc.trans (hca.trans hab)) hu hv hsum
  simp only [smul_eq_mul,he] at hl
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left hA hu) (mul_le_mul_of_nonneg_left hB hv)).trans hl
  · rcases hx.1.eq_or_lt with h|h
    · simpa [← h] using hU
    have hs := hw.slope_anti_adjacent hc (hc.trans (hca.trans h)) hca h
    have hq : (W x-W a)/(x-a) ≤ (ua-lc)/(a-c) := hs.trans
      (div_le_div_of_nonneg_right (sub_le_sub hU hC) hden'.le)
    have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hq
    linarith

/-- The error of replacing sqrt on a positive interval by its chord
is bounded using the endpoint square roots alone. -/
theorem sqrt_chord_error {a b t : ℝ} (ha : 0<a) (hab : a≤b) (ht : t ∈ Set.Icc 0 1) :
    let y := (1-t)*a+t*b
    let l := (1-t)*Real.sqrt a+t*Real.sqrt b
    0 ≤ Real.sqrt y-l ∧ Real.sqrt y-l ≤ (Real.sqrt b-Real.sqrt a)^2/(8*Real.sqrt a) := by
  dsimp only
  let y := (1-t)*a+t*b
  let l := (1-t)*Real.sqrt a+t*Real.sqrt b
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_le_sqrt hab
  have hy : a≤y := by dsimp [y]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)]
  have hl : Real.sqrt a≤l := by dsimp [l]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hsb)]
  have hm := Real.sqrt_le_sqrt hy
  have hl0 := hsa.le.trans hl
  have he : (Real.sqrt y-l)*(Real.sqrt y+l)=t*(1-t)*(Real.sqrt b-Real.sqrt a)^2 := by
    rw [show (Real.sqrt y-l)*(Real.sqrt y+l)=(Real.sqrt y)^2-l^2 by ring,Real.sq_sqrt (ha.le.trans hy)]
    dsimp [y,l]
    nlinarith only [Real.sq_sqrt ha.le,Real.sq_sqrt (ha.le.trans hab),
      congrArg (fun z => t*z) (Real.sq_sqrt ha.le),congrArg (fun z => t*z) (Real.sq_sqrt (ha.le.trans hab))]
  have hp : 0<Real.sqrt y+l := by linarith
  have hn : 0≤Real.sqrt y-l := nonneg_of_mul_nonneg_left (he.symm ▸ mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)) hp
  refine ⟨hn,(le_div_iff₀ (by positivity : 0<8*Real.sqrt a)).mpr ?_⟩
  have hsmall : 4*(t*(1-t))≤1 := by nlinarith [sq_nonneg (2*t-1)]
  have hu := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (Real.sqrt b-Real.sqrt a))
  have hl' := mul_le_mul_of_nonneg_left (show 2*Real.sqrt a ≤ Real.sqrt y+l by linarith) hn
  nlinarith only [hu,he,hl']

end BandCollapse
