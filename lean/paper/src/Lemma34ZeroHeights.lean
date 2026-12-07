import Lemma34Canonical
import Lemma34LDerivTwo

/-! # The imaginary parts of the zeros of an odd primitive L-function in both directions -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Complex ArithmeticFunction Filter
open scoped Topology
namespace BandCollapse

private lemma gammaTerm_re (t : ℝ) (j : ℕ) :
    (1/((2:ℂ)+j)-1/(2+(t:ℂ)*I+j)).re =
      1/(2+(j:ℝ)) - (2+j)/((2+j)^2+t^2) := by
  have hreal : (1/((2:ℂ)+j)).re = 1/(2+(j:ℝ)) := by
    simpa only [ofReal_one,ofReal_add,ofReal_ofNat,ofReal_natCast,ofReal_re] using
      congrArg Complex.re (Complex.ofReal_div 1 (2+(j:ℝ))).symm
  rw [sub_re,hreal,one_div (2+(t:ℂ)*I+j),inv_re]
  norm_num [normSq_apply,pow_two]

/-- The real digamma difference grows on both vertical rays. This lower bound comes
from retaining a harmonic prefix of a series all of whose real terms are nonnegative. -/
theorem gammaLogDeriv_re_harmonic (k : ℕ) {t : ℝ} (ht : (k:ℝ)+2 ≤ |t|) :
    (harmonic k : ℝ)/4 ≤ (GammaLogDeriv (2+(t:ℂ)*I)-GammaLogDeriv 2).re := by
  let f (j : ℕ) := (1/((2:ℂ)+j)-1/(2+(t:ℂ)*I+j)).re
  have hs : HasSum f (GammaLogDeriv (2+(t:ℂ)*I)-GammaLogDeriv 2).re :=
    Complex.hasSum_re (Gamma_logDeriv_difference_hasSum (by simp : 0 < (2+(t:ℂ)*I).re) (by norm_num))
  have hnon (j : ℕ) : 0≤f j := by
    rw [show f j = _ from gammaTerm_re t j]
    have x : 0 < 2+(j:ℝ) := by positivity
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) x).mpr
    nlinarith [sq_nonneg t]
  have hlo (j : ℕ) (hj : j∈Finset.range k) : ((j:ℝ)+1)⁻¹/4 ≤ f j := by
    rw [show f j = _ from gammaTerm_re t j]
    have hjk : (j:ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hsq := sq_le_sq' (by linarith [abs_nonneg t] : -|t| ≤ (2:ℝ)+j) (by linarith : (2:ℝ)+j ≤ |t|)
    rw [sq_abs] at hsq
    have x : 0 < (2:ℝ)+j := by positivity
    have d : 0 < ((2:ℝ)+j)^2+t^2 := by positivity
    have small : (2+(j:ℝ))/((2+j)^2+t^2) ≤ 1/(2*(2+j)) := by
      apply (div_le_div_iff₀ d (by positivity)).mpr
      nlinarith
    have frac : ((j:ℝ)+1)⁻¹/4 ≤ 1/(2*(2+j)) := by
      calc
        _ = 1/(4*((j:ℝ)+1)) := by rw [one_div, mul_inv_rev, div_eq_mul_inv]
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have eq : 1/((2:ℝ)+j)-1/(2*(2+j))=1/(2*(2+j)) := by field_simp; ring
    linarith
  calc
    _ = ∑ j ∈ Finset.range k, ((j:ℝ)+1)⁻¹/4 := by simp [harmonic, Finset.sum_div]
    _ ≤ ∑ j ∈ Finset.range k, f j := Finset.sum_le_sum hlo
    _ ≤ _ := hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun j _ => hnon j)

/-- On the whole line Re(s)=3 the absolutely convergent Euler series bounds
the logarithmic derivative independently of height and of the character. -/
private theorem logDeriv_line_three_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) : ‖logDeriv χ.LFunction (3+(t:ℂ)*I)‖ ≤
      ∑' n : ℕ, (vonMangoldt n : ℝ)/(n:ℝ)^2 := by
  let z := (3:ℂ)+(t:ℂ)*I
  have hz : z.re=3 := by simp [z]
  have hs := summable_vonMangoldt_mul_chi χ (s := z) (by rw [hz]; norm_num)
  have h := logDerivEulerExpansion χ z (by rw [hz]; norm_num)
  change ‖logDeriv χ.LFunction z‖ ≤ _
  rw [h,norm_neg]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  apply hs.norm.tsum_le_tsum _ summable_vonMangoldt_div_sq
  intro n
  by_cases hn : n=0
  · simp [hn]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hden : ‖(n:ℂ)^z‖ = (n:ℝ)^3 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp, hz]
    norm_num
  rw [norm_div,norm_mul,hden]
  have hm : ‖(vonMangoldt n:ℂ)‖ = (vonMangoldt n:ℝ) := by
    simp
  rw [hm]
  apply div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hp1)]

/-- The real part of the completed logarithmic derivative tends to infinity with
absolute height on Re(s)=3. Its L-factor stays bounded and its Gamma factor grows. -/
theorem completedLogDeriv_re_large {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ.Odd) (B : ℝ) :
    ∃ k : ℕ, ∀ t : ℝ, (k:ℝ)+2 ≤ |t| →
      B < (logDeriv (completedL χ) (3+(2*t:ℝ)*I)).re := by
  let M := ∑' n : ℕ, (vonMangoldt n:ℝ)/(n:ℝ)^2
  let c := (Complex.log (d:ℂ)-Complex.log (Real.pi:ℂ)).re/2
  let g := (GammaLogDeriv 2).re
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (8*(B+M-c-g/2)))
  have hklog : 8*(B+M-c-g/2) < Real.log (k+1:ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith)
  have hhar := log_add_one_le_harmonic k
  push_cast at hhar
  refine ⟨k,fun t ht => ?_⟩
  let z : ℂ := 3+(2*t:ℝ)*I
  have hz : z.re=3 := by simp [z]
  have hv := completedL_logDeriv_odd χ hχ
    (show 0<z.re by rw [hz]; norm_num)
    (χ.LFunction_ne_zero_of_one_le_re (Or.inl (odd_character_ne_one χ hχ)) (by rw [hz]; norm_num))
  have he : (z+1)/2=2+(t:ℂ)*I := by dsimp [z]; push_cast; ring
  rw [he] at hv
  have hg := gammaLogDeriv_re_harmonic k ht
  rw [sub_re] at hg
  have hl := (neg_le_abs (logDeriv χ.LFunction z).re).trans (abs_re_le_norm _)
  have hu : ‖logDeriv χ.LFunction z‖ ≤ M := logDeriv_line_three_le χ (2*t)
  change B < (logDeriv (completedL χ) z).re
  rw [hv]
  simp only [add_re,div_ofNat_re]
  change B < (logDeriv χ.LFunction z).re + c + (GammaLogDeriv (2+(t:ℂ)*I)).re / 2
  dsimp only [g] at hklog
  linarith

private theorem resolvent_re_mono_distance (ρ : ℂ) (hρ : ρ.re < 1) (s t : ℝ)
    (h : |s-ρ.im| ≤ |t-ρ.im|) : (1/(3+(t:ℂ)*I-ρ)).re ≤ (1/(3+(s:ℂ)*I-ρ)).re := by
  have hx : 0<3-ρ.re := by linarith
  have form (u : ℝ) : (1/(3+(u:ℂ)*I-ρ)).re =
      (3-ρ.re)/((3-ρ.re)^2+(u-ρ.im)^2) := by
    rw [one_div, inv_re]
    norm_num [normSq_apply,pow_two]
  rw [form,form]
  apply div_le_div_of_nonneg_left hx.le (by positivity)
  have hsq := sq_le_sq' ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) h
  simpa only [sq_abs, add_le_add_iff_left] using (show (3-ρ.re)^2+|s-ρ.im|^2 ≤ (3-ρ.re)^2+|t-ρ.im|^2 from add_le_add_right hsq _)

/-- An increase in the real logarithmic derivative forces at least one zero
to be closer in imaginary part to the new height. -/
private theorem exists_closer_zero {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ.Odd) (hp : χ.IsPrimitive) {s t : ℝ}
    (h : (logDeriv (completedL χ) (3+(s:ℂ)*I)).re < (logDeriv (completedL χ) (3+(t:ℂ)*I)).re) :
    ∃ p : ZeroIndex χ, |t-p.val.1.im| < |s-p.val.1.im| := by
  by_contra! hn
  let z (u : ℝ) : ℂ := 3+(u:ℂ)*I
  have hne := odd_character_ne_one χ hχ
  have H (u : ℝ) : completedL χ (z u) ≠ 0 := by
    intro bad
    have hh := ((completedL_eq_zero_iff χ hne hp _).mp bad).2.1
    norm_num [z] at hh
  have D := completedL_logDerivative_difference χ hne hp (z t) (z s) (H t) (H s)
  change logDeriv (completedL χ) (z t) - logDeriv (completedL χ) (z s) =
    ∑' p : ZeroIndex χ, (1/(z t-p.val.1)-1/(z s-p.val.1)) at D
  have hh := congrArg Complex.re D
  rw [sub_re, Complex.re_tsum (primitive_zero_difference_summable_norm χ hne hp _ _ (H t) (H s)).of_norm] at hh
  have hsum : ∀ p : ZeroIndex χ, (1/(z t-p.val.1)-1/(z s-p.val.1)).re ≤ 0 :=
    fun p => sub_nonpos.mpr (resolvent_re_mono_distance _ p.property.2.1 s t (hn p))
  exact (not_le_of_gt (sub_pos.mpr h)) (hh.trans_le (tsum_nonpos hsum))

/-- The actual zeros of every odd primitive character have unbounded imaginary
parts both above and below. -/
theorem primitive_zero_heights_unbounded {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ.Odd) (hp : χ.IsPrimitive) (T : ℝ) :
    (∃ p : ZeroIndex χ, T < p.val.1.im) ∧ (∃ p : ZeroIndex χ, p.val.1.im < T) := by
  obtain ⟨k,h⟩ := completedLogDeriv_re_large hχ ((logDeriv (completedL χ) (3+(T:ℂ)*I)).re)
  let t : ℝ := |T|+k+3
  have ht : 0<t := by dsimp [t]; positivity
  have h₁ : (k:ℝ)+2 ≤ |t| := by rw [abs_of_pos ht]; dsimp [t]; linarith [abs_nonneg T]
  have htT : T < 2*t := by dsimp [t]; linarith [le_abs_self T,abs_nonneg T,Nat.cast_nonneg (α := ℝ) k]
  have hTt : 2*(-t) < T := by dsimp [t]; linarith [neg_abs_le T,abs_nonneg T,Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨p,hp'⟩ := exists_closer_zero hχ hp (h t h₁)
  obtain ⟨q,hq'⟩ := exists_closer_zero hχ hp (h (-t) (by rwa [abs_neg]))
  constructor
  · refine ⟨p,?_⟩
    by_contra! bad
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)] at hp'
    linarith
  · refine ⟨q,?_⟩
    by_contra! bad
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)] at hq'
    linarith

end BandCollapse
