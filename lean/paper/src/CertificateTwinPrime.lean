import DeltaN
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # A rational truncation and a telescoping tail for the twin prime product -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace BandCollapse

/-- Euler factor on the natural numbers, equal to one at 2 and at composites. -/
def twinRatFactor (n : ℕ) : ℚ :=
  if n.Prime ∧ n ≠ 2 then 1-((n:ℚ)-1)⁻¹^2 else 1

/-- Product of odd prime factors up through and including the cutoff. -/
def twinPartial (P : ℕ) : ℚ := ∏ n ∈ Finset.range (P+1), twinRatFactor n

private theorem twinRatFactor_bounds (n : ℕ) : 0 ≤ twinRatFactor n ∧ twinRatFactor n ≤ 1 := by
  unfold twinRatFactor
  split_ifs with h
  · have h3 : 3 ≤ n := by have := h.1.two_le; omega
    have h' : 1 ≤ (n:ℚ)-1 := by
      have hq : (3:ℚ) ≤ n := by exact_mod_cast h3
      linarith
    have hh : 0 ≤ ((n:ℚ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
    have hu : ((n:ℚ)-1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h'
    constructor <;> nlinarith [mul_nonneg hh (sub_nonneg.mpr hu),sq_nonneg ((n:ℚ)-1)⁻¹]
  norm_num

private theorem twinPartial_tendsto : Tendsto (fun n => (twinPartial n:ℝ)) atTop (𝓝 twinPrimeConstant) := by
  let f := fun n : ℕ => (twinRatFactor n : ℝ)
  let e := fun p : OddPrime => ((p : Nat.Primes):ℕ)
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hon : (f ∘ e) = fun p : OddPrime => 1-primeShiftSq p := by
    funext p
    simp [f,e,twinRatFactor,p.1.2,p.2,primeShiftSq]
  have hoff (n : ℕ) (hn : n ∉ Set.range e) : f n = 1 := by
    have h : ¬ (n.Prime ∧ n≠2) := fun hp => hn ⟨⟨⟨n,hp.1⟩,hp.2⟩,rfl⟩
    simp [f,twinRatFactor,h]
  have hprod : HasProd f twinPrimeConstant := (hinj.hasProd_iff hoff).mp
    (hon ▸ multipliable_twinProduct.hasProd)
  simpa [twinPartial,f,Function.comp_def] using hprod.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)

/-- Finite Euler factors of ζ(2), including the factor for the prime 2. -/
def baselFactor (n : ℕ) : ℚ :=
  if n.Prime then (1-(n:ℚ)⁻¹^2)⁻¹ else 1

/-- After multiplying by the ζ(2) Euler factors, the omitted product has
an elementary lower bound 1 - P⁻². -/
def twinCorrection (n : ℕ) : ℚ := twinRatFactor n * baselFactor n

def correctedPartial (P : ℕ) : ℚ := ∏ n ∈ Finset.range (P+1), twinCorrection n

private theorem basel_factors_tendsto :
    Tendsto (fun n => ∏ i ∈ Finset.range (n+1), (baselFactor i:ℝ)) atTop (𝓝 (Real.pi^2/6)) := by
  let f := fun n : ℕ => (baselFactor n:ℝ)
  let e := fun p : Nat.Primes => (p:ℕ)
  have hinj : Function.Injective e := Subtype.val_injective
  have hc := riemannZeta_eulerProduct_hasProd (s := (2:ℂ)) (by norm_num)
  rw [riemannZeta_two] at hc
  have hemb : Topology.IsInducing (Complex.ofRealHom : ℝ → ℂ) := Complex.isometry_ofReal.isEmbedding.isInducing
  have hp : HasProd (f ∘ e) (Real.pi^2/6) := by
    apply (hemb.hasProd_iff (g := Complex.ofRealHom) _ _).mp
    convert hc using 1
    · funext p
      simp [f,e,baselFactor,p.2,Complex.cpow_neg,Complex.cpow_ofNat,inv_pow,Function.comp_def]
    · simp
  have hprod : HasProd f (Real.pi^2/6) := (hinj.hasProd_iff (fun n hn => by
    have hnp : ¬ n.Prime := fun h => hn ⟨⟨n,h⟩,rfl⟩
    simp [f,baselFactor,hnp])).mp hp
  simpa [f,Function.comp_def] using hprod.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)

private theorem correctedPartial_tendsto :
    Tendsto (fun n => (correctedPartial n:ℝ)) atTop (𝓝 (twinPrimeConstant*(Real.pi^2/6))) := by
  simpa [twinPartial,correctedPartial,twinCorrection,Finset.prod_mul_distrib] using
    twinPartial_tendsto.mul basel_factors_tendsto

private theorem correction_nonneg (n : ℕ) : 0 ≤ twinCorrection n := by
  apply mul_nonneg (twinRatFactor_bounds _).1
  unfold baselFactor
  split_ifs with hp
  · have h : 1 ≤ (n:ℚ) := by exact_mod_cast hp.one_lt.le
    have hl : 0 ≤ (n:ℚ)⁻¹ := by positivity
    have hh := inv_le_one_of_one_le₀ h
    apply inv_nonneg.mpr
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]
  norm_num

private theorem naturalTail_pos {n : ℕ} (hn : 2≤n) : 0 < 1-(n:ℚ)⁻¹^2 := by
  have h : 1 < (n:ℚ) := by exact_mod_cast (show 1<n by omega)
  have h1 := (inv_lt_one₀ (show 0<(n:ℚ) by linarith)).2 h
  have h2 : 0 ≤ (n:ℚ)⁻¹ := by positivity
  nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1.le)]

private theorem correction_next_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1-(n:ℚ)⁻¹^2)/(1-((n+1:ℕ):ℚ)⁻¹^2) ≤ twinCorrection (n+1) ∧ twinCorrection (n+1) ≤ 1 := by
  have hp := naturalTail_pos (show 2 ≤ n+1 by omega)
  have hr : 0 < (n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have hle : 1-(n:ℚ)⁻¹^2 ≤ 1-((n+1:ℕ):ℚ)⁻¹^2 := by
    apply sub_le_sub_left
    apply pow_le_pow_left₀ (by positivity)
    apply (inv_le_inv₀ (by positivity) hr).2
    norm_num
  have hu := (div_le_one hp).2 hle
  unfold twinCorrection twinRatFactor baselFactor
  by_cases h : (n+1).Prime
  · rw [ite_eq_left ⟨h,by omega⟩, ite_eq_left h]
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,div_eq_mul_inv]
    exact ⟨le_rfl,by simpa only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one] using hu⟩
  · simpa [h] using hu

/-- Rigorous two-sided enclosure after extracting the Basel product. Each
omitted prime factor is no smaller than the corresponding all-integer
ratio, whose product telescopes exactly. -/
theorem corrected_twin_enclosure (P : ℕ) (hP : 2 ≤ P) :
    twinPrimeConstant*(Real.pi^2/6) ∈ Set.Icc
      ((correctedPartial P*(1-(P:ℚ)⁻¹^2):ℚ):ℝ) (correctedPartial P:ℝ) := by
  let c := correctedPartial P*(1-(P:ℚ)⁻¹^2)
  have hpos (n : ℕ) : 0 ≤ correctedPartial n := Finset.prod_nonneg (fun i _ => correction_nonneg i)
  have hbase := naturalTail_pos hP
  have hc : 0 ≤ c := mul_nonneg (hpos P) hbase.le
  have step (n : ℕ) : correctedPartial (n+1) = correctedPartial n*twinCorrection (n+1) := by
    unfold correctedPartial; rw [Finset.prod_range_succ]
  have hb (n : ℕ) (hn : P≤n) :
      c/(1-(n:ℚ)⁻¹^2) ≤ correctedPartial n ∧ correctedPartial n ≤ correctedPartial P := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_of_eq (mul_div_cancel_right₀ _ hbase.ne'),le_rfl⟩
    | succ n hn ih =>
      have hprev := naturalTail_pos (hP.trans hn)
      obtain ⟨low,high⟩ := correction_next_bounds (hP.trans hn)
      rw [step]
      constructor
      · calc
          _ = (c/(1-(n:ℚ)⁻¹^2))*((1-(n:ℚ)⁻¹^2)/(1-((n+1:ℕ):ℚ)⁻¹^2)) := by rw [← mul_div_assoc,div_mul_cancel₀ _ hprev.ne']
          _ ≤ _ := (mul_le_mul_of_nonneg_left low (div_nonneg hc hprev.le)).trans
            (mul_le_mul_of_nonneg_right ih.1 (correction_nonneg _))
      · exact (mul_le_of_le_one_right (hpos n) high).trans ih.2
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds correctedPartial_tendsto
    filter_upwards [eventually_ge_atTop P] with n hn
    have h : c ≤ c/(1-(n:ℚ)⁻¹^2) := by
      rw [le_div_iff₀ (naturalTail_pos (hP.trans hn))]; nlinarith [mul_nonneg hc (sq_nonneg (n:ℚ)⁻¹)]
    exact Rat.cast_le.mpr (h.trans (hb n hn).1)
  · apply le_of_tendsto correctedPartial_tendsto
    filter_upwards [eventually_ge_atTop P] with n hn
    exact Rat.cast_le.mpr (hb n hn).2

/-- Test a whole small range using its common trial-divisor bound. Any
composite below 2048 has a prime divisor at most 45. -/
private def certificatePrime (n : ℕ) : Bool :=
  if n≤45 ∨ 2047<n then decide n.Prime else decide (n.Coprime (Nat.factorial 45))

private theorem certificatePrime_iff (n : ℕ) : certificatePrime n = true ↔ n.Prime := by
  unfold certificatePrime
  split_ifs with h
  · simp
  simp only [decide_eq_true_eq]
  constructor
  · intro hc
    by_contra hn
    have he := (Nat.coprime_factorial_iff (m := n) (by omega)).mp hc
    have hsq := Nat.minFac_sq_le_self (by omega : 0<n) hn
    nlinarith [show n≤2047 by omega]
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

/-- Integer numerator and positive denominator of a corrected Euler factor.
Keeping the products unreduced avoids thousands of rational gcd computations. -/
private def correctionRatio (n : ℕ) : ℕ × ℕ :=
  if n = 2 then (4,3)
  else if certificatePrime n then (((n-1)^2-1)*n^2,(n-1)^2*(n^2-1)) else (1,1)

private theorem correctionRatio_spec (n : ℕ) :
    0 < (correctionRatio n).2 ∧ twinCorrection n =
      ((correctionRatio n).1:ℚ)/(correctionRatio n).2 := by
  by_cases h2 : n=2
  · subst n
    norm_num [correctionRatio,twinCorrection,twinRatFactor,baselFactor]
  by_cases hp : n.Prime
  · have h3 : 3≤n := by have := hp.two_le; omega
    have h1 : 1≤(n-1)^2 := Nat.one_le_pow _ _ (by omega)
    have h2' : 1≤n^2 := by nlinarith
    have hR : 3 ≤ (n:ℚ) := by exact_mod_cast h3
    have hP : 0 < (n-1)^2*(n^2-1) := by
      apply Nat.mul_pos <;> apply Nat.pos_of_ne_zero <;> intro hz <;> nlinarith [Nat.sub_add_cancel h2', Nat.sub_add_cancel (by omega : 1≤n)]
    simp only [correctionRatio,ite_eq_right h2,ite_eq_left ((certificatePrime_iff n).mpr hp)]
    refine ⟨hP,?_⟩
    simp only [twinCorrection,twinRatFactor,baselFactor,ite_eq_left hp,ite_eq_left (And.intro hp h2),
      Nat.cast_mul,Nat.cast_sub h1,Nat.cast_sub h2',Nat.cast_pow,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have fac (x : ℚ) (hx : 1<x) : 1-x⁻¹^2 = (x^2-1)/x^2 := by
      field_simp [(show x≠0 by linarith)]
    rw [fac _ (by linarith : 1<(n:ℚ)-1),fac _ (by linarith : 1<(n:ℚ)),inv_div,div_mul_div_comm]
  simp [correctionRatio,twinCorrection,twinRatFactor,baselFactor,h2,hp,certificatePrime_iff]

/-- Multiply a dyadic block. The proof kernel unfolds only logarithmic
recursion depth even for a large cutoff. -/
private def correctionRatioTree (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => correctionRatio s
  | k+1 =>
    let l := correctionRatioTree s k
    let r := correctionRatioTree (s+2^k) k
    (l.1*r.1,l.2*r.2)

private theorem correctionRatioTree_spec (s k : ℕ) :
    0 < (correctionRatioTree s k).2 ∧ (∏ j ∈ Finset.range (2^k), twinCorrection (s+j)) =
      ((correctionRatioTree s k).1:ℚ)/(correctionRatioTree s k).2 := by
  induction k generalizing s with
  | zero => simpa [correctionRatioTree] using correctionRatio_spec s
  | succ k ih =>
    have l := ih s
    have r := ih (s+2^k)
    rw [pow_succ,Nat.mul_two,Finset.prod_range_add]
    simp only [← Nat.add_assoc,l.2,r.2,correctionRatioTree,Nat.cast_mul,div_mul_div_comm]
    exact ⟨Nat.mul_pos l.1 r.1,trivial⟩

private def scaledCorrectionCheck (k scale lo hi : ℕ) : Bool :=
  let (a,b) := correctionRatioTree 0 k
  decide (lo*b ≤ scale*a ∧ scale*a ≤ hi*b)

private theorem scaledCorrectionCheck_sound {k scale lo hi : ℕ} (hs : 0<scale)
    (h : scaledCorrectionCheck k scale lo hi = true) :
    (lo:ℚ)/scale ≤ correctedPartial (2^k-1) ∧ correctedPartial (2^k-1) ≤ (hi:ℚ)/scale := by
  have d := correctionRatioTree_spec 0 k
  simp only [Nat.zero_add] at d
  change decide (_ ∧ _) = true at h
  have h' := of_decide_eq_true h
  have l : lo*(correctionRatioTree 0 k).2 ≤ scale*(correctionRatioTree 0 k).1 := h'.1
  have u : scale*(correctionRatioTree 0 k).1 ≤ hi*(correctionRatioTree 0 k).2 := h'.2
  have hb : (0:ℚ)<(correctionRatioTree 0 k).2 := by exact_mod_cast d.1
  have hz : (0:ℚ)<scale := by exact_mod_cast hs
  unfold correctedPartial
  rw [Nat.sub_add_cancel (one_le_pow₀ (by decide : 1≤(2:ℕ))),d.2]
  constructor
  · apply (div_le_div_iff₀ hz hb).mpr
    rw [mul_comm _ (scale:ℚ)]
    exact_mod_cast l
  · apply (div_le_div_iff₀ hb hz).mpr
    rw [mul_comm _ (scale:ℚ)]
    exact_mod_cast u

set_option maxRecDepth 20000 in
private theorem correction_check_2047 :
    scaledCorrectionCheck 11 (10^12) 1085922692213 1085922692337 = true := by decide +kernel

/-- Independent numerical enclosure for C₂ from 2047 and ζ(2). -/
theorem twin_constant_certificate : twinPrimeConstant ∈ Set.Icc (0.66016167:ℝ) 0.66016184 := by
  have h := scaledCorrectionCheck_sound (by decide : 0<10^12) correction_check_2047
  rw [show 2^11-1=(2047:ℕ) by decide] at h
  have lval : ((1085922692213:ℕ):ℚ)/(↑(10^12:ℕ):ℚ) = 1.085922692213 := by norm_num
  have uval : ((1085922692337:ℕ):ℚ)/(↑(10^12:ℕ):ℚ) = 1.085922692337 := by norm_num
  rw [lval,uval] at h
  have lo : (1.085922692213:ℚ) ≤ correctedPartial 2047 := h.1
  have hi : correctedPartial 2047 ≤ (1.085922692337:ℚ) := h.2
  have castlo := Rat.cast_le (K := ℝ) |>.mpr lo
  have casthi := Rat.cast_le (K := ℝ) |>.mpr hi
  have eL : ((1.085922692213:ℚ):ℝ) = 1.085922692213 := by norm_num
  have eU : ((1.085922692337:ℚ):ℝ) = 1.085922692337 := by norm_num
  rw [eL] at castlo
  rw [eU] at casthi
  obtain ⟨left,right⟩ := corrected_twin_enclosure 2047 (by decide)
  have hl : (1.085922692213:ℝ)*(1-((2047:ℝ)⁻¹)^2) ≤ twinPrimeConstant*(Real.pi^2/6) := by
    apply le_trans _ left
    push_cast
    apply mul_le_mul_of_nonneg_right castlo
    norm_num
  have hh : twinPrimeConstant*(Real.pi^2/6) ≤ 1.085922692337 := right.trans casthi
  have pL := Real.pi_gt_d20
  have pU := Real.pi_lt_d20
  have ls := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14159265358979323846) pL.le 2
  have us := pow_le_pow_left₀ Real.pi_pos.le pU.le 2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left us twinPrimeConstant_pos.le]
  · nlinarith [mul_le_mul_of_nonneg_left ls twinPrimeConstant_pos.le]

end BandCollapse
