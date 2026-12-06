/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendix
import KAppendixEta
import H0Seven12SN
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option autoImplicit false

/-! # Coefficients and Dirichlet series for the eta-scale expansion in Appendix K -/

noncomputable section

open scoped BigOperators
open Finset

namespace BandCollapse

/-- Reindex a finite sum of Dirichlet convolution coefficients by the two
positive factors of each index. -/
theorem sum_dirichlet_convolution_Icc {R : Type*} [CommSemiring R] (f g : ℕ → R) (L : ℕ) :
    (∑ l ∈ Finset.range (L + 1), ∑ d ∈ l.divisors, f d * g (l / d)) =
      ∑ m ∈ Finset.Icc 1 L, g m * ∑ d ∈ Finset.Icc 1 (L / m), f d := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.1 / p.2, p.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨l, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.mem_divisors, Finset.mem_Icc] at hp ⊢
    obtain ⟨hl, hd, hl₀⟩ := hp
    have hl₀' := Nat.pos_of_ne_zero hl₀
    have hd₀ := Nat.pos_of_dvd_of_pos hd hl₀'
    have hm₀ := Nat.div_pos (Nat.le_of_dvd hl₀' hd) hd₀
    have hmul : d * (l / d) = l := by rw [Nat.mul_comm, Nat.div_mul_cancel hd]
    exact ⟨⟨hm₀, (Nat.div_le_self l d).trans (by omega)⟩,
      hd₀, (Nat.le_div_iff_mul_le hm₀).2 (by rw [hmul]; omega)⟩
  · intro a ha b hb hab
    have hd' := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) hab
    have hd : a.2 = b.2 := hd'
    have hm' := congrArg Sigma.fst hab
    have hm : a.1 / a.2 = b.1 / b.2 := hm'
    have ha' := (Finset.mem_sigma.mp ha).2
    have hb' := (Finset.mem_sigma.mp hb).2
    have hl : a.1 = b.1 := by
      calc
        _ = (a.1 / a.2) * a.2 := (Nat.div_mul_cancel (Nat.mem_divisors.mp ha').1).symm
        _ = (b.1 / b.2) * b.2 := by rw [hm, hd]
        _ = _ := Nat.div_mul_cancel (Nat.mem_divisors.mp hb').1
    cases a
    cases b
    simp_all
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    obtain ⟨⟨hm₀, hm⟩, hd₀, hd⟩ := hp
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Nat.mem_divisors]
      exact ⟨by have := (Nat.le_div_iff_mul_le hm₀).1 hd; omega,
        dvd_mul_right _ _, (Nat.mul_pos hd₀ hm₀).ne'⟩
    · simp only [Nat.mul_div_cancel_left _ hd₀]
  · intro a _
    exact mul_comm _ _

private theorem alternating_sum_range_bounds (n : ℕ) (f : ℕ → ℝ)
    (hf : Antitone f) (hf₀ : ∀ n, 0 ≤ f n) :
    0 ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * f k ∧
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * f k ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hf₀ 0
  | succ n ih =>
    have htail := ih (fun k => f (k + 1))
      (fun _ _ h => hf (Nat.add_le_add_right h 1)) (fun k => hf₀ (k + 1))
    have heq :
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * f k) =
          f 0 - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * f (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, pow_zero]
      ring
    rw [heq]
    exact ⟨by linarith [htail.2, hf (show (0 : ℕ) ≤ 1 by decide)],
      by linarith [htail.1]⟩

/-- The Abel-damped eta coefficient, vanishing at index zero. -/
def etaAbelCoeff (ε : ℝ) (n : ℕ) : ℂ :=
  etaCoeff n * (Real.exp (-(ε * (n : ℝ))) : ℂ)

/-- The Dirichlet coefficients of the product of damped eta and P_N. -/
def cCoeffAbel (ε : ℝ) (N l : ℕ) : ℂ :=
  ∑ d ∈ l.divisors, etaAbelCoeff ε d * PNcoeff N (l / d)

private theorem norm_sum_etaAbelCoeff_le {ε : ℝ} (hε : 0 ≤ ε) (L : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 L, etaAbelCoeff ε n‖ ≤ 1 := by
  let f : ℕ → ℝ := fun n => Real.exp (-(ε * (n + 1 : ℝ)))
  have hf : Antitone f := by
    intro m n hmn
    have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hε))
  have hf₀ (n : ℕ) : 0 ≤ f n := (Real.exp_pos _).le
  have hbound := alternating_sum_range_bounds L f hf hf₀
  have hhead : f 0 ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hε (by positivity))
  have heq : (∑ n ∈ Finset.Icc 1 L, etaAbelCoeff ε n) =
      (∑ n ∈ Finset.range L, etaAbelCoeff ε (n + 1)) := by
    simpa only [zero_add, Finset.Ico_add_one_right_eq_Icc, ← Finset.range_eq_Ico] using
      (Finset.sum_Ico_add' (etaAbelCoeff ε) 0 L (c := 1)).symm
  have hcomplex :
      (∑ n ∈ Finset.range L, etaAbelCoeff ε (n + 1)) =
        ((∑ n ∈ Finset.range L, (-1 : ℝ) ^ n * f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp [etaAbelCoeff, etaCoeff, f]
  rw [heq, hcomplex, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbound.1]
  exact hbound.2.trans hhead

/-- Abel damping preserves the same partial-sum bound as the undamped
coefficients, uniformly down to zero damping. -/
theorem cCoeffAbel_partial_sum_le {ε : ℝ} (hε : 0 ≤ ε) (N L : ℕ) :
    ‖∑ l ∈ Finset.range (L + 1), cCoeffAbel ε N l‖ ≤ BsumR N L := by
  unfold cCoeffAbel BsumR
  rw [sum_dirichlet_convolution_Icc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 L, PNcoeffR N m := by
      apply Finset.sum_le_sum
      intro m _
      rw [norm_mul, PNcoeff_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (PNcoeffR_nonneg N m)]
      exact mul_le_of_le_one_right (PNcoeffR_nonneg N m) (norm_sum_etaAbelCoeff_le hε _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
      (fun m _ _ => PNcoeffR_nonneg N m)

/-- The partial-sum bound for the original coefficients of eta P_N. -/
theorem cCoeff_partial_sum_le (N L : ℕ) :
    ‖∑ l ∈ Finset.range (L + 1), cCoeff N l‖ ≤ BsumR N L := by
  simpa [cCoeffAbel, etaAbelCoeff, cCoeff] using cCoeffAbel_partial_sum_le (ε := 0) le_rfl N L

open ArithmeticFunction

private def reciprocalIndex : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

private theorem reciprocalIndex_isMultiplicative : reciprocalIndex.IsMultiplicative := by
  refine ⟨by norm_num [reciprocalIndex], ?_⟩
  intro m n _
  simp [reciprocalIndex, Nat.cast_mul, mul_inv_rev, mul_comm]

private theorem arithmeticFunction_mul_apply_prime (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) : (f * g) p = f 1 * g p + f p * g 1 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun d e => f d * g e),
    hp.divisors]
  simp [Finset.sum_pair (Ne.symm hp.ne_one), Nat.div_self hp.pos, add_comm]

private theorem dirichlet_mul_nonneg {f g : ArithmeticFunction ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f * g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

private theorem PNcoeffR_le_reciprocal_triple (N m : ℕ) :
    PNcoeffR N m ≤ (reciprocalIndex * reciprocalIndex * reciprocalIndex) m := by
  have hrec (n : ℕ) : 0 ≤ reciprocalIndex n := by change 0 ≤ (n : ℝ)⁻¹; positivity
  unfold PNcoeffR
  by_cases h : Squarefree m ∧ Odd m ∧ Nat.Coprime m N
  · have hprime (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro heq
        subst p
        rcases h.2.1 with ⟨k, hk⟩
        rcases hpdvd with ⟨t, ht⟩
        omega
      have := hpp.two_le
      omega
    rw [ite_eq_left h, ← ((reciprocalIndex_isMultiplicative.mul
      reciprocalIndex_isMultiplicative).mul reciprocalIndex_isMultiplicative).prod_primeFactors h.1]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp₂ : (2 : ℝ) < p := by exact_mod_cast (show 2 < p from hprime p hp)
      exact inv_nonneg.mpr (sub_nonneg.mpr hp₂.le)
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hprime p hp)
      rw [arithmeticFunction_mul_apply_prime _ _ hpp, arithmeticFunction_mul_apply_prime _ _ hpp,
        ArithmeticFunction.mul_apply_one]
      simp only [reciprocalIndex, coe_mk, Nat.cast_one, inv_one, one_mul, mul_one]
      have hle : 1 / ((p : ℝ) - 2) ≤ 3 / (p : ℝ) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith : 0 < (p : ℝ))).2
        linarith
      rw [one_div, div_eq_mul_inv] at hle
      linarith
  · rw [ite_eq_right h]
    exact dirichlet_mul_nonneg (dirichlet_mul_nonneg hrec hrec) hrec m

private theorem sum_dirichlet_mul_le {f g : ArithmeticFunction ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (L : ℕ) :
    (∑ l ∈ Finset.range (L + 1), (f * g) l) ≤
      (∑ l ∈ Finset.range (L + 1), f l) * (∑ l ∈ Finset.range (L + 1), g l) := by
  simp only [ArithmeticFunction.mul_apply]
  simp_rw [Nat.sum_divisorsAntidiagonal' (fun d e => f d * g e)]
  simp_rw [mul_comm (f (_ / _)) (g _)]
  rw [sum_dirichlet_convolution_Icc]
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 L, f m * (∑ d ∈ Finset.range (L + 1), g d) := by
      refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hf m)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Finset.mem_Icc.mp hd).2.trans (Nat.div_le_self L m))))
        (fun d _ _ => hg d)
    _ ≤ ∑ m ∈ Finset.range (L + 1), f m * (∑ d ∈ Finset.range (L + 1), g d) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
        (fun m _ _ => mul_nonneg (hf m) (Finset.sum_nonneg fun d _ => hg d))
    _ = _ := by rw [← Finset.sum_mul]

private theorem sum_reciprocalIndex (L : ℕ) :
    (∑ n ∈ Finset.range (L + 1), reciprocalIndex n) = (harmonic L : ℝ) := by
  rw [Finset.sum_range_succ', harmonic]
  simp [reciprocalIndex, Rat.cast_sum, Rat.cast_inv]

/-- The coefficients of P_N have a cubic logarithmic summatory bound.
The comparison uses the Dirichlet triple convolution of n ↦ 1/n. -/
theorem BsummatoryPolylog_proof (N : ℕ) : BsummatoryPolylog N := by
  refine ⟨1, zero_le_one, fun L => ?_⟩
  have hrec (n : ℕ) : 0 ≤ reciprocalIndex n := by change 0 ≤ (n : ℝ)⁻¹; positivity
  let H := ∑ n ∈ Finset.range (L + 1), reciprocalIndex n
  have hH₀ : 0 ≤ H := Finset.sum_nonneg fun n _ => hrec n
  have hH : H ≤ Real.log (Real.exp 1 * ((L : ℝ) + 1)) := by
    change (∑ n ∈ Finset.range (L + 1), reciprocalIndex n) ≤ _
    rw [sum_reciprocalIndex, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hmono : (harmonic L : ℝ) ≤ (harmonic (L + 1) : ℝ) := by
      rw [harmonic_succ, Rat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
    exact hmono.trans (by simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (L + 1))
  have hconv₂ := sum_dirichlet_mul_le hrec hrec L
  have hconv₃ := sum_dirichlet_mul_le (dirichlet_mul_nonneg hrec hrec) hrec L
  calc
    BsumR N L ≤ ∑ m ∈ Finset.range (L + 1), (reciprocalIndex * reciprocalIndex * reciprocalIndex) m :=
      Finset.sum_le_sum fun m _ => PNcoeffR_le_reciprocal_triple N m
    _ ≤ (∑ m ∈ Finset.range (L + 1), (reciprocalIndex * reciprocalIndex) m) * H := hconv₃
    _ ≤ H * H * H := mul_le_mul_of_nonneg_right hconv₂ hH₀
    _ = H ^ 3 := by ring
    _ ≤ _ := by simpa only [one_mul] using pow_le_pow_left₀ hH₀ hH 3

private def ofRealArithmeticFunction (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩

private theorem ofRealArithmeticFunction_mul (f g : ArithmeticFunction ℝ) :
    ofRealArithmeticFunction (f * g) =
      ofRealArithmeticFunction f * ofRealArithmeticFunction g := by
  ext n
  change ((f * g) n : ℂ) =
    (ofRealArithmeticFunction f * ofRealArithmeticFunction g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Complex.ofReal_sum]
  simp only [ofRealArithmeticFunction, coe_mk, Complex.ofReal_mul]

private theorem reciprocalIndex_LSeriesSummable {w : ℂ} (hw : 0 < w.re) :
    LSeriesSummable (ofRealArithmeticFunction reciprocalIndex) w := by
  have hs : LSeriesSummable 1 (w + 1) :=
    LSeriesSummable_one_iff.mpr (by simpa using hw)
  unfold LSeriesSummable at hs ⊢
  refine hs.congr (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [ofRealArithmeticFunction, reciprocalIndex, coe_mk, Complex.ofReal_inv,
    Complex.ofReal_natCast, Pi.one_apply]
  rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
  simp only [mul_inv_rev, div_eq_mul_inv, one_mul]

/-- The Dirichlet series of the Euler factors of P_N is absolutely convergent
throughout the open right half-plane. -/
theorem PNcoeff_LSeriesSummable (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    LSeriesSummable (PNcoeff N) w := by
  let q := reciprocalIndex
  have hq (n : ℕ) : 0 ≤ q n := by change 0 ≤ (n : ℝ)⁻¹; positivity
  have hr := reciprocalIndex_LSeriesSummable hw
  have ht : LSeriesSummable (ofRealArithmeticFunction (q * q * q)) w := by
    rw [ofRealArithmeticFunction_mul, ofRealArithmeticFunction_mul]
    exact LSeriesSummable_mul (LSeriesSummable_mul hr hr) hr
  rw [LSeriesSummable, ← summable_norm_iff] at ht ⊢
  refine ht.of_nonneg_of_le (fun n => norm_nonneg _) fun n => LSeries.norm_term_le w ?_
  rw [PNcoeff_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (PNcoeffR_nonneg N n)]
  change PNcoeffR N n ≤ ‖((q * q * q) n : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dirichlet_mul_nonneg (dirichlet_mul_nonneg hq hq) hq n)]
  exact PNcoeffR_le_reciprocal_triple N n

private theorem PNcoeff_mul_of_coprime {N m n : ℕ} (hmn : m.Coprime n) :
    PNcoeff N (m * n) = PNcoeff N m * PNcoeff N n := by
  have hiff :
      Squarefree (m * n) ∧ Odd (m * n) ∧ (m * n).Coprime N ↔
        (Squarefree m ∧ Odd m ∧ m.Coprime N) ∧
          (Squarefree n ∧ Odd n ∧ n.Coprime N) := by
    rw [Nat.squarefree_mul hmn, Nat.odd_mul, Nat.coprime_mul_iff_left]
    tauto
  by_cases hm : Squarefree m ∧ Odd m ∧ m.Coprime N
  · by_cases hn : Squarefree n ∧ Odd n ∧ n.Coprime N
    · exact PNcoeff_mul hmn hm.1 hn.1 hm.2.1 hn.2.1 hm.2.2 hn.2.2
    · simp only [PNcoeff, hiff, hm, hn, and_false, ite_false, mul_zero]
  · simp only [PNcoeff, hiff, hm, false_and, ite_false, zero_mul]

private theorem PNcoeff_prime_eq_if (N : ℕ) {p : ℕ} (hp : p.Prime) :
    PNcoeff N p = if 2 < p ∧ ¬ p ∣ N then ((p : ℂ) - 2)⁻¹ else 0 := by
  by_cases h : 2 < p ∧ ¬ p ∣ N
  · rw [ite_eq_left h, PNcoeff_prime hp (ne_of_gt h.1) h.2]
  · rw [ite_eq_right h]
    apply ite_eq_right
    rintro ⟨_, hodd, hcop⟩
    have hp₂ : p ≠ 2 := by
      rintro rfl
      rcases hodd with ⟨k, hk⟩
      omega
    exact h ⟨lt_of_le_of_ne hp.two_le hp₂.symm, (hp.coprime_iff_not_dvd).mp hcop⟩

private theorem PNcoeff_term_eq (N n : ℕ) (w : ℂ) :
    LSeries.term (PNcoeff N) w n = PNcoeff N n * (n : ℂ) ^ (-w) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [PNcoeff_zero]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

private theorem PNcoeff_tsum_prime_pow (N : ℕ) (p : Nat.Primes) (w : ℂ) :
    (∑' e : ℕ, PNcoeff N ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-w)) =
      if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
        1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
      else 1 := by
  let f := fun e : ℕ => PNcoeff N ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-w)
  change (∑' e, f e) = _
  have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f e = 0 := by
    have he' : 2 ≤ e := by simp at he; omega
    simp [f, PNcoeff_prime_pow p.prop he']
  rw [tsum_eq_sum hzero]
  simp only [Finset.sum_insert (by simp : 0 ∉ ({1} : Finset ℕ)),
    Finset.sum_singleton, f, pow_zero, pow_one, PNcoeff_one, Nat.cast_one,
    Complex.one_cpow, mul_one, PNcoeff_prime_eq_if N p.prop]
  split_ifs with h <;> simp [div_eq_mul_inv, mul_comm]

/-- The Euler product P_N equals its absolutely convergent Dirichlet series. -/
theorem PNprod_eq_tsum_PNcoeff (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    PNprod N w = ∑' n : ℕ, PNcoeff N n * (n : ℂ) ^ (-w) := by
  let f := fun n : ℕ => PNcoeff N n * (n : ℂ) ^ (-w)
  have hsum : Summable (fun n => ‖f n‖) := by
    simp only [f, ← PNcoeff_term_eq]
    exact (PNcoeff_LSeriesSummable N hw : Summable _).norm
  have hf1 : f 1 = 1 := by simp [f, PNcoeff_one]
  have hf0 : f 0 = 0 := by simp [f, PNcoeff_zero]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, PNcoeff_mul_of_coprime hmn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hprod := EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0
  simp_rw [show ∀ p : Nat.Primes, (∑' e : ℕ, f ((p : ℕ) ^ e)) =
      if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
        1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
      else 1 from fun p => PNcoeff_tsum_prime_pow N p w] at hprod
  exact (hasProd_PNprod_on_primes N hw).unique hprod

private theorem etaAbelCoeff_zero (ε : ℝ) : etaAbelCoeff ε 0 = 0 := by
  simp [etaAbelCoeff, etaCoeff_zero]

private theorem etaAbelCoeff_LSeriesSummable {ε : ℝ} {w : ℂ} (hε : 0 < ε) (hw : 0 < w.re) :
    LSeriesSummable (etaAbelCoeff ε) w := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-(ε * (n : ℝ)))) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-ε)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))).congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine hgeom.of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnR : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.norm_term_eq, ite_eq_right hn]
  simp only [etaAbelCoeff, etaCoeff, ite_eq_right hn, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact div_le_self (Real.exp_pos _).le (Real.one_le_rpow hnR hw.le)

private theorem etaAbelCoeff_term_eq (ε : ℝ) (n : ℕ) (w : ℂ) :
    LSeries.term (etaAbelCoeff ε) w n = etaAbelCoeff ε n * (n : ℂ) ^ (-w) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [etaAbelCoeff_zero]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

private theorem LSeries_etaAbelCoeff {ε : ℝ} {w : ℂ} (hε : 0 < ε) (hw : 0 < w.re) :
    LSeries (etaAbelCoeff ε) w = etaEps ε w := by
  unfold LSeries
  rw [(etaAbelCoeff_LSeriesSummable hε hw : Summable _).tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add, etaAbelCoeff_term_eq, etaAbelCoeff, Nat.cast_add,
    Nat.cast_one]
  exact (etaEps_eq_tsum_dirichlet hε hw).symm

open scoped LSeries.notation

private theorem cCoeffAbel_eq_convolution (ε : ℝ) (N : ℕ) :
    cCoeffAbel ε N = etaAbelCoeff ε ⍟ PNcoeff N := by
  funext l
  simp only [LSeries.convolution_def, cCoeffAbel]
  rw [Nat.sum_divisorsAntidiagonal (fun d m => etaAbelCoeff ε d * PNcoeff N m)]

private theorem cCoeffAbel_term_eq (ε : ℝ) (N l : ℕ) (w : ℂ) :
    LSeries.term (cCoeffAbel ε N) w l = cCoeffAbel ε N l * (l : ℂ) ^ (-w) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [cCoeffAbel_eq_convolution]
  · rw [LSeries.term_of_ne_zero hl, Complex.cpow_neg, div_eq_mul_inv]

/-- Positive damping makes the Dirichlet series of eta times P_N absolutely convergent. -/
theorem summable_norm_cCoeffAbel {ε : ℝ} (N : ℕ) {w : ℂ} (hε : 0 < ε) (hw : 0 < w.re) :
    Summable (fun l : ℕ => ‖cCoeffAbel ε N l * (l : ℂ) ^ (-w)‖) := by
  have hsum : LSeriesSummable (cCoeffAbel ε N) w := by
    rw [cCoeffAbel_eq_convolution]
    exact (etaAbelCoeff_LSeriesSummable hε hw).convolution (PNcoeff_LSeriesSummable N hw)
  simpa only [cCoeffAbel_term_eq] using (hsum : Summable _).norm

/-- The Dirichlet coefficients of the Abel-damped eta product are the convolution c^ε. -/
theorem etaEps_mul_PNprod_eq_tsum_cCoeffAbel {ε : ℝ} (N : ℕ) {w : ℂ}
    (hε : 0 < ε) (hw : 0 < w.re) :
    etaEps ε w * PNprod N w = ∑' l : ℕ, cCoeffAbel ε N l * (l : ℂ) ^ (-w) := by
  have hPN : LSeries (PNcoeff N) w = PNprod N w := by
    simpa only [LSeries, PNcoeff_term_eq] using (PNprod_eq_tsum_PNcoeff N hw).symm
  rw [← LSeries_etaAbelCoeff hε hw, ← hPN, ← LSeries_convolution'
    (etaAbelCoeff_LSeriesSummable hε hw) (PNcoeff_LSeriesSummable N hw),
    ← cCoeffAbel_eq_convolution]
  simp only [LSeries, cCoeffAbel_term_eq]

/-- On Re w > 1 the undamped eta-product coefficients have an absolutely
convergent Dirichlet series for the product itself. -/
theorem cCoeffAbel_zero_dirichlet {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    let a := fun l : ℕ => cCoeffAbel 0 N l * (l : ℂ)^(-w)
    Summable (fun l => ‖a l‖) ∧ etaEps 0 w * PNprod N w = ∑' l, a l := by
  have hw₀ := zero_lt_one.trans hw
  have he : LSeriesSummable (etaAbelCoeff 0) w := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hw
    intro n hn
    simp [etaAbelCoeff, etaCoeff, hn]
  have hL : LSeries (etaAbelCoeff 0) w = etaEps 0 w := by
    unfold LSeries
    rw [(he : Summable _).tsum_eq_zero_add, LSeries.term_zero, zero_add]
    apply tendsto_nhds_unique (((summable_nat_add_iff 1).2 he).hasSum.tendsto_sum_nat)
    simpa only [etaAbelCoeff_term_eq, etaAbelCoeff, Nat.cast_add, Nat.cast_one] using
      etaEps_tendsto_dirichlet_sums (ε := 0) le_rfl hw₀
  have hP := PNcoeff_LSeriesSummable N hw₀
  have hPN : LSeries (PNcoeff N) w = PNprod N w := by
    simpa only [LSeries, PNcoeff_term_eq] using (PNprod_eq_tsum_PNcoeff N hw₀).symm
  have hs : LSeriesSummable (cCoeffAbel 0 N) w := cCoeffAbel_eq_convolution 0 N ▸ he.convolution hP
  refine ⟨by simpa only [cCoeffAbel_term_eq] using (hs : Summable _).norm, ?_⟩
  rw [← hL, ← hPN, ← LSeries_convolution' he hP, ← cCoeffAbel_eq_convolution]
  simp only [LSeries, cCoeffAbel_term_eq]

end BandCollapse
