import H0Seven12Arith
import H0Seven12Inv
import PNConv
import Mathlib

/-!
# Arithmetic Dirichlet series `S_N(w)` and its Euler product (Lemma 4.3 / step (3b) of (7.12))

Li–Liu's Lemma 4.3 introduces the Dirichlet series

  S_N(w) = ∑_{k ≥ 1} 𝔖(kN) k^{-w}

and factors it on `Re w > 1` as

  S_N(w) = 𝔖(N) · ζ(w) · P_N(w),

where `P_N(w) = ∏_{p > 2, p ∤ N} (1 + p^{-w}/(p-2))` is already formalized in `PNProd`–`PNProdHol`
(with absolute convergence and holomorphy on `Re w > 0`).

This module establishes:
* `singularRatio N k`: the multiplicative ratio `𝔖(kN)/𝔖(N)` for `k ≥ 1`;
* `singularRatio_le_rpow`: the elementary bound `singularRatio N k ≤ C_δ · k^δ` for every `δ > 0`,
  giving absolute convergence of `S_N(w)` on `Re w > 1`;
* `SN_eq_eulerProduct`: `S_N(w) = 𝔖(N) · ζ(w) · P_N(w)` for `N > 0` and `Re w > 1`, via
  Mathlib's `EulerProduct.eulerProduct_hasProd` and `riemannZeta_eulerProduct_hasProd`;
* `contour_SN_Htilde0_three_halves_PhiSix`: plugging `S_N` on `Re w = 3/2` into
  `contour_dirichlet_Htilde0_PhiSix` completes step (e) of (7.12), evaluating the shifted
  contour integral on `Re w = 3/2` to `-c_φ · 𝔖(N)`.
-/

namespace BandCollapse

open scoped BigOperators Topology

/-- The multiplicative ratio `r_N(k) = 𝔖(kN) / 𝔖(N)` for `k ≥ 1` (and `0` at `k = 0`). -/
noncomputable def singularRatio (N k : ℕ) : ℝ :=
  if k = 0 then 0 else
    ∏ p ∈ k.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ N),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- The Dirichlet series `S_N(w) = ∑_{k ≥ 1} 𝔖(kN) k^{-w}` of Li–Liu Lemma 4.3. -/
noncomputable def SN (N : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, if k = 0 then 0 else (singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w))

theorem singularRatio_zero (N : ℕ) : singularRatio N 0 = 0 := by
  simp [singularRatio]

theorem singularRatio_one (N : ℕ) : singularRatio N 1 = 1 := by
  simp [singularRatio]

theorem singularRatio_nonneg (N k : ℕ) : 0 ≤ singularRatio N k := by
  unfold singularRatio
  split_ifs
  · exact le_refl 0
  · refine Finset.prod_nonneg (fun p hp => ?_)
    simp only [Finset.mem_filter] at hp
    exact (eulerFactor_pos (Nat.prime_of_mem_primeFactors hp.1) hp.2.1).le

/-- **Multiplicative factorization of `𝔖(kN)`:** for `N > 0` and `k ≠ 0`,
`𝔖(kN) = 𝔖(N) · singularRatio N k`. -/
theorem singularSeries_mul_eq {N k : ℕ} (hN : 0 < N) (hk : k ≠ 0) :
    singularSeries (k * N) = singularSeries N * singularRatio N k := by
  unfold singularSeries singularRatio
  rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mul_assoc (2 * twinPrimeConstant)]
  congr 1
  have hpf : (k * N).primeFactors = k.primeFactors ∪ N.primeFactors :=
    Nat.primeFactors_mul hk hN.ne'
  have hset : (k * N).primeFactors.filter (fun p => p ≠ 2)
      = N.primeFactors.filter (fun p => p ≠ 2) ∪
        k.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ N) := by
    ext p
    simp only [hpf, Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩ | ⟨hp, hdvd, _⟩, h2⟩
      · by_cases hpN : p ∣ N
        · exact Or.inl ⟨⟨hp, hpN, hN.ne'⟩, h2⟩
        · exact Or.inr ⟨⟨hp, hdvd, hk⟩, h2, hpN⟩
      · exact Or.inl ⟨⟨hp, hdvd, hN.ne'⟩, h2⟩
    · rintro (⟨⟨hp, hdvd, _⟩, h2⟩ | ⟨⟨hp, hdvd, _⟩, h2, _⟩)
      · exact ⟨Or.inr ⟨hp, hdvd, hN.ne'⟩, h2⟩
      · exact ⟨Or.inl ⟨hp, hdvd, hk⟩, h2⟩
  have hdisj : Disjoint (N.primeFactors.filter (fun p => p ≠ 2))
      (k.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ N)) := by
    rw [Finset.disjoint_left]
    intro p hpN hpk
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hpN hpk
    exact hpk.2.2 hpN.1.2.1
  rw [hset, Finset.prod_union hdisj]

/-- **`singularRatio N` is multiplicative on coprime arguments.** -/
theorem singularRatio_mul_coprime (N : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    singularRatio N (m * n) = singularRatio N m * singularRatio N n := by
  by_cases hm : m = 0
  · subst hm; simp [singularRatio]
  by_cases hn : n = 0
  · subst hn; simp [singularRatio]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  unfold singularRatio
  rw [ite_eq_right hmn0, ite_eq_right hm, ite_eq_right hn, Nat.primeFactors_mul hm hn, Finset.filter_union]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpm hpn
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hpm hpn
  have hdiv : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm.1.2.1 hpn.1.2.1
  rw [hmn.gcd_eq_one] at hdiv
  exact hpm.1.1.not_dvd_one hdiv

/-- **Prime-power values of `singularRatio N`:** for `p` prime and `e ≥ 1`,
`singularRatio N (p ^ e) = (p-1)/(p-2)` if `p > 2` and `p ∤ N`, else `1`. -/
theorem singularRatio_prime_pow (N : ℕ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    singularRatio N (p ^ e) =
      if p > 2 ∧ ¬ p ∣ N then (((p : ℝ) - 1) / ((p : ℝ) - 2)) else 1 := by
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  unfold singularRatio
  rw [ite_eq_right hne, Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors,
    Finset.filter_singleton]
  have hiff : (p ≠ 2 ∧ ¬ p ∣ N) ↔ (p > 2 ∧ ¬ p ∣ N) := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  by_cases h : p > 2 ∧ ¬ p ∣ N
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, Finset.prod_singleton]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, Finset.prod_empty]

/-- Each odd-prime Euler factor `(p-1)/(p-2)` is at most `2`. -/
lemma eulerFactor_le_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Helper: product monotonicity on `Finset` for nonnegative real functions. -/
private lemma finset_prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hle_s : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := le_trans hfa hle_a
    exact mul_le_mul hle_a hle_s hfs hga

/-- Any subset `S` of `k.primeFactors` has product dividing `k`, hence `≤ k` for `k > 0`. -/
lemma prod_primeFactors_subset_le {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (hS : S ⊆ k.primeFactors) :
    ∏ p ∈ S, p ≤ k := by
  have hdvd : ∀ T : Finset ℕ, T ⊆ k.primeFactors → (∏ p ∈ T, p) ∣ k := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a T ha ih =>
      intro hT
      rw [Finset.prod_insert ha]
      have ha_mem : a ∈ k.primeFactors := hT (Finset.mem_insert_self a T)
      have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
      have ha_dvd : a ∣ k := Nat.dvd_of_mem_primeFactors ha_mem
      have hT_sub : T ⊆ k.primeFactors := fun x hx => hT (Finset.mem_insert_of_mem hx)
      have hT_dvd : (∏ p ∈ T, p) ∣ k := ih hT_sub
      have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hT_sub hq)
        exact (Nat.coprime_primes ha_prime hq_prime).mpr (fun h => ha (h ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hT_dvd
  exact Nat.le_of_dvd hk (hdvd S hS)

/-- **Elementary polynomial bound on `singularRatio N k`:** for every `δ > 0`, there is `C > 0`
such that `singularRatio N k ≤ C · k^δ` for all `k`. -/
theorem singularRatio_le_rpow (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, singularRatio N k ≤ C * (k : ℝ) ^ δ := by
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  have hP0_ge : (2 : ℝ) ^ (1 / δ) ≤ (P₀ : ℝ) := by
    have h1 : (2 : ℝ) ^ (1 / δ) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) ≤ (P₀ : ℝ) := by
      simp only [P₀, Nat.cast_add, Nat.cast_one]
      linarith
    exact le_trans h1 h2
  have h2_le_P0 : (2 : ℝ) ≤ (P₀ : ℝ) ^ δ := by
    have h1 : ((2 : ℝ) ^ (1 / δ)) ^ δ ≤ (P₀ : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) hP0_ge hδ.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne',
      Real.rpow_one] at h1
    exact h1
  refine ⟨(2 : ℝ) ^ P₀, by positivity, fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk
    rw [singularRatio_zero]
    positivity
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  unfold singularRatio
  rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
  let T : Finset ℕ := k.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ N)
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  change ∏ p ∈ T, f p ≤ (2 : ℝ) ^ P₀ * (k : ℝ) ^ δ
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p < P₀) f]
  have hT1 : ∏ p ∈ T.filter (fun p => p < P₀), f p ≤ (2 : ℝ) ^ P₀ := by
    have h1 : ∏ p ∈ T.filter (fun p => p < P₀), f p
        ≤ ∏ _p ∈ T.filter (fun p => p < P₀), (2 : ℝ) := by
      refine finset_prod_le_prod_nonneg _ _ _ ?_ ?_
      · intro p hp
        simp only [T, Finset.mem_filter] at hp
        exact (eulerFactor_pos (Nat.prime_of_mem_primeFactors hp.1.1) hp.1.2.1).le
      · intro p hp
        simp only [T, Finset.mem_filter] at hp
        exact eulerFactor_le_two (Nat.prime_of_mem_primeFactors hp.1.1) hp.1.2.1
    rw [Finset.prod_const] at h1
    have hcard : (T.filter (fun p => p < P₀)).card ≤ P₀ := by
      calc (T.filter (fun p => p < P₀)).card
          ≤ (Finset.range P₀).card := Finset.card_le_card (fun p hp => by
            simp only [Finset.mem_filter] at hp
            exact Finset.mem_range.mpr hp.2)
        _ = P₀ := Finset.card_range P₀
    exact le_trans h1 (pow_le_pow_right₀ (by norm_num) hcard)
  have hT2 : ∏ p ∈ T.filter (fun p => ¬ p < P₀), f p ≤ (k : ℝ) ^ δ := by
    have h1 : ∏ p ∈ T.filter (fun p => ¬ p < P₀), f p
        ≤ ∏ p ∈ T.filter (fun p => ¬ p < P₀), (p : ℝ) ^ δ := by
      refine finset_prod_le_prod_nonneg _ _ _ ?_ ?_
      · intro p hp
        simp only [T, Finset.mem_filter] at hp
        exact (eulerFactor_pos (Nat.prime_of_mem_primeFactors hp.1.1) hp.1.2.1).le
      · intro p hp
        simp only [T, Finset.mem_filter] at hp
        have hfp : f p ≤ 2 := eulerFactor_le_two (Nat.prime_of_mem_primeFactors hp.1.1) hp.1.2.1
        have hpge : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hp.2)
        have hpow : (P₀ : ℝ) ^ δ ≤ (p : ℝ) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg P₀) hpge hδ.le
        exact le_trans hfp (le_trans h2_le_P0 hpow)
    have h2 : ∏ p ∈ T.filter (fun p => ¬ p < P₀), (p : ℝ) ^ δ
        = (∏ p ∈ T.filter (fun p => ¬ p < P₀), (p : ℝ)) ^ δ :=
      Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p) δ
    have hsub : T.filter (fun p => ¬ p < P₀) ⊆ k.primeFactors := by
      intro p hp
      simp only [T, Finset.mem_filter] at hp
      exact hp.1.1
    have hprod_le : (∏ p ∈ T.filter (fun p => ¬ p < P₀), (p : ℝ)) ≤ (k : ℝ) := by
      have hnat := prod_primeFactors_subset_le hkpos hsub
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    have h3 : (∏ p ∈ T.filter (fun p => ¬ p < P₀), (p : ℝ)) ^ δ ≤ (k : ℝ) ^ δ :=
      Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hprod_le hδ.le
    exact le_trans h1 (by rw [h2]; exact h3)
  have hT2nn : 0 ≤ ∏ p ∈ T.filter (fun p => ¬ p < P₀), f p := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    simp only [T, Finset.mem_filter] at hp
    exact (eulerFactor_pos (Nat.prime_of_mem_primeFactors hp.1.1) hp.1.2.1).le
  exact mul_le_mul hT1 hT2 hT2nn (by positivity)

/-- Helper: norm of `(k : ℂ) ^ w` for a positive natural `k`. -/
private lemma norm_natCast_cpow {k : ℕ} (hk : 0 < k) (w : ℂ) :
    ‖(k : ℂ) ^ w‖ = (k : ℝ) ^ w.re := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hkpos]

/-- Helper: `((m * n : ℕ) : ℂ) ^ w = (m : ℂ) ^ w * (n : ℂ) ^ w`. -/
private lemma natCast_mul_cpow (m n : ℕ) (w : ℂ) :
    ((m * n : ℕ) : ℂ) ^ w = (m : ℂ) ^ w * (n : ℂ) ^ w := by
  rw [Nat.cast_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
    show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) w

/-- **Absolute summability of `singularRatio N k · k^{-w}` on `Re w > 1`.** -/
theorem summable_norm_singularRatio_mul_cpow (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k : ℕ => ‖(singularRatio N k : ℂ) * ((k : ℂ) ^ (-w))‖) := by
  let δ : ℝ := (w.re - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨C, hCpos, hC⟩ := singularRatio_le_rpow N hδ
  have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hbase.mul_left C)
  by_cases hk : k = 0
  · subst hk
    simp only [singularRatio_zero, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (singularRatio_nonneg N k),
    norm_natCast_cpow hkpos, Complex.neg_re]
  calc singularRatio N k * (k : ℝ) ^ (-w.re)
      ≤ (C * (k : ℝ) ^ δ) * (k : ℝ) ^ (-w.re) :=
        mul_le_mul_of_nonneg_right (hC k) (Real.rpow_nonneg hkR.le _)
    _ = C * ((k : ℝ) ^ δ * (k : ℝ) ^ (-w.re)) := by ring
    _ = C * ((k : ℝ) ^ (δ + -w.re)) := by rw [← Real.rpow_add hkR]
    _ = C * ((k : ℝ) ^ (1 + δ))⁻¹ := by
        rw [show δ + -w.re = -(1 + δ) by simp only [δ]; ring, Real.rpow_neg hkR.le]

/-- **Absolute summability of the `S_N` coefficients against `k^{-σ}` for `σ > 1`**,
in the exact shape consumed by `contour_dirichlet_Htilde0_PhiSix`. -/
theorem summable_SN_coeff {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ =>
      ‖if k = 0 then (0 : ℂ) else (singularSeries (k * N) : ℂ)‖ * (k : ℝ) ^ (-σ)) := by
  have hbase := summable_norm_singularRatio_mul_cpow N (w := (σ : ℂ)) (by simpa using hσ)
  have hmul := hbase.mul_left (singularSeries N)
  refine hmul.congr (fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp [singularRatio_zero]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    rw [ite_eq_right hk, singularSeries_mul_eq hN hk, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg singularSeries_pos'.le (singularRatio_nonneg N k)),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (singularRatio_nonneg N k),
      norm_natCast_cpow hkpos]
    simp [mul_assoc]

/-- Helper: `((p ^ e : ℕ) : ℂ) ^ (-w) = ((p : ℂ) ^ (-w)) ^ e` for a prime `p`. -/
private lemma prime_pow_cpow_neg {p : ℕ} (_hp : p.Prime) (e : ℕ) (w : ℂ) :
    (((p ^ e : ℕ) : ℂ) ^ (-w)) = ((p : ℂ) ^ (-w)) ^ e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, natCast_mul_cpow, ih, pow_succ]

/-- **Local Euler factor of `singularRatio N k · k^{-w}` at a prime `p`** for `Re w > 1`. -/
theorem tsum_singularRatio_prime_pow (N : ℕ) (p : Nat.Primes) {w : ℂ} (hw : 1 < w.re) :
    (∑' e : ℕ, (singularRatio N ((p : ℕ) ^ e) : ℂ) * (((((p : ℕ) ^ e : ℕ) : ℂ)) ^ (-w)))
      = (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹ *
          if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
            1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
          else 1 := by
  set x : ℂ := ((p : ℕ) : ℂ) ^ (-w) with hx_def
  have hp_gt1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  have hx_norm : ‖x‖ < 1 := by
    rw [hx_def, norm_natCast_cpow p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have h1mx : (1 : ℂ) - x ≠ 0 := by
    intro h0
    have hx1 : x = 1 := (sub_eq_zero.mp h0).symm
    rw [hx1, norm_one] at hx_norm
    exact lt_irrefl 1 hx_norm
  have hgeom : Summable (fun e : ℕ => x ^ e) := summable_geometric_of_norm_lt_one hx_norm
  have htsum_geom : (∑' e : ℕ, x ^ e) = (1 - x)⁻¹ := tsum_geometric_of_norm_lt_one hx_norm
  have hpow : ∀ e : ℕ, ((((p : ℕ) ^ e : ℕ) : ℂ)) ^ (-w) = x ^ e :=
    fun e => prime_pow_cpow_neg p.prop e w
  simp_rw [hpow]
  by_cases hcond : (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N
  · rw [ite_eq_left hcond]
    set c : ℂ := (((((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2) : ℝ) : ℂ) with hc_def
    have hsplit : (∑' e : ℕ, (singularRatio N ((p : ℕ) ^ e) : ℂ) * x ^ e)
        = (singularRatio N ((p : ℕ) ^ 0) : ℂ) * x ^ 0 +
          ∑' e : ℕ, (singularRatio N ((p : ℕ) ^ (e + 1)) : ℂ) * x ^ (e + 1) := by
      refine Summable.tsum_eq_zero_add ?_
      have htail : Summable (fun e : ℕ => c * x ^ (e + 1)) := by
        have h1 : Summable (fun e : ℕ => x * x ^ e) := hgeom.mul_left x
        have h2 : Summable (fun e : ℕ => c * (x * x ^ e)) := h1.mul_left c
        refine h2.congr (fun e => by ring)
      refine (summable_nat_add_iff 1).mp ?_
      refine htail.congr (fun e => ?_)
      rw [singularRatio_prime_pow N p.prop (by omega : 1 ≤ e + 1), ite_eq_left hcond]
    rw [hsplit, pow_zero, singularRatio_one, Complex.ofReal_one, pow_zero, mul_one]
    have htail_eq : (∑' e : ℕ, (singularRatio N ((p : ℕ) ^ (e + 1)) : ℂ) * x ^ (e + 1))
        = c * x * (1 - x)⁻¹ := by
      have hrew : (fun e : ℕ => (singularRatio N ((p : ℕ) ^ (e + 1)) : ℂ) * x ^ (e + 1))
          = fun e : ℕ => (c * x) * x ^ e := by
        funext e
        rw [singularRatio_prime_pow N p.prop (by omega : 1 ≤ e + 1), ite_eq_left hcond, pow_succ]
        ring
      rw [hrew, tsum_mul_left, htsum_geom]
    rw [htail_eq]
    have hp2_ne : (((p : ℕ) : ℂ) - 2) ≠ 0 := by
      have hp3 : (2 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hcond.1
      have hneR : (((p : ℕ) : ℝ) - 2) ≠ 0 := by linarith
      exact_mod_cast hneR
    have hc_eq : c = (((p : ℕ) : ℂ) - 1) / (((p : ℕ) : ℂ) - 2) := by
      simp [hc_def]
    rw [hc_eq]
    field_simp [h1mx, hp2_ne]
    ring
  · rw [ite_eq_right hcond, mul_one]
    have hrew : (fun e : ℕ => (singularRatio N ((p : ℕ) ^ e) : ℂ) * x ^ e)
        = fun e : ℕ => x ^ e := by
      funext e
      cases e with
      | zero => simp [singularRatio_one]
      | succ n =>
        rw [singularRatio_prime_pow N p.prop (by omega : 1 ≤ n + 1),
          ite_eq_right_iff.mpr (fun h => absurd h hcond),
          Complex.ofReal_one, one_mul]
    rw [hrew, htsum_geom]

/-- Auxiliary `HasProd` transferring `PNprod N w` from the subtype `{p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}`
to `Nat.Primes` with `1` outside the filter. -/
private theorem hasProd_PNprod_on_primes (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasProd (fun p : Nat.Primes =>
      if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
        1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
      else 1) (PNprod N w) := by
  let g : Nat.Primes → ℂ := fun p =>
    if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
      1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
    else 1
  let s : Set Nat.Primes := {p : Nat.Primes | (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N}
  have hsupp : Function.mulSupport g ⊆ s := by
    intro p hp
    simp only [Function.mem_mulSupport, g] at hp
    by_contra hnot
    exact hp (ite_eq_right hnot)
  rw [← hasProd_subtype_iff_of_mulSupport_subset hsupp]
  let e : {p : Nat.Primes // p ∈ s} ≃ {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} :=
    { toFun := fun q => ⟨(q.1 : ℕ), q.1.prop, q.2.1, q.2.2⟩
      invFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2.1, q.2.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hpn : HasProd (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) (PNprod N w) :=
    (multipliable_PNprod (N := N) (w := w) hw).hasProd
  have htr := (e.hasProd_iff).mpr hpn
  have hfun : ((fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) ∘ e) = (g ∘ Subtype.val) := by
    funext q
    have hq : ((q.1 : Nat.Primes) : ℕ) > 2 ∧ ¬ ((q.1 : Nat.Primes) : ℕ) ∣ N := q.2
    have heq : ((e q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) : ℕ) = ((q.1 : Nat.Primes) : ℕ) := rfl
    change 1 + (((e q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) : ℕ) : ℂ) ^ (-w) /
        ((((e q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) : ℕ) : ℂ) - 2) =
      if ((q.1 : Nat.Primes) : ℕ) > 2 ∧ ¬ ((q.1 : Nat.Primes) : ℕ) ∣ N then
        1 + (((q.1 : Nat.Primes) : ℕ) : ℂ) ^ (-w) / ((((q.1 : Nat.Primes) : ℕ) : ℂ) - 2)
      else 1
    rw [heq, ite_eq_left hq]
  rw [← hfun]
  exact htr

/-- **Euler product for `singularRatio N`:** for `Re w > 1`,
`∑' k, singularRatio N k · k^{-w} = ζ(w) · P_N(w)`. -/
theorem tsum_singularRatio_eq_zeta_mul_PNprod (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    (∑' k : ℕ, (singularRatio N k : ℂ) * ((k : ℂ) ^ (-w)))
      = riemannZeta w * PNprod N w := by
  let f : ℕ → ℂ := fun k => (singularRatio N k : ℂ) * ((k : ℂ) ^ (-w))
  have hf0 : f 0 = 0 := by simp [f, singularRatio_zero]
  have hf1 : f 1 = 1 := by simp [f, singularRatio_one]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, singularRatio_mul_coprime N hmn, Complex.ofReal_mul, natCast_mul_cpow]
    ring
  have hsum : Summable (fun k : ℕ => ‖f k‖) := summable_norm_singularRatio_mul_cpow N hw
  have hEP : HasProd (fun p : Nat.Primes => ∑' e : ℕ, f ((p : ℕ) ^ e)) (∑' k : ℕ, f k) :=
    EulerProduct.eulerProduct_hasProd hf1 hfmul hsum hf0
  have hzeta : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹) (riemannZeta w) :=
    riemannZeta_eulerProduct_hasProd hw
  have hPN : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
        1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
      else 1) (PNprod N w) :=
    hasProd_PNprod_on_primes N (by linarith)
  have hfun : (fun p : Nat.Primes =>
      (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹ *
        if (p : ℕ) > 2 ∧ ¬ (p : ℕ) ∣ N then
          1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2)
        else 1) = (fun p : Nat.Primes => ∑' e : ℕ, f ((p : ℕ) ^ e)) := by
    funext p
    exact (tsum_singularRatio_prime_pow N p hw).symm
  have hprod : HasProd (fun p : Nat.Primes => ∑' e : ℕ, f ((p : ℕ) ^ e))
      (riemannZeta w * PNprod N w) := by
    rw [← hfun]
    exact hzeta.mul hPN
  exact hEP.unique hprod

/-- **Lemma 4.3, Euler product identity:** for `N > 0` and `Re w > 1`,
`S_N(w) = 𝔖(N) · ζ(w) · P_N(w)`. -/
theorem SN_eq_eulerProduct {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : 1 < w.re) :
    SN N w = (singularSeries N : ℂ) * riemannZeta w * PNprod N w := by
  unfold SN
  have hrew : (fun k : ℕ => if k = 0 then (0 : ℂ) else (singularSeries (k * N) : ℂ) * ((k : ℂ) ^ (-w)))
      = fun k : ℕ => (singularSeries N : ℂ) * ((singularRatio N k : ℂ) * ((k : ℂ) ^ (-w))) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      simp [singularRatio_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), singularSeries_mul_eq hN hk,
        Complex.ofReal_mul, mul_assoc]
  rw [hrew, tsum_mul_left, tsum_singularRatio_eq_zeta_mul_PNprod N hw, mul_assoc]

/-- **Step (e) of (7.12), complete:** on the shifted vertical line `Re w = 3/2`, integrating
`𝔖(N) · ζ(w) · P_N(w) · H̃₀(w)` yields `-c_φ · 𝔖(N)`. -/
theorem contour_SN_Htilde0_three_halves_PhiSix {N : ℕ} (hN : 0 < N)
    {φ : ℝ → ℂ} {M₆ : ℝ} (hPS : PhiSix φ M₆)
    (hφsym : ∀ u : ℝ, φ u = φ (1 - u)) :
    (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        ((singularSeries N : ℂ) *
          riemannZeta ((3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
          PNprod N ((3 / 2 : ℝ) + (t : ℂ) * Complex.I)) *
          Htilde0 φ ((3 / 2 : ℝ) + (t : ℂ) * Complex.I)
      = -cphiC φ * (singularSeries N : ℂ) := by
  let a : ℕ → ℂ := fun k => if k = 0 then 0 else (singularSeries (k * N) : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  have hasum : Summable (fun k : ℕ => ‖a k‖ * (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_SN_coeff hN (by norm_num : (1 : ℝ) < 3 / 2)
  have hinv := contour_dirichlet_Htilde0_PhiSix hPS (by norm_num : (0 : ℝ) < 3 / 2) hφsym ha0 hasum
  have hcongr : ∀ t : ℝ,
      ((singularSeries N : ℂ) *
        riemannZeta ((3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
        PNprod N ((3 / 2 : ℝ) + (t : ℂ) * Complex.I)) *
        Htilde0 φ ((3 / 2 : ℝ) + (t : ℂ) * Complex.I)
      = (∑' k : ℕ, a k * (((k : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
          Htilde0 φ ((3 / 2 : ℝ) + (t : ℂ) * Complex.I) := by
    intro t
    have hre : (1 : ℝ) < (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
      simp
      norm_num
    rw [← SN_eq_eulerProduct hN hre]
    congr 1
    unfold SN
    refine tsum_congr (fun k => ?_)
    by_cases hk : k = 0
    · subst hk
      simp [a]
    · simp [a, hk]
  simp_rw [hcongr]
  rw [hinv]
  simp [a]

end BandCollapse
