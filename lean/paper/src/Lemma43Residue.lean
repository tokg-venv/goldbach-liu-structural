import H0Seven12Arith
import H0Seven12SN
import PNFactor
import PNProdHol
import EulerFactor43
import Mathlib

/-!
# Lemma 4.3, the residue (4.5): `S(N) P_N(1) = N / phi(N)`

This module assembles the Euler-product computation behind (4.5).  Write

* `a_p = 1 - (p-1)^{-2}`,
* `b_p = 1 + 1/(p(p-2))`,

so that `a_p * b_p = 1` for odd `p` (the identity used in the paper), and
`(p-1)/(p-2) = p/(p-1) * a_p`.

Let `D` be the finite set of odd primes dividing `N`, `C_2` the twin prime
constant and `P_N(1) = prod_{p odd, p ∤ N} b_p`.  Splitting
`C_2 = prod_{all odd p} a_p = (prod_{p in D} a_p) * (prod_{p ∉ D} a_p)` and
inverting the complement gives

  `P_N(1) = (prod_{p in D} a_p) / C_2`.

Then

  `S(N) P_N(1) = 2 C_2 * prod_{p in D} (p-1)/(p-2) * (prod_{p in D} a_p) / C_2`
               `= 2 * prod_{p in D} p/(p-1) = N / phi(N)`,

the last step using that `N` is **even** (for odd `N` the right-hand side is
`2N/phi(N)`; the Goldbach context only has even `N`).

The formalisation is broken into: the finite set `D` and the rewriting of
`singularSeries` as a product over `D`; the two local identities; the `tprod`
splitting; and the Euler-product formula for `N/phi(N)`.
-/

open Filter
open scoped BigOperators Topology Filter

namespace BandCollapse

/-! ## The odd prime divisors of `N`, as a finite set of `OddPrime` -/

/-- The element of `OddPrime` attached to an odd prime divisor of `N`. -/
noncomputable def oddPrimeOfMem (N p : ℕ)
    (hp : p ∈ N.primeFactors.filter (fun q => q ≠ 2)) : OddPrime :=
  ⟨⟨p, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩,
   (Finset.mem_filter.mp hp).2⟩

@[simp] lemma oddPrimeOfMem_coe (N p : ℕ)
    (hp : p ∈ N.primeFactors.filter (fun q => q ≠ 2)) :
    (oddPrimeOfMem N p hp : ℕ) = p := rfl

/-- The odd prime divisors of `N`, as a `Finset OddPrime`. -/
noncomputable def oddPrimeDivisors (N : ℕ) : Finset OddPrime :=
  (N.primeFactors.filter (fun p => p ≠ 2)).attach.map
    ⟨fun x => oddPrimeOfMem N x.1 x.2,
     fun a b hab => by
       have hh : (a : ℕ) = (b : ℕ) := by
         have h2 := congrArg (fun p : OddPrime => (p : ℕ)) hab
         simpa using h2
       exact Subtype.ext hh⟩

/-- Membership in `oddPrimeDivisors N` is divisibility. -/
lemma mem_oddPrimeDivisors {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (⟨⟨p, hp⟩, h2⟩ : OddPrime) ∈ oddPrimeDivisors N ↔ p ∣ N := by
  unfold oddPrimeDivisors
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, -, hxp⟩
    have hval : x.1 = p := by
      have h := congrArg (fun q : OddPrime => (q : ℕ)) hxp
      simpa [oddPrimeOfMem] using h
    have hpf : x.1 ∈ N.primeFactors := (Finset.mem_filter.mp x.2).1
    have hdvd : x.1 ∣ N := Nat.dvd_of_mem_primeFactors hpf
    rwa [hval] at hdvd
  · intro hdvd
    refine ⟨⟨p, ?_⟩, Finset.mem_attach _ _, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN.ne'⟩, h2⟩
    · exact Subtype.ext (Subtype.ext rfl)

/-- The complement of the odd prime divisors is the index type of `P_N`. -/
noncomputable def pnEquiv (N : ℕ) (hN : 0 < N) :
    {p : OddPrime // p ∉ oddPrimeDivisors N} ≃
    {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} where
  toFun p :=
    ⟨(p.1 : ℕ), p.1.1.2,
     by
       have h2 : 2 ≤ (p.1.1 : ℕ) := p.1.1.2.two_le
       have hne : (p.1.1 : ℕ) ≠ 2 := p.1.2
       exact lt_of_le_of_ne h2 hne.symm,
     by
       intro hdvd
       exact p.2 ((mem_oddPrimeDivisors hN p.1.1.2 p.1.2).mpr hdvd)⟩
  invFun q :=
    ⟨⟨⟨q.1, q.2.1⟩, Nat.ne_of_gt q.2.2.1⟩, by
      intro hmem
      exact q.2.2.2 ((mem_oddPrimeDivisors hN q.2.1 (Nat.ne_of_gt q.2.2.1)).mp hmem)⟩
  left_inv := by intro p; exact Subtype.ext (Subtype.ext rfl)
  right_inv := by intro q; exact Subtype.ext rfl

/-- **`singularSeries` as a product over the odd prime divisors.** -/
theorem singularSeries_eq_prod_oddPrimeDivisors {N : ℕ} (hN : 0 < N) :
    singularSeries N = 2 * twinPrimeConstant *
      ∏ p ∈ oddPrimeDivisors N, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2) := by
  unfold singularSeries oddPrimeDivisors
  rw [Finset.prod_map]
  congr 1
  rw [← Finset.prod_attach]
  rfl

/-! ## The two local identities -/

/-- `a_p * b_p = 1` for an odd prime `p`. -/
theorem a_mul_b (p : OddPrime) :
    (1 - primeShiftSq p) *
      (1 + 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 2))) = 1 := by
  have hp : (2 : ℝ) < ((p : ℕ) : ℝ) := by
    have hgt : 2 < (p : ℕ) := by
      have h2 := p.1.2.two_le
      have hne := p.2
      omega
    exact_mod_cast hgt
  have h := eulerFactor_identity hp
  simpa [primeShiftSq] using h

/-- `b_p = a_p⁻¹` for an odd prime `p`. -/
theorem b_eq_inv_a (p : OddPrime) :
    1 + 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 2)) = (1 - primeShiftSq p)⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (a_mul_b p)

/-- `(p-1)/(p-2) * a_p = p/(p-1)` for an odd prime `p`. -/
theorem ratio_mul_a (p : OddPrime) :
    ((((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)) * (1 - primeShiftSq p)
      = ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) := by
  have hp : (2 : ℝ) < ((p : ℕ) : ℝ) := by
    have hgt : 2 < (p : ℕ) := by
      have h2 := p.1.2.two_le
      have hne := p.2
      omega
    exact_mod_cast hgt
  have h1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have h2 : ((p : ℕ) : ℝ) - 2 ≠ 0 := by linarith
  have h0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
  unfold primeShiftSq
  field_simp
  ring

/-! ## The `PN` side: transporting the product to the complement -/

/-- The `PN` factor at a prime `p`, as a real number. -/
noncomputable def bFactor (p : ℕ) : ℝ :=
  1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))

/-- The complex `PN` factor is the cast of the real one. -/
lemma PN_factor_eq_coe {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (1 + (p : ℂ) ^ (-1 : ℂ) / ((p : ℂ) - 2)) = ((bFactor p : ℝ) : ℂ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpow : (p : ℂ) ^ (-1 : ℂ) = (((p : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    have h := Complex.ofReal_cpow hp0.le (-1)
    simpa using h.symm
  have hden : (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcpow, hden, Real.rpow_neg_one]
  unfold bFactor
  push_cast
  have hp0c : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp2c : ((p : ℂ) - 2) ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h : ((p : ℂ) - 2) = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h]
    exact_mod_cast (by linarith : (p : ℝ) - 2 ≠ 0)
  field_simp

/-- The product over `oddPrimeDivisors N` of any function of the prime. -/
lemma prod_oddPrimeDivisors_eq {N : ℕ} (f : ℕ → ℝ) :
    (∏ p ∈ oddPrimeDivisors N, f (p : ℕ))
      = ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2), f p := by
  unfold oddPrimeDivisors
  rw [Finset.prod_map]
  trans ∏ x ∈ (N.primeFactors.filter (fun p => p ≠ 2)).attach, f (x : ℕ)
  · exact Finset.prod_congr rfl (fun x _ => rfl)
  · exact Finset.prod_attach _ _

/-- Summability of the `PN` term over the index type. -/
lemma summable_PN_bFactor_term {N : ℕ} :
    Summable (fun q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      1 / ((q : ℝ) * ((q : ℝ) - 2))) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hcomp : Summable (fun q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (q : ℝ) ^ (-2 : ℝ)) := hbase.subtype _
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hcomp.mul_left 3)
  · have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast q.2.2.1
    have : 0 < (q : ℝ) * ((q : ℝ) - 2) := by positivity
    positivity
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have h : 3 ≤ (q : ℕ) := by have := q.2.2.1; omega
      exact_mod_cast h
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    have hkey : 1 / ((q : ℝ) * ((q : ℝ) - 2)) ≤ 3 / (q : ℝ) ^ 2 := by
      have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast q.2.2.1
      rw [div_le_div_iff₀ (by nlinarith : (0:ℝ) < (q:ℝ) * ((q:ℝ) - 2)) (by positivity)]
      nlinarith [hq3, hq0]
    calc 1 / ((q : ℝ) * ((q : ℝ) - 2)) ≤ 3 / (q : ℝ) ^ 2 := hkey
      _ = 3 * (q : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hq0.le, Real.rpow_two, div_eq_mul_inv]

/-- `Multipliable` for the real `PN` factors over the index type. -/
lemma multipliable_PN_bFactor {N : ℕ} :
    Multipliable (fun q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} => bFactor (q : ℕ)) := by
  have h := Real.multipliable_one_add_of_summable (summable_PN_bFactor_term (N := N))
  simpa [bFactor] using h

/-- **`PNprod N 1` as the real product over the index type, cast to `ℂ`.** -/
theorem PNprod_one_eq_coe {N : ℕ} :
    PNprod N 1
      = ((∏' q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}, bFactor (q : ℕ) : ℝ) : ℂ) := by
  rw [PNprod]
  have hpoint : ∀ q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
      (1 + (q : ℂ) ^ (-1 : ℂ) / ((q : ℂ) - 2)) = ((bFactor (q : ℕ) : ℝ) : ℂ) := by
    intro q
    exact PN_factor_eq_coe q.2.1 q.2.2.1
  simp only [hpoint]
  exact (multipliable_PN_bFactor (N := N)).map_tprod Complex.ofRealHom Complex.continuous_ofReal |>.symm

/-- **The same product over the complement of the odd prime divisors of `N`.** -/
theorem PNprod_one_eq_compl {N : ℕ} (hN : 0 < N) :
    PNprod N 1
      = ((∏' c : {p : OddPrime // p ∉ oddPrimeDivisors N}, bFactor (c.1 : ℕ) : ℝ) : ℂ) := by
  rw [PNprod_one_eq_coe]
  congr 1
  have hmap : (∏' q : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}, bFactor (q : ℕ))
      = ∏' c : {p : OddPrime // p ∉ oddPrimeDivisors N}, bFactor (c.1 : ℕ) := by
    rw [← Equiv.tprod_eq (pnEquiv N hN).symm]
    rfl
  exact hmap

/-! ## The residue (4.5) -/


/-! ## The Euler-product formula for `N / phi(N)` -/

/-- `N / phi(N) = prod_{p | N} p/(p-1)`. -/
lemma totient_ratio {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / Nat.totient N = ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors N
  have hR : (Nat.totient N : ℝ) * ∏ p ∈ N.primeFactors, (p : ℝ)
      = (N : ℝ) * ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    have h' := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast at h'
    have hQcast : (∏ i ∈ N.primeFactors, (((i - 1 : ℕ)) : ℝ))
        = ∏ i ∈ N.primeFactors, ((i : ℝ) - 1) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi2 := (Nat.prime_of_mem_primeFactors hi).two_le
      rw [Nat.cast_sub (by omega : 1 ≤ i)]
      norm_num
    rw [hQcast] at h'
    exact h'
  have hφ : (Nat.totient N : ℝ) ≠ 0 := by
    have := Nat.totient_pos.mpr hN
    exact_mod_cast this.ne'
  have hP : (∏ p ∈ N.primeFactors, (p : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    have := Nat.pos_of_mem_primeFactors hp
    exact_mod_cast this.ne'
  have hQ : (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hPQ : (∏ p ∈ N.primeFactors, (p : ℝ)) /
      (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) = (N : ℝ) / Nat.totient N := by
    rw [div_eq_div_iff hQ hφ]
    linarith [hR]
  calc (N : ℝ) / Nat.totient N
      = (∏ p ∈ N.primeFactors, (p : ℝ)) /
          (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) := hPQ.symm
    _ = ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
        (Finset.prod_div_distrib _ _).symm

/-- For even `N`, `N / phi(N) = 2 * prod_{p odd, p | N} p/(p-1)`. -/
lemma totient_ratio_even {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N) :
    (N : ℝ) / Nat.totient N
      = 2 * ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) / ((p : ℝ) - 1) := by
  rw [totient_ratio hN]
  have h2mem : 2 ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, heven, hN.ne'⟩
  have hsplit : (∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1))
      = (2 : ℝ) * ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (i := 2)
      (f := fun p : ℕ => (p:ℝ)/((p:ℝ)-1)) (fun h => absurd h (by simpa using h2mem))]
    congr 1
    · norm_num
    · rw [Finset.sdiff_singleton_eq_erase, Finset.filter_ne']
  rw [hsplit]

/-! ## The logarithmic assembly of (4.5) -/

/-- Positivity of the `PN` factor `b_p`. -/
lemma bFactor_pos {p : ℕ} (hp : 2 < p) : 0 < bFactor p := by
  unfold bFactor
  have hp' : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    positivity
  positivity

/-- Positivity of `a_p = 1 - (p-1)^{-2}`. -/
lemma a_pos (p : OddPrime) : 0 < 1 - primeShiftSq p := twin_factor_pos p

/-- `log b_p = - log a_p`. -/
lemma log_bFactor_eq (p : OddPrime) :
    Real.log (bFactor (p : ℕ)) = - Real.log (1 - primeShiftSq p) := by
  have h := b_eq_inv_a p
  have ha : 0 < 1 - primeShiftSq p := a_pos p
  unfold bFactor
  rw [h, Real.log_inv]

/-- Summability of the logarithms of `a_p` over the odd primes. -/
lemma log_summable_odd : Summable (fun p : OddPrime => Real.log (1 - primeShiftSq p)) := by
  have h := Real.summable_log_one_add_of_summable summable_primeShiftSq_odd.neg
  simpa [sub_eq_add_neg] using h

set_option maxHeartbeats 800000 in
/-- **The real form of (4.5)**, stated for an abstract finite set `D` of odd
primes that is the set of odd prime divisors of `N`. -/
lemma real_key_gen (D : Finset OddPrime) {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N)
    (hD : D = oddPrimeDivisors N) :
    (2 * twinPrimeConstant * (∏ p ∈ D, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)))
      * (∏' c : ↥((D : Set OddPrime)ᶜ), bFactor (c.1 : ℕ))
      = (N : ℝ) / Nat.totient N := by
  have hlog : Summable (fun p : OddPrime => Real.log (1 - primeShiftSq p)) := log_summable_odd
  have hsplit := hlog.sum_add_tsum_compl (s := D)
  have hAcsum : Summable (fun c : ↥((D : Set OddPrime)ᶜ) =>
      Real.log (1 - primeShiftSq c.1)) := hlog.subtype _
  have hA : (∏ p ∈ D, (1 - primeShiftSq p))
      = Real.exp (∑ p ∈ D, Real.log (1 - primeShiftSq p)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _ => (Real.exp_log (a_pos p)).symm)
  have hAc : (∏' c : ↥((D : Set OddPrime)ᶜ), (1 - primeShiftSq c.1))
      = Real.exp (∑' c : ↥((D : Set OddPrime)ᶜ),
          Real.log (1 - primeShiftSq c.1)) :=
    (@Real.rexp_tsum_eq_tprod ↥((D : Set OddPrime)ᶜ)
      (fun c => 1 - primeShiftSq c.1) (fun c => a_pos c.1) hAcsum).symm
  have hC2 : twinPrimeConstant
      = (∏ p ∈ D, (1 - primeShiftSq p))
        * (∏' c : ↥((D : Set OddPrime)ᶜ), (1 - primeShiftSq c.1)) := by
    have hexp : twinPrimeConstant = Real.exp (∑' p : OddPrime,
        Real.log (1 - primeShiftSq p)) :=
      (@Real.rexp_tsum_eq_tprod OddPrime
        (fun p => 1 - primeShiftSq p) (fun p => a_pos p) hlog).symm
    rw [hexp, ← hsplit, Real.exp_add, ← hA, ← hAc]
  have hBsum : Summable (fun c : ↥((D : Set OddPrime)ᶜ) =>
      Real.log (bFactor (c.1 : ℕ))) := by
    have hcongr : (fun c : ↥((D : Set OddPrime)ᶜ) => Real.log (bFactor (c.1 : ℕ)))
        = fun c => - Real.log (1 - primeShiftSq c.1) := by
      funext c
      exact log_bFactor_eq c.1
    rw [hcongr]
    exact hAcsum.neg
  have hB : (∏' c : ↥((D : Set OddPrime)ᶜ), bFactor (c.1 : ℕ))
      = (∏' c : ↥((D : Set OddPrime)ᶜ), (1 - primeShiftSq c.1))⁻¹ := by
    have hexpB : (∏' c : ↥((D : Set OddPrime)ᶜ), bFactor (c.1 : ℕ))
        = Real.exp (∑' c : ↥((D : Set OddPrime)ᶜ),
            Real.log (bFactor (c.1 : ℕ))) :=
      (@Real.rexp_tsum_eq_tprod ↥((D : Set OddPrime)ᶜ)
        (fun c => bFactor (c.1 : ℕ)) (fun c => bFactor_pos (by
          have h2 : 2 ≤ (c.1.1 : ℕ) := c.1.1.2.two_le
          have hne : (c.1.1 : ℕ) ≠ 2 := c.1.2
          exact lt_of_le_of_ne h2 hne.symm)) hBsum).symm
    rw [hexpB]
    have hcongr : (fun c : ↥((D : Set OddPrime)ᶜ) => Real.log (bFactor (c.1 : ℕ)))
        = fun c => - Real.log (1 - primeShiftSq c.1) := by
      funext c
      exact log_bFactor_eq c.1
    rw [hcongr, tsum_neg, Real.exp_neg, ← hAc]
  have hAcpos : 0 < (∏' c : ↥((D : Set OddPrime)ᶜ), (1 - primeShiftSq c.1)) := by
    rw [hAc]
    exact Real.exp_pos _
  have hCB : twinPrimeConstant
      * (∏' c : ↥((D : Set OddPrime)ᶜ), bFactor (c.1 : ℕ))
      = ∏ p ∈ D, (1 - primeShiftSq p) := by
    rw [hC2, hB]
    field_simp [hAcpos.ne']
  have hQ : (∏ p ∈ D, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2))
      * (∏ p ∈ D, (1 - primeShiftSq p))
      = ∏ p ∈ D, (((p : ℕ) : ℝ)) / (((p : ℕ) : ℝ) - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => ratio_mul_a p)
  calc (2 * twinPrimeConstant
        * (∏ p ∈ D, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)))
        * (∏' c : ↥((D : Set OddPrime)ᶜ), bFactor (c.1 : ℕ))
      = 2 * (∏ p ∈ D, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2))
          * (twinPrimeConstant
            * (∏' c : ↥((D : Set OddPrime)ᶜ), bFactor (c.1 : ℕ))) := by ring
    _ = 2 * (∏ p ∈ D, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2))
          * (∏ p ∈ D, (1 - primeShiftSq p)) := by rw [hCB]
    _ = 2 * ((∏ p ∈ D, (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2))
          * (∏ p ∈ D, (1 - primeShiftSq p))) := by ring
    _ = 2 * ∏ p ∈ D, (((p : ℕ) : ℝ)) / (((p : ℕ) : ℝ) - 1) := by rw [hQ]
    _ = 2 * ∏ p ∈ N.primeFactors.filter (fun p => p ≠ 2),
          (p : ℝ) / ((p : ℝ) - 1) := by
        rw [hD, prod_oddPrimeDivisors_eq (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    _ = (N : ℝ) / Nat.totient N := (totient_ratio_even hN heven).symm

set_option maxHeartbeats 800000 in
/-- **The real form of (4.5).** -/
lemma real_key {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N) :
    (2 * twinPrimeConstant * (∏ p ∈ oddPrimeDivisors N,
        (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)))
      * (∏' c : {p : OddPrime // p ∉ oddPrimeDivisors N}, bFactor (c.1 : ℕ))
      = (N : ℝ) / Nat.totient N := by
  exact real_key_gen (oddPrimeDivisors N) hN heven rfl

set_option maxHeartbeats 800000 in
/-- **Lemma 4.3, (4.5), for even `N`:** `S(N) * P_N(1) = N / phi(N)`.

For odd `N` the right-hand side is `2N/phi(N)` (since `N/phi(N)` has no
factor `2`); the Goldbach context only uses even `N`. -/
theorem singularSeries_mul_PNprod_one {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N) :
    (singularSeries N : ℂ) * PNprod N 1 = ((N : ℝ) / Nat.totient N : ℂ) := by
  rw [PNprod_one_eq_compl hN, singularSeries_eq_prod_oddPrimeDivisors hN]
  have hreal := real_key (N := N) hN heven
  rw [← Complex.ofReal_mul]
  rw [hreal, Complex.ofReal_div]
  push_cast
  ring

set_option maxHeartbeats 800000 in
/-- **Lemma 4.3, (4.5), in residue form.**  Along `Re w > 1`, `w → 1`,

  `(w - 1) S_N(w) → N / phi(N)`.

This is the literal residue statement; `SN_eq_eulerProduct` rewrites `S_N` near
`1` as `S(N) ζ(w) P_N(w)`, `riemannZeta_residue_one` gives
`(w-1) ζ(w) → 1`, and `PNprod_differentiableAt` gives `P_N(w) → P_N(1)`.  The
limit value is `S(N) P_N(1) = N/phi(N)` by `singularSeries_mul_PNprod_one`.
The filter is restricted to `Re w > 1` because `SN` is defined as the
Dirichlet series, not yet as its meromorphic continuation. -/
theorem SN_residue {N : ℕ} (hN : 0 < N) (heven : 2 ∣ N) :
    Tendsto (fun w : ℂ => (w - 1) * SN N w)
      (𝓝[≠] (1 : ℂ) ⊓ 𝓟 {w : ℂ | 1 < w.re})
      (𝓝 ((N : ℂ) / (Nat.totient N : ℂ))) := by
  have hF_ne : 𝓝[≠] (1 : ℂ) ⊓ 𝓟 {w : ℂ | 1 < w.re} ≤ 𝓝[≠] (1 : ℂ) := inf_le_left
  have hzeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w)
      (𝓝[≠] (1 : ℂ) ⊓ 𝓟 {w : ℂ | 1 < w.re}) (𝓝 1) :=
    riemannZeta_residue_one.mono_left hF_ne
  have hP : Tendsto (fun w : ℂ => PNprod N w)
      (𝓝[≠] (1 : ℂ) ⊓ 𝓟 {w : ℂ | 1 < w.re}) (𝓝 (PNprod N 1)) := by
    have hd : DifferentiableAt ℂ (fun w : ℂ => PNprod N w) 1 :=
      PNprod_differentiableAt (by norm_num)
    exact hd.continuousAt.mono_left (le_trans inf_le_left nhdsWithin_le_nhds)
  have hprod := (hzeta.const_mul (singularSeries N : ℂ)).mul hP
  have hval : (singularSeries N : ℂ) * 1 * PNprod N 1
      = (N : ℂ) / (Nat.totient N : ℂ) := by
    rw [mul_one]
    exact singularSeries_mul_PNprod_one hN heven
  rw [hval] at hprod
  refine hprod.congr' ?_
  have hmem : {w : ℂ | 1 < w.re} ∈ (𝓝[≠] (1 : ℂ) ⊓ 𝓟 {w : ℂ | 1 < w.re}) :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hmem] with w hw
  rw [SN_eq_eulerProduct hN hw]
  ring

end BandCollapse
