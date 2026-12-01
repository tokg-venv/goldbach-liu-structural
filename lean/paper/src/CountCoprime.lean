import Paper
import PNCount
import Mathlib

/-!
# Proposition 3.5: the linear regime, with coprimality

`card_linear_regime` counts the admissible pairs in the linear regime without
coprimality; in that regime they are the graph of `m |-> N - m` over the window
`[N - X, X]`.  Imposing coprimality restricts the window, and coprimality of `m` and
of `N - m` with `N` agree by `Nat.coprime_self_sub_left`.

This is the count behind the `e^s` term of Proposition 3.5.  The `e^{2s}` asymptotic
needs the higher families and is not done. -/

open MeasureTheory
open Classical

namespace BandCollapse

/-- **Coprimality of the mirror.** -/
theorem coprime_sub_of_coprime {N m : ℕ} (hmN : m ≤ N) (h : Nat.Coprime m N) :
    Nat.Coprime (N - m) N :=
  (Nat.coprime_self_sub_left hmN).mpr h


/-- **The linear-regime count with coprimality.** -/
theorem card_linear_regime_coprime {N X : ℕ} (hN : 0 < N) (hX : X < N) :
    ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)).card
      = ((Finset.Icc (N - X) X).filter
          (fun m => m ≠ N - m ∧ Nat.Coprime m N)).card := by
  have hcongr : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
      (((p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)
        ↔ (p.1 + p.2 = N ∧ p.1 ≠ p.2 ∧ Nat.Coprime p.1 N)) := by
    rintro ⟨m, n⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩ := hp
    constructor
    · rintro ⟨(h | h), hne, hcop⟩
      · exact absurd h (plus_class_empty_of_lt hX hm2 hn2 hne)
      · exact ⟨minus_class_eq hN hX hm1 hm2 hn1 hn2 h, hne, hcop⟩
    · rintro ⟨hsum, hne, hcop⟩
      exact ⟨Or.inr (by rw [hsum]; exact Nat.mod_self N), hne, hcop⟩
  rw [Finset.filter_congr hcongr]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨m, n⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum, hne, hcop⟩ := hp
    exact ⟨⟨by omega, hm2⟩, by omega, hcop⟩
  · rintro ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have h1 : m₁ = m₂ := heq
    have hn1 : n₁ = N - m₁ := by omega
    have hn2 : n₂ = N - m₂ := by omega
    simp [h1, hn1, hn2]
  · rintro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hlo, hhi⟩, hne, hcop⟩ := hm
    refine ⟨(m, N - m), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨?_, hhi⟩, ⟨?_, ?_⟩⟩, ⟨?_, hne, hcop⟩⟩
    · omega
    · omega
    · omega
    · rw [Nat.add_sub_of_le (by omega)]


/-- **The Mobius divisor sum.**  `sum_{d | N} mu(d)` is `1` at `N = 1` and `0` otherwise. -/
theorem sum_moebius_dvd {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ N.divisors, ArithmeticFunction.moebius d) = if N = 1 then 1 else 0 := by
  have h1 : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta :
      ArithmeticFunction ℤ)) N = (1 : ArithmeticFunction ℤ) N := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply] at h1
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun a b => (ArithmeticFunction.moebius : ArithmeticFunction ℤ) a *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at h1
  simp only [ArithmeticFunction.one_apply] at h1
  have hz : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = 1 := by
    intro n hn
    simp [ArithmeticFunction.zeta_apply, hn]
  rw [← h1]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Nat.mem_divisors.mp hi
  have hle : i ≤ N := Nat.le_of_dvd hN hi'.1
  have hpos : N / i ≠ 0 := by
    have h1' : 0 < N / i := Nat.div_pos hle (Nat.pos_of_dvd_of_pos hi'.1 hN)
    omega
  rw [hz (N / i) hpos, mul_one]


/-- **Divisors of `N` that divide `m` are the divisors of the gcd.** -/
theorem divisors_filter_dvd_eq {N m : ℕ} (hN : 0 < N) :
    N.divisors.filter (fun d => d ∣ m) = (N.gcd m).divisors := by
  have hg : 0 < N.gcd m := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left N m) hN
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdN, -⟩, hdm⟩
    exact ⟨Nat.dvd_gcd hdN hdm, hg.ne'⟩
  · rintro ⟨hdg, -⟩
    exact ⟨⟨Nat.dvd_trans hdg (Nat.gcd_dvd_left N m), hN.ne'⟩,
      Nat.dvd_trans hdg (Nat.gcd_dvd_right N m)⟩

/-- **The coprimality indicator as a Mobius divisor sum.** -/
theorem sum_moebius_ite_dvd {N m : ℕ} (hN : 0 < N) :
    (∑ d ∈ N.divisors, if d ∣ m then ArithmeticFunction.moebius d else 0)
      = if Nat.gcd m N = 1 then 1 else 0 := by
  rw [← Finset.sum_filter]
  rw [divisors_filter_dvd_eq (m := m) hN]
  rw [sum_moebius_dvd (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left N m) hN), Nat.gcd_comm]

/-- **The number of integers up to `b` coprime to `N`.**  Mobius inversion of the
coprimality indicator turns the count into a divisor sum of quotients. -/
theorem card_coprime_range (N b : ℕ) (hN : 0 < N) :
    (((Finset.range b).filter (fun e => Nat.Coprime (e + 1) N)).card : ℤ)
      = ∑ d ∈ N.divisors, ArithmeticFunction.moebius d * ((b / d : ℕ) : ℤ) := by
  have hexp : ∀ e : ℕ,
      (if Nat.Coprime (e + 1) N then (1 : ℤ) else 0)
        = ∑ d ∈ N.divisors,
            if d ∣ (e + 1) then ArithmeticFunction.moebius d else 0 := by
    intro e
    rw [sum_moebius_ite_dvd hN]
  rw [← Finset.sum_boole]
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hfac : (∑ e ∈ Finset.range b,
      if d ∣ (e + 1) then ArithmeticFunction.moebius d else 0)
      = ArithmeticFunction.moebius d *
        (∑ e ∈ Finset.range b, if d ∣ (e + 1) then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with hh
    · rw [mul_one]
    · rw [mul_zero]
  rw [hfac, Finset.sum_boole, Nat.card_multiples]

/-- **The coprime count in a window `(a, b]`.** -/
theorem card_coprime_window (N a b : ℕ) (hN : 0 < N) (hab : a ≤ b) :
    (((((Finset.range b).filter (fun e => Nat.Coprime (e + 1) N))
      \ ((Finset.range a).filter (fun e => Nat.Coprime (e + 1) N))).card : ℤ))
      = ∑ d ∈ N.divisors, ArithmeticFunction.moebius d *
          (((b / d : ℕ) : ℤ) - ((a / d : ℕ) : ℤ)) := by
  have hsub : (Finset.range a).filter (fun e => Nat.Coprime (e + 1) N)
      ⊆ (Finset.range b).filter (fun e => Nat.Coprime (e + 1) N) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
    exact ⟨by omega, he.2⟩
  have hle : ((Finset.range a).filter (fun e => Nat.Coprime (e + 1) N)).card
      ≤ ((Finset.range b).filter (fun e => Nat.Coprime (e + 1) N)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub hle,
    card_coprime_range N b hN, card_coprime_range N a hN,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

/-- **A number coprime to `N > 2` is not its own mirror.**  `m = N - m` forces
`N = 2m`, hence `gcd(m, N) = m`, hence `m = 1` and `N = 2`. -/
theorem coprime_ne_sub {N m : ℕ} (hN : 2 < N) (hmN : m ≤ N)
    (hcop : Nat.Coprime m N) : m ≠ N - m := by
  intro h
  have h2 : N = 2 * m := by omega
  have hdvd : m ∣ N := ⟨2, by omega⟩
  have hgcd : Nat.gcd m N = m := Nat.gcd_eq_left hdvd
  rw [Nat.Coprime, hgcd] at hcop
  omega

/-- **The mirror condition is redundant under coprimality.** -/
theorem filter_ne_sub_eq {N X : ℕ} (hN : 2 < N) (hX : X ≤ N) :
    ((Finset.Icc (N - X) X).filter (fun m => m ≠ N - m ∧ Nat.Coprime m N))
      = ((Finset.Icc (N - X) X).filter (fun m => Nat.Coprime m N)) := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h, -, hc⟩
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    have hmN : m ≤ N := by
      simp only [Finset.mem_Icc] at h
      omega
    exact ⟨h, coprime_ne_sub hN hmN hc, hc⟩

/-- **An `Icc` count as a difference of `range` counts.** -/
theorem card_Icc_coprime_eq_sdiff (N c b : ℕ) (_hN : 0 < N) (hc : 1 ≤ c) (_hcb : c ≤ b) :
    (((Finset.Icc c b).filter (fun m => Nat.Coprime m N)).card : ℤ)
      = (((((Finset.range b).filter (fun e => Nat.Coprime (e + 1) N))
        \ ((Finset.range (c - 1)).filter (fun e => Nat.Coprime (e + 1) N))).card : ℤ)) := by
  congr 1
  refine Finset.card_bij (fun m _ => m - 1) ?_ ?_ ?_
  · rintro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, h2⟩, hcp⟩ := hm
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [show m - 1 + 1 = m from Nat.sub_add_cancel (by omega)]
    exact hcp
  · rintro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    omega
  · rintro e he
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨⟨he1, he2⟩, he3⟩ := he
    refine ⟨e + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, he2⟩

/-- **The window count of the linear regime, in closed form.** -/
theorem card_window_coprime_closed (N X : ℕ) (hN : 2 < N) (hX : X < N)
    (hX2 : N < 2 * X) :
    (((Finset.Icc (N - X) X).filter (fun m => Nat.Coprime m N)).card : ℤ)
      = ∑ k ∈ N.divisors, ArithmeticFunction.moebius k *
          (((X / k : ℕ) : ℤ) - (((N - X - 1) / k : ℕ) : ℤ)) := by
  have hNpos : 0 < N := by omega
  have hc : 1 ≤ N - X := by omega
  have hcb : N - X ≤ X := by omega
  rw [card_Icc_coprime_eq_sdiff N (N - X) X hNpos hc hcb]
  exact card_coprime_window N (N - X - 1) X hNpos (by omega)

/-- **Proposition 3.5's linear-regime count, end to end.**  Admissible pairs with
coprimality equal a Mobius divisor sum of floor differences. -/
theorem admissible_coprime_closed (N X : ℕ) (hN : 2 < N) (hX : X < N)
    (hX2 : N < 2 * X) :
    ((((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)).card : ℤ))
      = ∑ k ∈ N.divisors, ArithmeticFunction.moebius k *
          (((X / k : ℕ) : ℤ) - (((N - X - 1) / k : ℕ) : ℤ)) := by
  rw [card_linear_regime_coprime (N := N) (X := X) (by omega) hX]
  rw [filter_ne_sub_eq hN (by omega)]
  exact card_window_coprime_closed N X hN hX hX2

/-- **The fractional part of a floor quotient is in `[0, 1)`.**  For `k > 0`,
`X / k` exceeds its floor by less than one. -/
theorem floor_div_bounds {k X : ℕ} (hk : 0 < k) :
    0 ≤ (X : ℝ) / k - ((X / k : ℕ) : ℝ) ∧
      (X : ℝ) / k - ((X / k : ℕ) : ℝ) < 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdiv : X = k * (X / k) + X % k := (Nat.div_add_mod X k).symm
  constructor
  · have hle : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / k := by
      rw [le_div_iff₀ hkR]
      have h1 : ((X / k : ℕ) : ℝ) * k = ((k * (X / k) : ℕ) : ℝ) := by
        push_cast; ring
      rw [h1]
      have h2 : k * (X / k) ≤ X := by omega
      exact_mod_cast h2
    linarith
  · have hlt : (X : ℝ) / k < ((X / k : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hkR]
      have hmod := Nat.mod_lt X hk
      have h2 : k * (X / k) + k > X := by omega
      have h3 : (X : ℝ) < ((X / k : ℕ) : ℝ) * k + k := by
        have : ((k * (X / k) + k : ℕ) : ℝ) > (X : ℝ) := by exact_mod_cast h2
        push_cast at this
        nlinarith
      nlinarith
    linarith

/-- **A pair of floors differs from the real pair by less than one.**  Replacing
`floor(X/k)` and `floor((N-X-1)/k)` by the real quotients costs less than one in
total, because each fractional part lies in `[0,1)`. -/
theorem floor_pair_error {k N X : ℕ} (hk : 0 < k) :
    |(((X / k : ℕ) : ℝ) - (((N - X - 1) / k : ℕ) : ℝ))
      - ((X : ℝ) / k - (((N - X - 1 : ℕ) : ℝ)) / k)| < 1 := by
  obtain ⟨h1a, h1b⟩ := floor_div_bounds (k := k) (X := X) hk
  obtain ⟨h2a, h2b⟩ := floor_div_bounds (k := k) (X := N - X - 1) hk
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **The Euler totient as a Mobius divisor sum.**  `sum_{d | N} mu(d) * (N / d) = phi(N)`,
obtained by Mobius inversion of `Nat.sum_totient` (`sum_{d | N} phi(d) = N`). -/
theorem sum_moebius_mul_div (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ N.divisors, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ))
      = (Nat.totient N : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n)
  have h2 : (∑ x ∈ N.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℤ) * (x.2 : ℤ))
      = ∑ d ∈ N.divisors, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * (b : ℤ))]
  rw [← h2]
  exact h N hN

/-- **The totient identity over the reals.** -/
theorem sum_moebius_mul_div_real (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ))
      = (Nat.totient N : ℝ) := by
  have h := sum_moebius_mul_div N hN
  have h2 : ((∑ d ∈ N.divisors,
      ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ) : ℤ) : ℝ)
      = ((Nat.totient N : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

/-- **The divided totient identity.** -/
theorem sum_moebius_div_eq (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) / d)
      = (Nat.totient N : ℝ) / N := by
  have h := sum_moebius_mul_div_real N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdvd : d ∣ N := (Nat.mem_divisors.mp hd).1
  have hcast : ((N / d : ℕ) : ℝ) = (N : ℝ) / d :=
    Nat.cast_div hdvd (by exact_mod_cast hdpos.ne')
  rw [hcast]
  field_simp


/-- **The main term of the linear-regime count.**  The divisor sum of real quotients
collapses to `phi(N)/N` times the window length. -/
theorem main_term_eq (N X : ℕ) (hN : 0 < N) :
    (∑ k ∈ N.divisors, (ArithmeticFunction.moebius k : ℝ) *
        ((X : ℝ) / k - ((N - X - 1 : ℕ) : ℝ) / k))
      = (Nat.totient N : ℝ) / N * ((X : ℝ) - ((N - X - 1 : ℕ) : ℝ)) := by
  have hfac : ∀ k ∈ N.divisors, (ArithmeticFunction.moebius k : ℝ) *
      ((X : ℝ) / k - ((N - X - 1 : ℕ) : ℝ) / k)
      = ((X : ℝ) - ((N - X - 1 : ℕ) : ℝ)) *
        ((ArithmeticFunction.moebius k : ℝ) / k) := by
    intro k hk
    have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    field_simp
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_moebius_div_eq N hN]
  ring

/-- **Proposition 3.5's linear-regime count, with its main term and error.**

The count of admissible pairs with coprimality differs from
`phi(N)/N * (2X - N + 1)` by at most the number of divisors of `N`. -/
theorem linear_count_asymptotic (N X : ℕ) (hN : 2 < N) (hX : X < N)
    (hX2 : N < 2 * X) :
    |((((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)).card : ℤ) : ℝ)
      - (Nat.totient N : ℝ) / N * ((X : ℝ) - ((N - X - 1 : ℕ) : ℝ))|
      ≤ N.divisors.card := by
  have hcl := admissible_coprime_closed N X hN hX hX2
  have hsplit : ((((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2
          ∧ Nat.Coprime p.1 N)).card : ℤ) : ℝ)
      = ∑ k ∈ N.divisors, (ArithmeticFunction.moebius k : ℝ) *
          (((X / k : ℕ) : ℝ) - (((N - X - 1) / k : ℕ) : ℝ)) := by
    rw [hcl]
    push_cast
    rfl
  rw [hsplit]
  have hmain := main_term_eq N X (by omega)
  rw [← hmain]
  have hsplit2 : (∑ k ∈ N.divisors,
      (ArithmeticFunction.moebius k : ℝ) *
        (((X / k : ℕ) : ℝ) - (((N - X - 1) / k : ℕ) : ℝ)))
      - (∑ k ∈ N.divisors,
        (ArithmeticFunction.moebius k : ℝ) *
          ((X : ℝ) / k - ((N - X - 1 : ℕ) : ℝ) / k))
      = ∑ k ∈ N.divisors, ((ArithmeticFunction.moebius k : ℝ) *
          (((X / k : ℕ) : ℝ) - (((N - X - 1) / k : ℕ) : ℝ))
          - (ArithmeticFunction.moebius k : ℝ) *
            ((X : ℝ) / k - ((N - X - 1 : ℕ) : ℝ) / k)) := by
    rw [Finset.sum_sub_distrib]
  rw [hsplit2]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc (∑ k ∈ N.divisors, |(ArithmeticFunction.moebius k : ℝ) *
          (((X / k : ℕ) : ℝ) - (((N - X - 1) / k : ℕ) : ℝ))
          - (ArithmeticFunction.moebius k : ℝ) *
            ((X : ℝ) / k - ((N - X - 1 : ℕ) : ℝ) / k)|)
      ≤ ∑ k ∈ N.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
        have hp := floor_pair_error (k := k) (N := N) (X := X) hkpos
        have hmu := ArithmeticFunction.abs_moebius_le_one (n := k)
        have hmuR : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs, ← Int.cast_one]
          exact_mod_cast hmu
        calc _ = |(ArithmeticFunction.moebius k : ℝ)| *
              |(((X / k : ℕ) : ℝ) - (((N - X - 1) / k : ℕ) : ℝ))
                - ((X : ℝ) / k - ((N - X - 1 : ℕ) : ℝ) / k)| := by
              rw [← abs_mul]; ring_nf
          _ ≤ 1 * 1 := by
              apply mul_le_mul hmuR (le_of_lt hp) (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
    _ = (N.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **The window length as `2X - N + 1`.** -/
theorem window_length_cast {N X : ℕ} (hX : X < N) :
    ((N - X - 1 : ℕ) : ℝ) = (N : ℝ) - X - 1 := by
  have h : N - X - 1 + X + 1 = N := by omega
  have h2 : ((N - X - 1 : ℕ) : ℝ) + (X : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast h
  linarith

/-- **The main term in the paper's normalisation.**  With `e^s = 2X/N`, the main term
`phi(N)/N (2X - N + 1)` is `phi(N) (e^s - 1) + phi(N)/N`. -/
theorem main_term_paper_form (N X : ℕ) (hN : 0 < N) (hX : X < N) :
    (Nat.totient N : ℝ) / N * ((X : ℝ) - ((N - X - 1 : ℕ) : ℝ))
      = (Nat.totient N : ℝ) * ((2 : ℝ) * X / N - 1) + (Nat.totient N : ℝ) / N := by
  rw [window_length_cast hX]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  field_simp
  ring_nf

/-- **Coprimality is invariant under adding multiples of `N`.** -/
theorem coprime_add_mul_iff {N m k : ℕ} :
    Nat.Coprime (m + k * N) N ↔ Nat.Coprime m N := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (m + k * N) N, Nat.gcd_comm m N,
    Nat.gcd_add_mul_right_right]

/-- **Coprimality is invariant under subtracting `m` from a multiple of `N`.**
For `1 <= m < N` and `k >= 1`, `kN - m` is coprime to `N` exactly when `m` is. -/
theorem coprime_sub_mul_iff {N m k : ℕ} (_hm1 : 1 ≤ m) (hmN : m ≤ N) (hk : 1 ≤ k) :
    Nat.Coprime (k * N - m) N ↔ Nat.Coprime m N := by
  have hrw : k * N - m = (N - m) + (k - 1) * N := by
    have h1 : 1 * N ≤ k * N := Nat.mul_le_mul_right N hk
    have hexp : (k - 1) * N = k * N - N := by
      rw [Nat.sub_mul, one_mul]
    rw [hexp]
    omega
  rw [hrw, coprime_add_mul_iff, Nat.coprime_self_sub_left hmN]


/-- **Counting one residue class in `[r, X]`.**  There are one plus the number of
multiples of `N` that fit, namely `(X - r)/N + 1`. -/
theorem card_filter_modEq_le (N r X : ℕ) (hN : 0 < N) (hrX : r ≤ X) :
    ((Finset.Icc r X).filter (fun n => n ≡ r [MOD N])).card = (X - r) / N + 1 := by
  have hset : (Finset.Icc r X).filter (fun n => n ≡ r [MOD N])
      = (Finset.range ((X - r) / N + 1)).image (fun k => r + k * N) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hnr, hnX⟩, hmod⟩
      have hdvd : N ∣ n - r := (Nat.modEq_iff_dvd' hnr).mp hmod.symm
      obtain ⟨k, hk⟩ := hdvd
      have h1 : k * N ≤ X - r := by
        rw [mul_comm k N, ← hk]
        exact Nat.sub_le_sub_right hnX r
      have h2 : k ≤ (X - r) / N := (Nat.le_div_iff_mul_le hN).mpr h1
      have h3 : N * k + r = n := by
        rw [← hk]
        exact Nat.sub_add_cancel hnr
      exact ⟨k, Nat.lt_succ_of_le h2, by rw [mul_comm k N, add_comm]; exact h3⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : k ≤ (X - r) / N := by omega
      have h1 : k * N ≤ X - r := (Nat.le_div_iff_mul_le hN).mp hk'
      have h2 : k * N + r ≤ X := (Nat.le_sub_iff_add_le hrX).mp h1
      refine ⟨⟨Nat.le_add_right r (k * N), by rw [add_comm]; exact h2⟩, ?_⟩
      rw [Nat.ModEq]
      exact Nat.add_mul_mod_self_right r k N
  rw [hset]
  have hinj : Function.Injective (fun k => r + k * N) := by
    intro a b h
    have h2 : a * N = b * N := Nat.add_left_cancel h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 : a * N < b * N := Nat.mul_lt_mul_of_pos_right hlt hN
      omega
    · have h3 : b * N < a * N := Nat.mul_lt_mul_of_pos_right hlt hN
      omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- **The same count excluding `n = r`.** -/
theorem card_filter_modEq_ne (N r X : ℕ) (hN : 0 < N) (hrX : r ≤ X) :
    ((Finset.Icc r X).filter (fun n => n ≡ r [MOD N] ∧ n ≠ r)).card = (X - r) / N := by
  have hset : (Finset.Icc r X).filter (fun n => n ≡ r [MOD N] ∧ n ≠ r)
      = ((Finset.Icc r X).filter (fun n => n ≡ r [MOD N])).erase r := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨h1, h2, h3⟩
  have hmem : r ∈ (Finset.Icc r X).filter (fun n => n ≡ r [MOD N]) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hrX⟩, Nat.ModEq.refl r⟩
  rw [hset, Finset.card_erase_of_mem hmem, card_filter_modEq_le N r X hN hrX,
    Nat.add_sub_cancel]

/-- **An interval inside a range.**  The `k` below `b + 1` that are at least `a`
number `b + 1 - a` (and there are none when `a > b`). -/
theorem card_range_filter_ge (a b : ℕ) :
    ((Finset.range (b + 1)).filter (fun k => a ≤ k)).card = b + 1 - a := by
  have h : (Finset.range (b + 1)).filter (fun k => a ≤ k) = Finset.Icc a b := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [h, Nat.card_Icc]

/-- **The number of shifts in the minus family.**  The `k` with
`m/N + 1 <= k <= (X+m)/N` number `(X+m)/N - m/N`. -/
theorem card_minus_family (N m X : ℕ) :
    ((Finset.range ((X + m) / N + 1)).filter (fun k => m / N + 1 ≤ k)).card
      = (X + m) / N - m / N := by
  rw [card_range_filter_ge]
  have h : m / N ≤ (X + m) / N := Nat.div_le_div_right (Nat.le_add_left m X)
  omega

/-- **The shift interval is the shift set.**  For `N > 0`, `m/N < k <= (X+m)/N`
is the same condition as `m < kN <= X + m`. -/
theorem filter_div_iff_mul (N m X : ℕ) (hN : 0 < N) :
    ((Finset.range ((X + m) / N + 1)).filter
        (fun k => m / N < k ∧ k ≤ (X + m) / N))
      = ((Finset.range ((X + m) / N + 1)).filter
        (fun k => m < k * N ∧ k * N ≤ X + m)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (Nat.div_lt_iff_lt_mul hN).mp h2, (Nat.le_div_iff_mul_le hN).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (Nat.div_lt_iff_lt_mul hN).mpr h2, (Nat.le_div_iff_mul_le hN).mpr h3⟩

/-- **A filtered product counts by fibres.** -/
theorem card_filter_product (s t : Finset ℕ) (p : ℕ → ℕ → Prop) [DecidableRel p] :
    ((s ×ˢ t).filter (fun x => p x.1 x.2)).card
      = ∑ a ∈ s, (t.filter (fun b => p a b)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.card_filter]

/-- **The set of admissible partners counted in Proposition 3.5.**  Pairs `(m,n)`
with `m, n <= X`, `n = +-m` mod `N`, `n != m` and `(m,N) = 1`. -/
noncomputable def pairsUpTo (N X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
    (fun p => Nat.Coprime p.1 N ∧
      (p.1 ≡ p.2 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2)

/-- **The pair count as a sum over `m`.** -/
theorem card_pairsUpTo (N X : ℕ) :
    (pairsUpTo N X).card
      = ∑ m ∈ Finset.Icc 1 X,
          ((Finset.Icc 1 X).filter
            (fun n => Nat.Coprime m N ∧
              (m ≡ n [MOD N] ∨ (m + n) % N = 0) ∧ m ≠ n)).card := by
  unfold pairsUpTo
  exact card_filter_product (Finset.Icc 1 X) (Finset.Icc 1 X)
    (fun a b => Nat.Coprime a N ∧ (a ≡ b [MOD N] ∨ (a + b) % N = 0) ∧ a ≠ b)

/-- **Counting the partners below `m`.**  The `n < m` congruent to `m` mod `N` are
`m - kN`, so there are `(m-1)/N` of them. -/
theorem card_filter_modEq_lt (N m : ℕ) (_hN : 0 < N) :
    ((Finset.Icc 1 (m - 1)).filter (fun n => n ≡ m [MOD N])).card = (m - 1) / N := by
  have h0 : (m - 1) / N
      = ((Finset.range (m - 1)).filter (fun e => N ∣ e + 1)).card :=
    (Nat.card_multiples (m - 1) N).symm
  rw [h0]
  refine Finset.card_bij (fun n _ => m - n - 1) ?_ ?_ ?_
  · rintro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    obtain ⟨⟨hn1, hnm⟩, hmod⟩ := hn
    have hle : n ≤ m := by omega
    have hdvd : N ∣ m - n := (Nat.modEq_iff_dvd' hle).mp hmod
    have hpos : 1 ≤ m - n := by omega
    refine ⟨by omega, ?_⟩
    rw [show m - n - 1 + 1 = m - n from Nat.sub_add_cancel hpos]
    exact hdvd
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    omega
  · rintro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨her, hdvd⟩ := he
    have hge : N ≤ e + 1 := Nat.le_of_dvd (by omega) hdvd
    refine ⟨m - e - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.modEq_iff_dvd' (by omega)]
    have hsub : m - (m - e - 1) = e + 1 := by omega
    rw [hsub]
    exact hdvd

/-- **The two families are disjoint.**  For `N > 2` and `m` coprime to `N`, a partner
cannot be both `= m` and `= -m` mod `N`: that would force `N` to divide `2`.
So the plus and minus families never overlap. -/
theorem not_modEq_and_add {N m n : ℕ} (hN : 2 < N) (hcop : Nat.Coprime m N)
    (h1 : n ≡ m [MOD N]) (h2 : (m + n) % N = 0) : False := by
  have h3 : (2 * (m % N)) % N = 0 := by
    have h4 : (m + n) % N = ((m % N) + (n % N)) % N := Nat.add_mod m n N
    rw [h4, h1] at h2
    have h5 : (2 * (m % N)) = (m % N) + (m % N) := by ring
    rw [h5]
    exact h2
  have hdvd : N ∣ 2 * (m % N) := Nat.dvd_of_mod_eq_zero h3
  have hcop' : Nat.Coprime N (m % N) := by
    rw [Nat.Coprime, Nat.gcd_comm N (m % N)]
    have h6 : (m % N).gcd N = m.gcd N := by
      rw [← Nat.gcd_rec N m, Nat.gcd_comm N m]
    rw [h6]
    exact hcop
  have h2dvd : N ∣ 2 := hcop'.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hdvd)
  have := Nat.le_of_dvd (by norm_num) h2dvd
  omega


/-- **The bridge between the two filter shapes.** -/
theorem filter_div_bridge (N m X : ℕ) :
    ((Finset.range ((X + m) / N + 1)).filter (fun k => m / N + 1 ≤ k))
      = ((Finset.range ((X + m) / N + 1)).filter
          (fun k => m / N < k ∧ k ≤ (X + m) / N)) := by
  refine Finset.filter_congr (fun k hk => ?_)
  simp only [Finset.mem_range] at hk
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    omega




/-- **The minus family in terms of `n`.** -/
theorem card_filter_add_mod_zero (N m X : ℕ) (hN : 0 < N) :
    ((Finset.Icc 1 X).filter (fun n => (m + n) % N = 0)).card
      = (X + m) / N - m / N := by
  rw [← card_minus_family (N := N) (m := m) (X := X)]
  refine Finset.card_bij (fun n _ => (m + n) / N) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
    have hdvd : N ∣ m + n := Nat.dvd_of_mod_eq_zero hnp
    have hmn : m + n = (m + n) / N * N := (Nat.div_mul_cancel hdvd).symm
    have hle : (m + n) / N ≤ (X + m) / N := Nat.div_le_div_right (by omega)
    have hlt : m / N < (m + n) / N := by
      rw [Nat.div_lt_iff_lt_mul hN]
      calc m < m + n := by omega
        _ = (m + n) / N * N := hmn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro a ha b hb hab
    obtain ⟨haI, hap⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, -⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hbI, hbp⟩ := Finset.mem_filter.mp hb
    obtain ⟨-, -⟩ := Finset.mem_Icc.mp hbI
    have hadm : m + a = (m + a) / N * N := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hap)).symm
    have hbdm : m + b = (m + b) / N * N := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hbp)).symm
    rw [hab] at hadm
    omega
  · intro k hk
    obtain ⟨hkr, hkp⟩ := Finset.mem_filter.mp hk
    have hk1 : k < (X + m) / N + 1 := Finset.mem_range.mp hkr
    have hlt : m < k * N := (Nat.div_lt_iff_lt_mul hN).mp (by omega)
    have hle : k * N ≤ X + m := (Nat.le_div_iff_mul_le hN).mp (by omega)
    have hkey : m + (k * N - m) = k * N := Nat.add_sub_cancel' (le_of_lt hlt)
    refine ⟨k * N - m, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hkey, mul_comm k N]
      exact Nat.mul_mod_right N k
    · show (m + (k * N - m)) / N = k
      rw [hkey, mul_comm k N]
      exact Nat.mul_div_right k hN





/-- **The below-`m` count in `Ico` form.** -/
theorem card_filter_modEq_Ico (N m : ℕ) (hN : 0 < N) (hm1 : 1 ≤ m) :
    ((Finset.Ico 1 m).filter (fun n => n ≡ m [MOD N])).card = (m - 1) / N := by
  have h : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [h, card_filter_modEq_lt N m hN]

/-- **The plus family splits above and below `m`, for `m >= 1`.**

At `m = 0` the split fails -- `Icc 0 X` contains `n = 0` -- so that case has to be
handled separately, which is why the hypothesis `1 <= m` is required. -/
theorem card_modEq_ne_split (N m X : ℕ) (hN : 0 < N) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ((Finset.Icc 1 X).filter (fun n => n ≡ m [MOD N] ∧ n ≠ m)).card
      = (X - m) / N + (m - 1) / N := by
  have hsplit : (Finset.Icc 1 X).filter (fun n => n ≡ m [MOD N] ∧ n ≠ m)
      = (Finset.Ico 1 m).filter (fun n => n ≡ m [MOD N]) ∪
        ((Finset.Icc m X).filter (fun n => n ≡ m [MOD N] ∧ n ≠ m)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, hmod, hne⟩
      by_cases h : n < m
      · exact Or.inl ⟨⟨hn1, h⟩, hmod⟩
      · exact Or.inr ⟨⟨not_lt.mp h, hnX⟩, hmod, hne⟩
    · rintro (⟨⟨hn1, hnm⟩, hmod⟩ | ⟨⟨hnm, hnX⟩, hmod, hne⟩)
      · exact ⟨⟨hn1, le_trans (le_of_lt hnm) hmX⟩, hmod, ne_of_lt hnm⟩
      · exact ⟨⟨le_trans hm1 hnm, hnX⟩, hmod, hne⟩
  have hdisj : Disjoint ((Finset.Ico 1 m).filter (fun n => n ≡ m [MOD N]))
      ((Finset.Icc m X).filter (fun n => n ≡ m [MOD N] ∧ n ≠ m)) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn2
    exact absurd hn2.1.1 (not_le.mpr hn1.1.2)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_modEq_Ico N m hN hm1,
    card_filter_modEq_ne N m X hN hmX]
  omega

/-- **The number of partners of a fixed `m`.**  For `N > 2`, `m` coprime to `N` and
`m <= X`, the `n <= X` that are `= +-m` mod `N` and not `m` itself number
`(X-m)/N + (m-1)/N + ((X+m)/N - m/N)`. -/
theorem card_fibre (N m X : ℕ) (hN : 2 < N) (hcop : Nat.Coprime m N) (hm1 : 1 ≤ m)
    (hmX : m ≤ X) :
    ((Finset.Icc 1 X).filter
        (fun n => (n ≡ m [MOD N] ∨ (m + n) % N = 0) ∧ n ≠ m)).card
      = (X - m) / N + (m - 1) / N + ((X + m) / N - m / N) := by
  have hNpos : 0 < N := by omega
  have hsplit : (Finset.Icc 1 X).filter
        (fun n => (n ≡ m [MOD N] ∨ (m + n) % N = 0) ∧ n ≠ m)
      = ((Finset.Icc 1 X).filter (fun n => n ≡ m [MOD N] ∧ n ≠ m)) ∪
        ((Finset.Icc 1 X).filter (fun n => (m + n) % N = 0)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hI, (h | h), hne⟩
      · exact Or.inl ⟨hI, h, hne⟩
      · exact Or.inr ⟨hI, h⟩
    · rintro (⟨hI, h, hne⟩ | ⟨hI, h⟩)
      · exact ⟨hI, Or.inl h, hne⟩
      · refine ⟨hI, Or.inr h, ?_⟩
        intro hcon
        exact not_modEq_and_add hN hcop (by rw [hcon]) h
  have hdisj : Disjoint ((Finset.Icc 1 X).filter (fun n => n ≡ m [MOD N] ∧ n ≠ m))
      ((Finset.Icc 1 X).filter (fun n => (m + n) % N = 0)) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2
    exact not_modEq_and_add hN hcop hn1.2.1 hn2.2
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    card_modEq_ne_split N m X hNpos hm1 hmX,
    card_filter_add_mod_zero N m X hNpos]

/-- **The fibre with the coprimality condition written inside.** -/
theorem card_fibre_ite (N m X : ℕ) (hN : 2 < N) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ((Finset.Icc 1 X).filter
        (fun n => Nat.Coprime m N ∧ (m ≡ n [MOD N] ∨ (m + n) % N = 0) ∧ m ≠ n)).card
      = if Nat.Coprime m N then
          (X - m) / N + (m - 1) / N + ((X + m) / N - m / N) else 0 := by
  by_cases hcop : Nat.Coprime m N
  · rw [ite_eq_left hcop]
    have hEq : (Finset.Icc 1 X).filter
          (fun n => Nat.Coprime m N ∧ (m ≡ n [MOD N] ∨ (m + n) % N = 0) ∧ m ≠ n)
        = (Finset.Icc 1 X).filter
          (fun n => (n ≡ m [MOD N] ∨ (m + n) % N = 0) ∧ n ≠ m) := by
      refine Finset.filter_congr (fun n _ => ?_)
      constructor
      · rintro ⟨-, (h | h), hne⟩
        · exact ⟨Or.inl h.symm, fun hc => hne hc.symm⟩
        · exact ⟨Or.inr h, fun hc => hne hc.symm⟩
      · rintro ⟨(h | h), hne⟩
        · exact ⟨hcop, Or.inl h.symm, fun hc => hne hc.symm⟩
        · exact ⟨hcop, Or.inr h, fun hc => hne hc.symm⟩
    rw [hEq, card_fibre N m X hN hcop hm1 hmX]
  · rw [ite_eq_right hcop]
    have hempty : (Finset.Icc 1 X).filter
          (fun n => Nat.Coprime m N ∧ (m ≡ n [MOD N] ∨ (m + n) % N = 0) ∧ m ≠ n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ hn
      exact hcop hn.1
    rw [hempty, Finset.card_empty]

/-- **The pair count as an explicit finite sum.**  This is the exact form of
Proposition 3.5's count: the number of partners summed over the admissible `m`. -/
theorem card_pairsUpTo_eq (N X : ℕ) (hN : 2 < N) :
    (pairsUpTo N X).card
      = ∑ m ∈ Finset.Icc 1 X,
          if Nat.Coprime m N then
            (X - m) / N + (m - 1) / N + ((X + m) / N - m / N) else 0 := by
  rw [card_pairsUpTo]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmX : m ≤ X := (Finset.mem_Icc.mp hm).2
  exact card_fibre_ite N m X hN hm1 hmX

/-- **The coprime count on `Icc 1 X` in the `range X` form** used by
`card_coprime_range`. -/
theorem card_Icc_coprime_eq_range (N X : ℕ) :
    ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card
      = ((Finset.range X).filter (fun e => Nat.Coprime (e + 1) N)).card := by
  refine Finset.card_bij (fun m _ => m - 1) ?_ ?_ ?_
  · rintro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    obtain ⟨⟨hm1, hmX⟩, hcop⟩ := hm
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hm1]
    exact hcop
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    omega
  · rintro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨heX, hcop⟩ := he
    refine ⟨e + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hcop⟩

/-- **The four real quotients sum to `(2X-1)/N`.**  The numerators telescope:
`(X-m) + (m-1) + (X+m) - m = 2X-1` for `1 <= m <= X`. -/
theorem real_sum_eq (N X m : ℕ) (hN : 0 < N) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ((X - m : ℕ) : ℝ) / N + ((m - 1 : ℕ) : ℝ) / N
      + ((X + m : ℕ) : ℝ) / N - (m : ℝ) / N
      = ((2 * X - 1 : ℕ) : ℝ) / N := by
  have h1 : ((X - m : ℕ) : ℝ) = (X : ℝ) - m := by
    have : ((X - m : ℕ) : ℝ) + (m : ℝ) = (X : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hmX
    linarith
  have h2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm1
    linarith
  have h3 : ((2 * X - 1 : ℕ) : ℝ) = 2 * (X : ℝ) - 1 := by
    have hX1 : 1 ≤ 2 * X := by omega
    have hc : ((2 * X - 1 : ℕ) : ℝ) + 1 = ((2 * X : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hX1
    push_cast at hc
    linarith
  rw [h1, h2, h3]
  push_cast
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  field_simp
  ring_nf

/-- **Replacing the four floors by their real values costs at most 4.**  The
difference is `-f1 - f2 - f3 + f4` with each fractional part in `[0,1)`. -/
theorem floor_sum_error (N X m : ℕ) (hN : 0 < N) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    |(((X - m) / N : ℕ) : ℝ) + (((m - 1) / N : ℕ) : ℝ)
      + (((X + m) / N : ℕ) : ℝ) - ((m / N : ℕ) : ℝ)
      - ((2 * X - 1 : ℕ) : ℝ) / N| ≤ 4 := by
  obtain ⟨h1a, h1b⟩ := floor_div_bounds (k := N) (X := X - m) hN
  obtain ⟨h2a, h2b⟩ := floor_div_bounds (k := N) (X := m - 1) hN
  obtain ⟨h3a, h3b⟩ := floor_div_bounds (k := N) (X := X + m) hN
  obtain ⟨h4a, h4b⟩ := floor_div_bounds (k := N) (X := m) hN
  have hsum := real_sum_eq N X m hN hm1 hmX
  rw [abs_le]
  constructor <;> linarith

/-- **The pair count is the main term up to four per admissible `m`.** -/
theorem count_main_term_error (N X : ℕ) (hN : 2 < N) :
    |((pairsUpTo N X).card : ℝ)
      - ((2 * X - 1 : ℕ) : ℝ) / N
        * (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ)|
      ≤ 4 * (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ) := by
  have hNpos : 0 < N := by omega
  have hC : ((pairsUpTo N X).card : ℝ)
      = ∑ m ∈ Finset.Icc 1 X,
          ((if Nat.Coprime m N then
              (X - m) / N + (m - 1) / N + ((X + m) / N - m / N) else 0 : ℕ) : ℝ) := by
    rw [card_pairsUpTo_eq N X hN]
    push_cast
    rfl
  have hR : ((2 * X - 1 : ℕ) : ℝ) / N
        * (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ)
      = ∑ m ∈ Finset.Icc 1 X,
          (if Nat.Coprime m N then ((2 * X - 1 : ℕ) : ℝ) / N else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hC, hR, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc (∑ m ∈ Finset.Icc 1 X,
        |((if Nat.Coprime m N then
            (X - m) / N + (m - 1) / N + ((X + m) / N - m / N) else 0 : ℕ) : ℝ)
          - (if Nat.Coprime m N then ((2 * X - 1 : ℕ) : ℝ) / N else 0)|)
      ≤ ∑ m ∈ Finset.Icc 1 X, (if Nat.Coprime m N then (4 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm
        by_cases hc : Nat.Coprime m N
        · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
          have hle : m / N ≤ (X + m) / N := Nat.div_le_div_right (by omega)
          push_cast [Nat.cast_sub hle]
          convert floor_sum_error N X m hNpos hm1 hmX using 2
          ring
        · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
          simp
    _ = 4 * (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The coprime count is `phi(N)/N * X` up to one per divisor.** -/
theorem coprime_count_error (N X : ℕ) (hN : 0 < N) :
    |((((Finset.range X).filter (fun e => Nat.Coprime (e + 1) N)).card : ℝ))
      - (Nat.totient N : ℝ) / N * X| ≤ N.divisors.card := by
  have h1 : (((Finset.range X).filter (fun e => Nat.Coprime (e + 1) N)).card : ℝ)
      = ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ) := by
    have h := card_coprime_range N X hN
    have h2 : ((∑ d ∈ N.divisors,
        ArithmeticFunction.moebius d * ((X / d : ℕ) : ℤ) : ℤ) : ℝ)
        = ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [← h2, ← h]
    push_cast
    rfl
  have h3 : (Nat.totient N : ℝ) / N * X
      = ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / d) := by
    rw [← sum_moebius_div_eq N hN, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  rw [h1, h3, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc (∑ d ∈ N.divisors, |(ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ)
        - (ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / d)|)
      ≤ ∑ d ∈ N.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        obtain ⟨hfa, hfb⟩ := floor_div_bounds (k := d) (X := X) hdpos
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs, ← Int.cast_one]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc _ = |(ArithmeticFunction.moebius d : ℝ)| * |((X / d : ℕ) : ℝ) - (X : ℝ) / d| := by
              rw [← abs_mul]; ring_nf
          _ ≤ 1 * 1 := by
              refine mul_le_mul hmu ?_ (abs_nonneg _) (by norm_num)
              rw [abs_le]
              constructor <;> linarith
          _ = 1 := by norm_num
    _ = (N.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]


/-- **The pair count is `(2X-1)/N * phi(N)/N * X` up to the two error terms.** -/
theorem count_asymptotic_error (N X : ℕ) (hN : 2 < N) :
    |((pairsUpTo N X).card : ℝ)
      - ((2 * X - 1 : ℕ) : ℝ) / N * ((Nat.totient N : ℝ) / N * X)|
      ≤ 4 * (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ)
        + ((2 * X - 1 : ℕ) : ℝ) / N * (N.divisors.card : ℝ) := by
  have hNpos : 0 < N := by omega
  have h1 := count_main_term_error N X hN
  have h2 := coprime_count_error N X hNpos
  have h3 : (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ)
      = (((Finset.range X).filter (fun e => Nat.Coprime (e + 1) N)).card : ℝ) := by
    rw [card_Icc_coprime_eq_range]
  have h2' : |((((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ))
      - (Nat.totient N : ℝ) / N * X| ≤ (N.divisors.card : ℝ) := by
    rw [h3]; exact h2
  have hc0 : (0 : ℝ) ≤ ((2 * X - 1 : ℕ) : ℝ) / N := by positivity
  have key : ((pairsUpTo N X).card : ℝ)
      - ((2 * X - 1 : ℕ) : ℝ) / N * ((Nat.totient N : ℝ) / N * X)
      = (((pairsUpTo N X).card : ℝ)
          - ((2 * X - 1 : ℕ) : ℝ) / N
            * (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ))
        + ((2 * X - 1 : ℕ) : ℝ) / N
          * ((((Finset.Icc 1 X).filter (fun m => Nat.Coprime m N)).card : ℝ)
            - (Nat.totient N : ℝ) / N * X) := by ring
  rw [key]
  obtain ⟨h1lo, h1hi⟩ := abs_le.mp h1
  obtain ⟨h2lo, h2hi⟩ := abs_le.mp h2'
  rw [abs_le]
  constructor
  · nlinarith [h1lo, h2lo, hc0]
  · nlinarith [h1hi, h2hi, hc0]
end BandCollapse