import Mathlib

/-!
# Support-range lemmas for the general matrix-element identity

Paper: section 6, Theorem 6.1, and Remark 6.2 (finiteness of the k-range).

The identity

    <T_N v_g, v_f> = (Lambda-sum) - (model sum)

is a *finite* sum.  The two congruence classes contribute only for

    l in (a_g - b_f, b_g - a_f)      (+-class)
    l in (a_f + a_g, b_f + b_g)      (minus-class)

and the model kernel J(k) = int f(u) (g(u+k) - g(k-u)) du vanishes beyond
the same threshold.  This is what makes the number of shifts finite and
independent of N.  Everything here is elementary real analysis: no number
theory, no GRH.
-/

open MeasureTheory

namespace BandCollapse

variable {a_f b_f a_g b_g : ℝ}

/-- The two supports are separated: 0 < a_f <= b_f < a_g <= b_g. -/
structure Separated (a_f b_f a_g b_g : ℝ) : Prop where
  a_f_pos : 0 < a_f
  le_bf : a_f ≤ b_f
  lt_ag : b_f < a_g
  le_bg : a_g ≤ b_g

/-- Plus-class vanishing.  If l > b_g - a_f, no u in [a_f, b_f] has
u + l in [a_g, b_g]. -/
lemma plus_class_vanishes (l : ℝ) (hl : b_g - a_f < l) :
    ¬ ∃ u : ℝ, a_f ≤ u ∧ u ≤ b_f ∧ a_g ≤ u + l ∧ u + l ≤ b_g := by
  rintro ⟨u, h1, h2, h3, h4⟩
  have h5 : b_g < u + l := by linarith
  linarith

/-- Minus-class vanishing.  If l > b_f + b_g, no u in [a_f, b_f] has
l - u in [a_g, b_g]. -/
lemma minus_class_vanishes (l : ℝ) (hl : b_f + b_g < l) :
    ¬ ∃ u : ℝ, a_f ≤ u ∧ u ≤ b_f ∧ a_g ≤ l - u ∧ l - u ≤ b_g := by
  rintro ⟨u, h1, h2, h3, h4⟩
  have h5 : b_g < l - u := by linarith
  linarith

/-- The plus-class begins at l >= 1, because the supports are separated. -/
lemma plus_class_pos (h : Separated a_f b_f a_g b_g) : 0 < a_g - b_f := by
  have := h.lt_ag; linarith

/-- One bound controls both classes: every contributing shift satisfies
l <= max (b_g - a_f) (b_f + b_g).  Hence the shift set is bounded, and the
number of shifts is finite and independent of N. -/
lemma shifts_bdd_above (_h : Separated a_f b_f a_g b_g) :
    ∀ l : ℝ, (∃ u : ℝ, a_f ≤ u ∧ u ≤ b_f ∧
        ((a_g ≤ u + l ∧ u + l ≤ b_g) ∨ (a_g ≤ l - u ∧ l - u ≤ b_g))) →
      l ≤ max (b_g - a_f) (b_f + b_g) := by
  intro l ⟨u, h1, h2, hcase⟩
  rcases hcase with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have he : l = (u + l) - u := by ring
    rw [he]
    have hb : (u + l) - u ≤ b_g - a_f := by linarith
    exact le_trans hb (le_max_left _ _)
  · have he : l = (l - u) + u := by ring
    rw [he]
    have hb : (l - u) + u ≤ b_g + b_f := by linarith
    have hmax : b_g + b_f ≤ max (b_g - a_f) (b_f + b_g) := by
      have hcomm : b_g + b_f = b_f + b_g := by ring
      rw [hcomm]; exact le_max_right _ _
    linarith

/-- The integrand of the model kernel vanishes pointwise once the shift
exceeds both thresholds. -/
lemma J_integrand_eq_zero {f g : ℝ → ℝ} {k : ℝ}
    (hf : Function.support f ⊆ Set.Icc a_f b_f)
    (hg : Function.support g ⊆ Set.Icc a_g b_g)
    (hk1 : b_g - a_f < k) (hk2 : b_f + b_g < k) (u : ℝ) :
    f u * (g (u + k) - g (k - u)) = 0 := by
  by_cases hfu : f u = 0
  · simp [hfu]
  · have hu : u ∈ Set.Icc a_f b_f := hf (Function.mem_support.mpr hfu)
    obtain ⟨hu1, hu2⟩ := hu
    have h1 : g (u + k) = 0 := by
      by_contra hne
      have := hg (Function.mem_support.mpr hne)
      obtain ⟨h1a, h1b⟩ := this
      linarith
    have h2 : g (k - u) = 0 := by
      by_contra hne
      have := hg (Function.mem_support.mpr hne)
      obtain ⟨h2a, h2b⟩ := this
      linarith
    simp [h1, h2]

/-- Finiteness of the k-range (Remark 6.2): the model kernel
J(k) = int f(u)(g(u+k) - g(k-u)) du vanishes identically for
k > max (b_g - a_f) (b_f + b_g), uniformly in N. -/
lemma J_eq_zero {f g : ℝ → ℝ} {k : ℝ}
    (hf : Function.support f ⊆ Set.Icc a_f b_f)
    (hg : Function.support g ⊆ Set.Icc a_g b_g)
    (hk1 : b_g - a_f < k) (hk2 : b_f + b_g < k) :
    ∫ u : ℝ, f u * (g (u + k) - g (k - u)) = 0 := by
  have hpt : (fun u : ℝ => f u * (g (u + k) - g (k - u))) = fun _ => (0 : ℝ) :=
    funext (J_integrand_eq_zero hf hg hk1 hk2)
  rw [hpt]
  simp

/-! ## The threshold Theta and its minimum (paper section 9.7)

The hypothesis (S)(h) is equivalent to `cbar <= Theta (eta_N)`, where

    Theta eta = 1 / (2 * sqrt (eta * (1 - eta))).

Theta has minimum 1, attained at eta = 1/2.  This is what makes (S) a
statement about a *constant* rather than an asymptotic, and it is the
reason the admissible window for h is bounded. -/

/-- Elementary bound: `eta * (1 - eta) <= 1/4` for every real `eta`. -/
lemma eta_mul_one_sub_le (eta : ℝ) : eta * (1 - eta) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (eta - 1 / 2)]

/-- The threshold appearing in (S): `Theta eta = 1 / (2 sqrt (eta (1 - eta)))`. -/
noncomputable def Theta (eta : ℝ) : ℝ := 1 / (2 * Real.sqrt (eta * (1 - eta)))

/-- **Theta is at least 1 on (0, 1).**  This is the paper's statement that
the tightest admissible form of (S) is `cbar <= 1`. -/
lemma Theta_ge_one {eta : ℝ} (h0 : 0 < eta) (h1 : eta < 1) : 1 ≤ Theta eta := by
  unfold Theta
  have hpos : 0 < eta * (1 - eta) := mul_pos h0 (by linarith)
  have hle : eta * (1 - eta) ≤ 1 / 4 := eta_mul_one_sub_le eta
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : Real.sqrt (eta * (1 - eta)) ≤ 1 / 2 :=
    calc Real.sqrt (eta * (1 - eta)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hle
      _ = 1 / 2 := hsqrt4
  have hspos : 0 < Real.sqrt (eta * (1 - eta)) := Real.sqrt_pos.mpr hpos
  have hden : 0 < 2 * Real.sqrt (eta * (1 - eta)) := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- The minimum is attained: `Theta (1/2) = 1`. -/
lemma Theta_half : Theta (1 / 2) = 1 := by
  unfold Theta
  have h : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [h]
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num

/-! ## The variational step (paper section 5)

The operator norm dominates every normalised matrix element, which is what
turns an evaluation of the bilinear form into a lower bound for `||T_N||`. -/

/-- **Variational lower bound.**  `|<T v, v>| <= ||T|| * ||v||^2`. -/
lemma norm_ge_bilinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (v : H) :
    ‖(inner (𝕜 := ℝ) (T v) v : ℝ)‖ ≤ ‖T‖ * ‖v‖ ^ 2 := by
  calc ‖(inner (𝕜 := ℝ) (T v) v : ℝ)‖
      ≤ ‖T v‖ * ‖v‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
    _ = ‖T‖ * ‖v‖ ^ 2 := by ring

/-! ## The counting in the linear regime (paper section 3.1, Proposition 3.5)

Proposition 3.5 counts the pairs

    P = { (m,n) : 1 <= m,n <= X, n = +- m (mod N), m != n, gcd(mn,N) = 1 },

where X = exp(Xi).  Two elementary facts organise the count: when X < N the
plus-class is empty, and the minus-class forces n = N - m.  In particular no
admissible pair exists at the critical value 2X = N, which is the paper's
remark that the count is 0 at s = 0. -/

/-- **Plus-class is empty in the linear regime.**  If `X < N`, two distinct
integers `m, n <= X` cannot be congruent modulo `N`. -/
lemma plus_class_empty_of_lt {N X m n : ℕ} (hX : X < N)
    (hmX : m ≤ X) (hnX : n ≤ X) (hmn : m ≠ n) : ¬ n ≡ m [MOD N] := by
  intro h
  have hm : m < N := lt_of_le_of_lt hmX hX
  have hn : n < N := lt_of_le_of_lt hnX hX
  exact hmn (Nat.ModEq.eq_of_lt_of_lt h hn hm).symm

/-- **Minus-class in the linear regime.**  If `X < N` and `m + n` is a
multiple of `N`, then `m + n = N`. -/
lemma minus_class_eq {N X m n : ℕ} (_hN : 0 < N) (hX : X < N)
    (hm : 1 ≤ m) (hmX : m ≤ X) (hn : 1 ≤ n) (hnX : n ≤ X)
    (h : (m + n) % N = 0) : m + n = N := by
  have hpos : 0 < m + n := by omega
  have hlt : m + n < 2 * N := by omega
  have hdvd : N ∣ m + n := Nat.dvd_of_mod_eq_zero h
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  have hklt : k < 2 := by
    have h2 : N * k < N * 2 := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hk1 : k = 1 := by omega
  subst hk1
  simpa using hk

/-- **The count vanishes at the critical value `2X = N`.**  This is the
paper's statement that the number of admissible pairs is `0` at `s = 0`. -/
theorem no_admissible_pair_of_two_mul_le {N X m n : ℕ} (hN : 0 < N)
    (h2X : 2 * X ≤ N) (hm : 1 ≤ m) (hmX : m ≤ X) (hn : 1 ≤ n) (hnX : n ≤ X)
    (hmn : m ≠ n) : ¬ (n ≡ m [MOD N] ∨ (m + n) % N = 0) := by
  rintro (hmod | hsum)
  · have hX : X < N := by omega
    exact plus_class_empty_of_lt hX hmX hnX hmn hmod
  · have hX : X < N := by omega
    have hmnN : m + n = N := minus_class_eq hN hX hm hmX hn hnX hsum
    omega
/-! ## Exact count in the linear regime (Proposition 3.5)

In the linear regime `X < N` the admissible set has a completely explicit
description: it is the graph of `m |-> N - m` over the window
`N - X <= m <= X`.  This turns the count into a one-dimensional count over
the window, which is what the paper's `C = phi(N)(e^s - 1) + O(1)`
measures. -/

/-- **Classification of admissible pairs in the linear regime.**  For
`1 <= m, n <= X < N` and `m != n`, the pair is admissible (`n = +- m`
modulo `N`) exactly when `m + n = N`. -/
theorem admissible_pair_iff {N X m n : ℕ} (hN : 0 < N) (hX : X < N)
    (hm : 1 ≤ m) (hmX : m ≤ X) (hn : 1 ≤ n) (hnX : n ≤ X) (hmn : m ≠ n) :
    (n ≡ m [MOD N] ∨ (m + n) % N = 0) ↔ m + n = N := by
  constructor
  · rintro (h | h)
    · exact absurd h (plus_class_empty_of_lt hX hmX hnX hmn)
    · exact minus_class_eq hN hX hm hmX hn hnX h
  · intro h
    exact Or.inr (by rw [h]; exact Nat.mod_self N)

/-- **The admissible pairs are the graph of `m |-> N - m`.** -/
theorem admissible_pairs_eq_graph {N X : ℕ} (hN : 0 < N) (hX : X < N) :
    (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2)
      = (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N ∧ p.1 ≠ p.2) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, (h | h), hne⟩
    · exact absurd h (plus_class_empty_of_lt hX hm2 hn2 hne)
    · exact ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩,
        (minus_class_eq hN hX hm1 hm2 hn1 hn2 h), hne⟩
  · rintro ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum, hne⟩
    exact ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩,
      Or.inr (by rw [hsum]; exact Nat.mod_self N), hne⟩

/-- **Exact count in the linear regime.**  The number of admissible pairs
equals the number of `m` in the window `[N - X, X]` with `m != N - m`. -/
theorem card_linear_regime {N X : ℕ} (hN : 0 < N) (hX : X < N) :
    ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : ℕ × ℕ => (p.2 ≡ p.1 [MOD N] ∨ (p.1 + p.2) % N = 0) ∧ p.1 ≠ p.2)).card
      = ((Finset.Icc (N - X) X).filter (fun m => m ≠ N - m)).card := by
  rw [admissible_pairs_eq_graph hN hX]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨m, n⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hsum, hne⟩ := hp
    refine ⟨⟨by omega, hm2⟩, ?_⟩
    intro hcon
    exact hne (by omega)
  · rintro ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have h1 : m₁ = m₂ := heq
    have hn1 : n₁ = N - m₁ := by omega
    have hn2 : n₂ = N - m₂ := by omega
    simp [h1, hn1, hn2]
  · rintro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hlo, hhi⟩, hne⟩ := hm
    have hmN : m ≤ N := by omega
    refine ⟨(m, N - m), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨?_, hhi⟩, ⟨?_, ?_⟩⟩, ⟨?_, hne⟩⟩
    · omega
    · omega
    · omega
    · rw [Nat.add_sub_of_le hmN]
/-! ## The two spectral hypotheses and their relation (paper sections 1 and 9.7)

Writing `c = ||T_N|| / delta_N` and `eta = eta_N`, the hypotheses of Li--Liu
become statements about the single number `c`:

    (R):  c <= 1                       (i.e. ||T_N|| <= delta_N)
    (S):  c <= Theta eta               (Theta as in section 9.7)

The paper notes that `(R) => (S)`.  That implication is exactly the
elementary fact that `Theta` is at least 1, proved below.  The paper also
uses that on the admissible range `eta <= 1/4` the bound is at least
`2 / sqrt 3`; that is the second theorem here. -/

/-- The hypothesis (R): `||T_N|| <= delta_N`, i.e. `c <= 1`. -/
def IsR (c : ℝ) : Prop := c ≤ 1

/-- The hypothesis (S): `||T_N|| <= Sfrak / (2 h sqrt(1 - eta))`, which is
equivalent to `c <= Theta eta`. -/
def IsS (c eta : ℝ) : Prop := c ≤ Theta eta

/-- **(R) implies (S).**  Since `Theta >= 1`, the stronger hypothesis
implies the weaker one. -/
theorem IsR.toIsS {c eta : ℝ} (h0 : 0 < eta) (h1 : eta < 1) (hR : IsR c) :
    IsS c eta := by
  unfold IsR IsS at *
  exact le_trans hR (Theta_ge_one h0 h1)

/-- **The bound on the admissible range.**  For `0 < eta <= 1/4` one has
`Theta eta >= 2 / sqrt 3 = 1.1547...`, the paper's universal lower bound
for the threshold. -/
theorem two_div_sqrt_three_le_Theta {eta : ℝ} (h0 : 0 < eta) (h1 : eta ≤ 1 / 4) :
    2 / Real.sqrt 3 ≤ Theta eta := by
  unfold Theta
  have hle : eta * (1 - eta) ≤ 3 / 16 := by nlinarith
  have hpos : 0 < eta * (1 - eta) := by nlinarith
  have h316 : Real.sqrt (3 / 16 : ℝ) = Real.sqrt 3 / 4 := by
    have h1 : (0:ℝ) ≤ Real.sqrt 3 / 4 := by positivity
    have h2 : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    rw [← h2]
    exact Real.sqrt_sq h1
  have hs : Real.sqrt (eta * (1 - eta)) ≤ Real.sqrt 3 / 4 := by
    calc Real.sqrt (eta * (1 - eta)) ≤ Real.sqrt (3 / 16) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 3 / 4 := h316
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < 2 * Real.sqrt (eta * (1 - eta)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)
  rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_one hsqrt3]
  nlinarith [hs]

end BandCollapse
