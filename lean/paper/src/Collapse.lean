import Mathlib

/-!
# The combinatorial core of the band-limited collapse

Theorem 3.1 of the note computes the quadratic form of `P_N` and finds that,
below the threshold `e^Xi < N/2`, only the diagonal `m = n` survives: the
two congruence classes `n = m` and `n = -m (mod N)` cannot contribute
off-diagonally because both indices are smaller than `N/2`.

That is a purely arithmetic statement, and it is the step that reduces the
double sum of `P_N` to the single sum `sum Lambda(n)^2 / n |H(n)|^2`.  It is
formalized here; the analytic parts of Theorem 3.1 (the realisation of `P_N`
as a quadratic form and the evaluation of `H(n)`) are not, see `README.md`.
-/

namespace BandCollapse

/-- **The collapse of the congruence classes.**  If `2m < N` and `2n < N`,
then `n = +- m (mod N)` forces `m = n`.  In the paper the hypothesis
`2m, 2n < N` is exactly the band-limit condition `e^Xi < N/2` together with
`m, n <= e^Xi`. -/
theorem collapse_of_band_limit {N m n : ℕ} (_hN : 0 < N)
    (hm : 2 * m < N) (hn : 2 * n < N)
    (h : n ≡ m [MOD N] ∨ (m + n) % N = 0) : m = n := by
  have hmN : m < N := by omega
  have hnN : n < N := by omega
  rcases h with hmod | hsum
  · exact (Nat.ModEq.eq_of_lt_of_lt hmod hnN hmN).symm
  · have hlt : m + n < N := by omega
    have hdvd : N ∣ m + n := Nat.dvd_of_mod_eq_zero hsum
    have hzero : m + n = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- Contrapositive form, which is how the paper uses it: two *distinct*
indices below `N/2` are in neither congruence class. -/
theorem not_admissible_of_ne {N m n : ℕ} (hN : 0 < N)
    (hm : 2 * m < N) (hn : 2 * n < N) (hne : m ≠ n) :
    ¬ (n ≡ m [MOD N] ∨ (m + n) % N = 0) := by
  intro h
  exact hne (collapse_of_band_limit hN hm hn h)

end BandCollapse
