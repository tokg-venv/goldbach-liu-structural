import ContourShiftGchi
import LogDerivEuler
import Mathlib

/-!
# The Euler expansion of the contour functional

Third piece of the contour-shift layer of Theorem 3.1.  On the line `Re s = c > 1/2`
the logarithmic derivative is given by its Dirichlet series,

  `g_χ(s) = -∑_n Λ(n) χ(n) n^{-(1/2+s)}`   (`gchi_eq_neg_tsum`),

and the contour functional is the corresponding sum of Mellin transforms:

  `∫_t g_χ(c+it) h(c+it)/(1+c+it) dt
     = -∑_n Λ(n) χ(n) ∫_t n^{-(1/2+c+it)} h(c+it)/(1+c+it) dt`.

The interchange is `MeasureTheory.integral_tsum_of_summable_integral_norm`.  Its
two inputs are: integrability of each term (from the quadratic decay of `h`), and
summability of `∑_n ∫_t ‖term n t‖`, which reduces to the convergence of
`∑_n Λ(n) n^{-(1/2+c)}` — proved here from `Λ(n) ≤ log n ≤ n^ε/ε`.
-/

open MeasureTheory
open ArithmeticFunction
open scoped Topology

namespace BandCollapse

/-! ## Norms of the `n`-th Dirichlet term -/

/-- `‖n^{1/2+s}‖ = n^{1/2+c}` on the line `Re s = c`. -/
lemma norm_cpow_half_add_pos {n : ℕ} (hn : 1 ≤ n) (c t : ℝ) :
    ‖(n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I))‖ = (n : ℝ) ^ (1 / 2 + c) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this
  have hbase : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
  congr 1
  simp [Complex.add_re, Complex.mul_re]

/-- `‖(n^{1/2+s})⁻¹‖ = n^{-(1/2+c)}`. -/
lemma norm_inv_cpow_half_add {n : ℕ} (hn : 1 ≤ n) (c t : ℝ) :
    ‖((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖
      = (n : ℝ) ^ (-(1 / 2 + c)) := by
  rw [norm_inv, norm_cpow_half_add_pos hn c t, ← Real.rpow_neg (by positivity)]

/-- **Convergence of `∑ Λ(n) n^{-σ}` for `σ > 1`**, from `Λ ≤ log` and
`log x ≤ x^ε/ε`. -/
lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)) := by
  obtain ⟨ε, hε, hσε⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 < σ - ε :=
    ⟨(σ - 1) / 2, by linarith, by linarith⟩
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(σ - ε))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hbase.mul_left (1 / ε))
  · have h1 : (0:ℝ) ≤ (vonMangoldt n : ℝ) := vonMangoldt_nonneg
    have h2 : (0:ℝ) ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg h1 h2
  · rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have h0 : (vonMangoldt 0 : ℝ) = 0 := by simp
      rw [Nat.cast_zero, h0, zero_mul]
      positivity
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog : (vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) := vonMangoldt_le_log
      have hlog2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hnpos.le hε
      have hstep : (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)
          ≤ ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (le_trans hlog hlog2)
          (Real.rpow_nonneg (by positivity) _)
      have hpow : (n : ℝ) ^ ε * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-(σ - ε)) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
      have hval : ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ)
          = (1 / ε) * (n : ℝ) ^ (-(σ - ε)) := by
        calc ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ)
            = (1 / ε) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-σ)) := by ring
          _ = (1 / ε) * (n : ℝ) ^ (-(σ - ε)) := by rw [hpow]
      linarith [hstep, hval]

/-! ## The `n`-th term -/

/-- The `n`-th term of the Dirichlet series, multiplied by the test kernel. -/
noncomputable def eulerTerm (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (c : ℝ)
    (h : ℂ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (vonMangoldt n : ℂ) * (χ (n : ZMod N))
    * ((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
    * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I)))

/-- The pointwise bound of one term. -/
lemma norm_eulerTerm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {c C : ℝ}
    (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hdecay : ∀ t : ℝ, ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖eulerTerm N χ c h n t‖
      ≤ ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) * C) * ((1 + |t|) ^ 2)⁻¹ := by
  have hΛ : ‖(vonMangoldt n : ℂ)‖ = (vonMangoldt n : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  have hχ1 : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one (χ := χ) _
  have hden : (1 : ℝ) ≤ ‖1 + ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have hre : (1 + ((c : ℂ) + (t : ℂ) * Complex.I)).re = 1 + c := by simp
    have h1 : |1 + c| ≤ ‖1 + ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have := Complex.abs_re_le_norm (1 + ((c : ℂ) + (t : ℂ) * Complex.I))
      rwa [hre] at this
    have h2 : (1 : ℝ) ≤ |1 + c| := by rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  have hΛnn : (0 : ℝ) ≤ vonMangoldt n := vonMangoldt_nonneg
  -- first factor: `Λ χ / n^{1/2+s}`
  have h1 : ‖(vonMangoldt n : ℂ) * (χ (n : ZMod N))
      * ((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖
      ≤ (vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) := by
    rw [norm_mul, norm_mul, hΛ, norm_inv_cpow_half_add hn c t]
    have hp : (0 : ℝ) < (n : ℝ) ^ (-(1 / 2 + c)) := Real.rpow_pos_of_pos (by positivity) _
    calc (vonMangoldt n : ℝ) * ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-(1 / 2 + c))
        ≤ (vonMangoldt n : ℝ) * 1 * (n : ℝ) ^ (-(1 / 2 + c)) := by
          gcongr
      _ = (vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) := by ring
  -- second factor: the test kernel
  have h2 : ‖h ((c : ℂ) + (t : ℂ) * Complex.I)
      / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C / (1 + |t|) ^ 2 := by
    rw [norm_div]
    have hle : ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖
        / ‖1 + ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖1 + ((c : ℂ) + (t : ℂ) * Complex.I)‖)]
      nlinarith [norm_nonneg (h ((c : ℂ) + (t : ℂ) * Complex.I))]
    calc ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ / ‖1 + ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ := hle
      _ ≤ C / (1 + |t|) ^ 2 := hdecay t
  calc ‖eulerTerm N χ c h n t‖
      = ‖(vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖
        * ‖h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))‖ := by
        unfold eulerTerm
        rw [norm_mul]
    _ ≤ ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c))) * (C / (1 + |t|) ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) * C) * ((1 + |t|) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        ring

/-! ## Integrability and summability -/

lemma continuous_eulerTerm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (c : ℝ)
    (hc : -1 < c) {h : ℂ → ℂ} (hcont : Continuous h) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (eulerTerm N χ c h n) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this.ne'
  have hcp : Continuous
      (fun t : ℝ => (n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I))) := by
    have hinner : Continuous
        (fun t : ℝ => 1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    exact hinner.const_cpow (Or.inl hn0)
  have hzero : ∀ t : ℝ, (n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 := by
    intro t
    rw [Complex.cpow_def_of_ne_zero hn0]
    exact Complex.exp_ne_zero _
  have hinv : Continuous
      (fun t : ℝ => ((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹) :=
    hcp.inv₀ hzero
  have hh : Continuous (fun t : ℝ => h ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    hcont.comp (by fun_prop)
  have hden : Continuous (fun t : ℝ => 1 + ((c : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
  have hne : ∀ t : ℝ, 1 + ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  unfold eulerTerm
  exact (continuous_const.mul hinv).mul (hh.div hden hne)

lemma integrable_majorant (c C : ℝ) (m : ℕ) :
    Integrable (fun t : ℝ =>
      ((vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 + c)) * C) * ((1 + |t|) ^ 2)⁻¹) :=
  integrable_inv_one_add_abs_sq.const_mul _

lemma integrable_eulerTerm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {c C : ℝ}
    (hc : 0 ≤ c) {h : ℂ → ℂ} (hcont : Continuous h)
    (hdecay : ∀ t : ℝ, ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2)
    (n : ℕ) : Integrable (eulerTerm N χ c h n) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have hzero : eulerTerm N χ c h 0 = fun _ => 0 := by
      funext t
      unfold eulerTerm
      have h0 : (vonMangoldt 0 : ℂ) = 0 := by simp
      rw [h0]
      simp
    rw [hzero]
    exact integrable_zero _ _ _
  · refine Integrable.mono' (integrable_majorant c C n) ?_ ?_
    · exact (continuous_eulerTerm χ c (by linarith) hcont hn).aestronglyMeasurable
    · filter_upwards with t
      exact norm_eulerTerm_le χ hc hdecay hn t

set_option maxHeartbeats 800000 in
lemma summable_integral_norm_eulerTerm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {c C : ℝ} (hc : 1 / 2 < c) {h : ℂ → ℂ}
    (hdecay : ∀ t : ℝ, ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖eulerTerm N χ c h n t‖) := by
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hK : Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) := integrable_inv_one_add_abs_sq
  have hKnn : (0 : ℝ) ≤ ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹ :=
    integral_nonneg (fun t => by positivity)
  have hbase : Summable (fun n : ℕ => (vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c))) :=
    summable_vonMangoldt_rpow (by linarith)
  have hmaj : Summable (fun n : ℕ =>
      ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) * C) * (∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹)) := by
    have := hbase.mul_left (C * ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _)) (fun n => ?_) hmaj
  calc ∫ t : ℝ, ‖eulerTerm N χ c h n t‖
      ≤ ∫ t : ℝ, ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) * C) * ((1 + |t|) ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg _))
          (integrable_majorant c C n) (Filter.Eventually.of_forall (fun t => ?_))
        rcases Nat.eq_zero_or_pos n with hn0 | hn
        · subst hn0
          unfold eulerTerm
          have h0 : (vonMangoldt 0 : ℂ) = 0 := by simp
          rw [h0]
          simp
        · exact norm_eulerTerm_le χ hc0 hdecay hn t
    _ = ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 + c)) * C)
          * (∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹) := by
        rw [integral_const_mul]

set_option maxHeartbeats 1000000 in
/-- **The Euler expansion of the contour functional.**  For `c > 1/2`,

  `∫_t g_χ(c+it) h(c+it)/(1+c+it) dt
     = -∑_n Λ(n) χ(n) ∫_t n^{-(1/2+c+it)} h(c+it)/(1+c+it) dt`.

The three ingredients are the pointwise Dirichlet series (`gchi_eq_neg_tsum`),
the interchange `∫ ∑ = ∑ ∫` (`integral_tsum_of_summable_integral_norm`), and
pulling out the constant `Λ(n)χ(n)`. -/
theorem gchi_line_expansion {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {c C : ℝ} (hc : 1 / 2 < c) {h : ℂ → ℂ} (hcont : Continuous h)
    (hdecay : ∀ t : ℝ, ‖h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2) :
    (∫ t : ℝ, gchi N χ ((c : ℂ) + (t : ℂ) * Complex.I)
        * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))))
      = -∑' n : ℕ, (vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ∫ t : ℝ, ((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
              * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))) := by
  have hc0 : (0 : ℝ) ≤ c := by linarith
  -- (1) the pointwise Dirichlet series
  have hpt : ∀ t : ℝ, gchi N χ ((c : ℂ) + (t : ℂ) * Complex.I)
        * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I)))
      = -∑' n : ℕ, eulerTerm N χ c h n t := by
    intro t
    have hw : (1 / 2 : ℝ) < ((c : ℂ) + (t : ℂ) * Complex.I).re := by
      simpa using hc
    rw [gchi_eq_neg_tsum χ (w := (c : ℂ) + (t : ℂ) * Complex.I) hw]
    rw [neg_mul, ← tsum_mul_right]
    congr 1
  -- (2) integrate
  have hfun : (fun t : ℝ => gchi N χ ((c : ℂ) + (t : ℂ) * Complex.I)
        * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))))
      = fun t : ℝ => -∑' n : ℕ, eulerTerm N χ c h n t := funext hpt
  rw [hfun, integral_neg]
  congr 1
  -- (3) interchange and pull out constants
  rw [← integral_tsum_of_summable_integral_norm
    (F := fun n : ℕ => eulerTerm N χ c h n)
    (fun n => integrable_eulerTerm χ hc0 hcont hdecay n)
    (summable_integral_norm_eulerTerm χ hc hdecay)]
  refine tsum_congr (fun n => ?_)
  rw [show (fun t : ℝ => eulerTerm N χ c h n t)
      = fun t : ℝ => ((vonMangoldt n : ℂ) * (χ (n : ZMod N)))
          * (((n : ℂ) ^ (1 / 2 + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
            * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I)))) from by
    funext t
    unfold eulerTerm
    ring]
  rw [integral_const_mul]

end BandCollapse
