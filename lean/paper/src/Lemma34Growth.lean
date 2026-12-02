import Lemma34Identity

/-!
# The growth bound (3.9), assembled from explicit residual estimates

The zero-series estimate and the bounds for the Euler corrections and for `(L'/L)(2,χ)`
are the remaining analytic inputs of Lemma 3.4 (see docs/LEMMA34-39-PLAN.md); they are
stated as an explicit `Lemma34Residual` structure, so that the assembly of (3.9) has no
hidden assumptions.  The residuals themselves follow from the cited (3.5) in the paper;
formalising them is Track 2.
-/

namespace BandCollapse

structure Lemma34Residual {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (Z : ZeroEnumeration χ) : Prop where
  zero_sum_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C_I : ℝ, 0 ≤ C_I ∧
    ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) *
        (1 + Real.log (|t| + 2))
  echi_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C_I : ℝ, 0 ≤ C_I ∧
    (∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C_I * Real.log ((N : ℝ) * (|t| + 2))) ∧
    ‖echi χ 2‖ ≤ C_I * Real.log ((N : ℝ) + 2)
  log_deriv_two_growth : ∃ C : ℝ, 0 ≤ C ∧
    ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖ ≤ C * Real.log ((N : ℝ) + 2)

theorem gchi_growth_of_residual {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {Z : ZeroEnumeration χ} (H : Lemma33Data χ Z) (hχodd : χ.Odd)
    (heuler : ∀ u : ℂ, (1 / 2 : ℝ) < u.re →
      logDeriv (fun x => DirichletCharacter.LFunction χ x) u
        = logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u
          + echi χ u)
    (hN : 2 ≤ N) (R : Lemma34Residual χ Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C_I : ℝ, 0 ≤ C_I ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
        ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
  obtain ⟨Cz, hCz0, hZ⟩ := R.zero_sum_growth
  obtain ⟨Ce, hCe0, hE⟩ := R.echi_growth
  obtain ⟨L2, hL20, hL2⟩ := R.log_deriv_two_growth
  refine ⟨Cz + Ce + Ce + L2 + 1, by positivity, ?_⟩
  intro a b ha hab
  obtain ⟨CzI, hCzI0, hZI⟩ := hZ a b ha hab
  obtain ⟨CeI, hCeI0, hEI, hE2⟩ := hE a b ha hab
  obtain ⟨Cg, hCg0, hg⟩ := H.gamma_stirling a b ha hab
  refine ⟨CzI + CeI + CeI + L2 + Cg, by positivity, ?_⟩
  intro σ hσ t
  have hsre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have hs : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    rw [hsre]; exact lt_of_lt_of_le ha hσ.1
  have hu : (1 / 2 : ℝ) < (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre : (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I)).re = 1 / 2 + σ := by simp
    rw [hre]; linarith [hσ.1]
  have hid := gchi_eq_lemma34 H hχodd heuler hs
  have hZb := hZI σ hσ t
  have hEb := hEI σ hσ t
  have hΓb := hg σ hσ t
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hlogNT0 : 0 ≤ Real.log ((N : ℝ) * (|t| + 2)) := by
    refine Real.log_nonneg ?_; nlinarith [abs_nonneg t]
  have hlogT0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hfac : 1 ≤ 1 + Real.log (|t| + 2) := by linarith
  have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNT2 : (4 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by
    have h := mul_le_mul hN1 hT2 (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (N : ℝ))
    nlinarith
  have hN2le : (N : ℝ) + 2 ≤ (N : ℝ) * (|t| + 2) := by
    have hle : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by nlinarith [hN2']
    have hle2 : 2 * (N : ℝ) ≤ (N : ℝ) * (|t| + 2) := by
      have h := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ (N : ℝ))
      nlinarith
    linarith
  have hT2le : |t| + 2 ≤ (N : ℝ) * (|t| + 2) := by
    have h := mul_le_mul_of_nonneg_right hN1 (by positivity : (0 : ℝ) ≤ |t| + 2)
    simpa using h
  have hL2b : ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
      ≤ L2 * Real.log ((N : ℝ) * (|t| + 2)) := by
    refine le_trans hL2 ?_
    refine mul_le_mul_of_nonneg_left ?_ hL20
    exact Real.log_le_log (by positivity) hN2le
  have hΓb' : ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
      - GammaLogDeriv (3 / 2)‖ ≤ Cg * Real.log ((N : ℝ) * (|t| + 2)) := by
    refine le_trans hΓb ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg0
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
  have htri : ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ‖Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
        + (1 / 2) * ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
            - GammaLogDeriv (3 / 2)‖
        + ‖echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ + ‖echi χ 2‖ := by
    rw [hid]
    rw [show Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)
        + logDeriv (fun x => DirichletCharacter.LFunction χ x) 2
        - (1 / 2) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
            - GammaLogDeriv (3 / 2))
        + echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I)) - echi χ 2
      = (Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)
          + logDeriv (fun x => DirichletCharacter.LFunction χ x) 2)
        + (-(1 / 2) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
            - GammaLogDeriv (3 / 2))
          + (echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I)) - echi χ 2)) by ring]
    have h1 := norm_add_le
      (Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)
        + logDeriv (fun x => DirichletCharacter.LFunction χ x) 2)
      (-(1 / 2) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
        - GammaLogDeriv (3 / 2))
        + (echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I)) - echi χ 2))
    have h2 := norm_add_le
      (Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I))
      (logDeriv (fun x => DirichletCharacter.LFunction χ x) 2)
    have h3 := norm_add_le
      (-(1 / 2) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
        - GammaLogDeriv (3 / 2)))
      (echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I)) - echi χ 2)
    have h4 := norm_sub_le (echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I))) (echi χ 2)
    have h5 : ‖-(1 / 2) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
        - GammaLogDeriv (3 / 2))‖
        = (1 / 2) * ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
            - GammaLogDeriv (3 / 2)‖ := by
      rw [show -(1 / 2) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
          - GammaLogDeriv (3 / 2))
          = (-(1 / 2) : ℂ) * (GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
              - GammaLogDeriv (3 / 2)) by ring]
      rw [norm_mul]
      norm_num
    have h3' := le_trans h3 (add_le_add le_rfl h4)
    have hsum := le_trans h1 (add_le_add h2 h3')
    rw [h5] at hsum
    linarith [hsum]
  have hb1 : ‖Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ CzI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := hZb
  have hb2 : ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
      ≤ L2 * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
    refine le_trans hL2b ?_
    have hprod : 0 ≤ L2 * Real.log ((N : ℝ) * (|t| + 2)) := by positivity
    calc L2 * Real.log ((N : ℝ) * (|t| + 2))
        = L2 * Real.log ((N : ℝ) * (|t| + 2)) * 1 := by ring
      _ ≤ L2 * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hfac hprod
  have hb3 : (1 / 2) * ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
      - GammaLogDeriv (3 / 2)‖
      ≤ Cg * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
    have hstep : (1 / 2) * ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
        - GammaLogDeriv (3 / 2)‖ ≤ (1 / 2) * (Cg * Real.log ((N : ℝ) * (|t| + 2))) :=
      mul_le_mul_of_nonneg_left hΓb' (by norm_num)
    have hprod : 0 ≤ Cg * Real.log ((N : ℝ) * (|t| + 2)) := by positivity
    refine le_trans hstep ?_
    calc (1 / 2) * (Cg * Real.log ((N : ℝ) * (|t| + 2)))
        ≤ Cg * Real.log ((N : ℝ) * (|t| + 2)) := by nlinarith
      _ = Cg * Real.log ((N : ℝ) * (|t| + 2)) * 1 := by ring
      _ ≤ Cg * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hfac hprod
  have hb4 : ‖echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
    refine le_trans hEb ?_
    have hprod : 0 ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) := by positivity
    calc CeI * Real.log ((N : ℝ) * (|t| + 2))
        = CeI * Real.log ((N : ℝ) * (|t| + 2)) * 1 := by ring
      _ ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hfac hprod
  have hb5 : ‖echi χ 2‖ ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
    refine le_trans hE2 ?_
    have hlogN : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) * (|t| + 2)) := by
      refine Real.log_le_log (by positivity) hN2le
    have h1 : CeI * Real.log ((N : ℝ) + 2) ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) :=
      mul_le_mul_of_nonneg_left hlogN hCeI0
    have hprod : 0 ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) := by positivity
    refine le_trans h1 ?_
    calc CeI * Real.log ((N : ℝ) * (|t| + 2))
        = CeI * Real.log ((N : ℝ) * (|t| + 2)) * 1 := by ring
      _ ≤ CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hfac hprod
  calc ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ‖Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
        + (1 / 2) * ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
            - GammaLogDeriv (3 / 2)‖
        + ‖echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ + ‖echi χ 2‖ := htri
    _ ≤ (CzI + CeI + CeI + L2 + Cg) * Real.log ((N : ℝ) * (|t| + 2))
          * (1 + Real.log (|t| + 2)) := by
        have hs5 : ‖Zchi Z.γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
              + ‖logDeriv (fun x => DirichletCharacter.LFunction χ x) 2‖
              + (1 / 2) * ‖GammaLogDeriv (3 / 4 + ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)
                  - GammaLogDeriv (3 / 2)‖
              + ‖echi χ (1 / 2 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ + ‖echi χ 2‖
            ≤ CzI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + L2 * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + Cg * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)) := by
          linarith [hb1, hb2, hb3, hb4, hb5]
        have hEq : CzI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + L2 * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + Cg * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
              + CeI * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2))
            = (CzI + CeI + CeI + L2 + Cg) * Real.log ((N : ℝ) * (|t| + 2))
                * (1 + Real.log (|t| + 2)) := by ring
        refine le_trans hs5 ?_
        rw [hEq]

end BandCollapse