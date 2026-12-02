import Lemma34Hyp

/-!
# (3.6) as a logarithmic-derivative identity

From the cited Mittag-Leffler expansion (3.4) of Lemma 3.3 we deduce that the zero
series of the paper is the difference of the logarithmic derivative of the completed
primitive L-function at `1/2+s` and at `2`,

  Z_χ(s) = (Λ'/Λ)(1/2+s) - (Λ'/Λ)(2).

This is the first half of the proof of (3.8): the remaining work is to expand
`Λ'/Λ` using `Λ(u) = (d/π)^((u+1)/2) Γ((u+1)/2) L(u,χ*)` and the Euler-factor
relation between `L(·,χ)` and `L(·,χ*)`.
-/

namespace BandCollapse

/-- `(3.6)` via the cited zero expansion `(3.4)`: `Z_χ(s)` is the difference of
`Λ'/Λ` at `1/2+s` and at `2` (with `Λ` the completed primitive L-function). -/
theorem Zchi_eq_logDeriv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {Z : ZeroEnumeration χ} (H : Lemma33Data χ Z) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun x => completedPrimitiveL χ x) (1 / 2 + s) -
      logDeriv (fun x => completedPrimitiveL χ x) 2 = Zchi Z.γ s := by
  have h1 : (1 / 2 : ℝ) < (1 / 2 + s).re := by
    have hre : (1 / 2 + s).re = 1 / 2 + s.re := by simp
    linarith
  have h2 : (1 / 2 : ℝ) < (2 : ℂ).re := by norm_num
  -- `1/2+s` and `2` are not zeros `1/2 + iγ`, by their real parts
  have hz1 : ∀ n : ℤ, (1 / 2 + s) ≠ 1 / 2 + (Z.γ n : ℂ) * Complex.I := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hre
    linarith
  have hz2 : ∀ n : ℤ, (2 : ℂ) ≠ 1 / 2 + (Z.γ n : ℂ) * Complex.I := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hre
    norm_num at hre
  have hH := H.mittag_leffler (1 / 2 + s) 2 h1 h2 hz1 hz2
  have htsum : (∑' n : ℤ,
      (((1 / 2 + s) - (1 / 2 + (Z.γ n : ℂ) * Complex.I))⁻¹ -
        ((2 : ℂ) - (1 / 2 + (Z.γ n : ℂ) * Complex.I))⁻¹)) = Zchi Z.γ s := by
    rw [Zchi]
    refine tsum_congr (fun n => ?_)
    rw [show (1 / 2 + s) - (1 / 2 + (Z.γ n : ℂ) * Complex.I)
          = s - (Z.γ n : ℂ) * Complex.I by ring,
        show (2 : ℂ) - (1 / 2 + (Z.γ n : ℂ) * Complex.I)
          = (3 / 2 : ℂ) - (Z.γ n : ℂ) * Complex.I by ring]
  rw [htsum] at hH
  exact hH

end BandCollapse