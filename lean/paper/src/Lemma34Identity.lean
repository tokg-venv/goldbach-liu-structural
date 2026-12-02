import Lemma34Zchi
import Operator
import GRHAvailable

/-!
# The (3.8) identity

We expand the logarithmic derivative of the completed primitive L-function

  Λ(u) = (d/π)^((u+1)/2) Γ((u+1)/2) L(u,χ*)

as `½ log(d/π) + ½ Γ'/Γ((u+1)/2) + L*'/L*(u)`, and combine it with the zero-series
identity `Z_χ = Λ'/Λ(1/2+s) - Λ'/Λ(2)` and the Euler-factor relation
`L'/L(·,χ) = L*'/L*(·) + e_χ` to obtain (3.8).

The Euler-factor relation is taken as an explicit hypothesis here (it is the paper's
elementary Euler-product identity); the rest is proved.
-/

namespace BandCollapse

open Filter

/-- The logarithmic derivative of `u ↦ c^((u+1)/2)` for `c ≠ 0`. -/
lemma logDeriv_const_cpow_affine (c : ℂ) (hc : c ≠ 0) (u : ℂ) :
    logDeriv (fun x : ℂ => c ^ ((x + 1) / 2)) u = (1 / 2) * Complex.log c := by
  have hfun : (fun x : ℂ => c ^ ((x + 1) / 2))
      = fun x => Complex.exp (Complex.log c * ((x + 1) / 2)) := by
    funext x
    rw [Complex.cpow_def]
    simp [hc]
  rw [hfun]
  have hg : HasDerivAt (fun x : ℂ => Complex.log c * ((x + 1) / 2))
      (Complex.log c / 2) u := by
    have h1 : HasDerivAt (fun x : ℂ => (x + 1) / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).add_const (1 : ℂ)).div_const 2
    simpa [mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h1.const_mul (Complex.log c)
  have hexp : HasDerivAt (fun x : ℂ => Complex.exp (Complex.log c * ((x + 1) / 2)))
      (Complex.exp (Complex.log c * ((u + 1) / 2)) * (Complex.log c / 2)) u :=
    (Complex.hasDerivAt_exp (Complex.log c * ((u + 1) / 2))).comp u hg
  have hderiv : deriv (fun x : ℂ => Complex.exp (Complex.log c * ((x + 1) / 2))) u
      = Complex.exp (Complex.log c * ((u + 1) / 2)) * (Complex.log c / 2) := hexp.deriv
  have hne : Complex.exp (Complex.log c * ((u + 1) / 2)) ≠ 0 := Complex.exp_ne_zero _
  change deriv (fun x : ℂ => Complex.exp (Complex.log c * ((x + 1) / 2))) u /
      Complex.exp (Complex.log c * ((u + 1) / 2)) = (1 / 2) * Complex.log c
  rw [hderiv, div_eq_iff hne]
  ring

/-- The logarithmic derivative of `u ↦ Γ((u+1)/2)`, for `Re u > 1/2`. -/
lemma logDeriv_gamma_affine (u : ℂ) (hu : (1 / 2 : ℝ) < u.re) :
    logDeriv (fun x : ℂ => Complex.Gamma ((x + 1) / 2)) u
      = (1 / 2) * GammaLogDeriv ((u + 1) / 2) := by
  have hre : ((u + 1) / 2).re = (u.re + 1) / 2 := by
    simp [Complex.add_re]
  have hpos : (0 : ℝ) < ((u + 1) / 2).re := by rw [hre]; linarith
  have hnotint : ∀ m : ℕ, ((u + 1) / 2) ≠ -(m : ℂ) := by
    intro m h
    have hre' := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at hre'
    rw [hre] at hre'
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hdiff : DifferentiableAt ℂ Complex.Gamma ((u + 1) / 2) :=
    Complex.differentiableAt_Gamma _ hnotint
  have hg : DifferentiableAt ℂ (fun x : ℂ => (x + 1) / 2) u := by fun_prop
  have hcomp := logDeriv_comp (f := Complex.Gamma)
    (g := fun x : ℂ => (x + 1) / 2) hdiff hg
  have hderivg : deriv (fun x : ℂ => (x + 1) / 2) u = 1 / 2 := by
    have h := ((hasDerivAt_id u).add_const (1 : ℂ)).div_const 2
    exact h.deriv
  have hcomp' : logDeriv (fun x : ℂ => Complex.Gamma ((x + 1) / 2)) u
      = GammaLogDeriv ((u + 1) / 2) * deriv (fun x : ℂ => (x + 1) / 2) u := by
    simpa [Function.comp_def, GammaLogDeriv] using hcomp
  rw [hcomp', hderivg]
  ring

/-- Decomposition of `Λ'/Λ`: `Λ(u) = (d/π)^((u+1)/2) Γ((u+1)/2) L(u,χ*)`. -/
lemma logDeriv_completedPrimitiveL_apply {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχodd : χ.Odd) {u : ℂ}
    (hu : (1 / 2 : ℝ) < u.re) :
    logDeriv (fun x => completedPrimitiveL χ x) u
      = (1 / 2) * Complex.log ((χ.conductor : ℂ) / (Real.pi : ℂ)) +
        (1 / 2) * GammaLogDeriv ((u + 1) / 2) +
        logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u := by
  set c : ℂ := (χ.conductor : ℂ) / (Real.pi : ℂ) with hcdef
  have hd0 : (χ.conductor : ℂ) ≠ 0 := by
    have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
    exact_mod_cast hpos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : c ≠ 0 := div_ne_zero hd0 hpi
  have hχstar_ne1 : χ.primitiveCharacter ≠ 1 := by
    intro h
    have hcl := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
    rw [h, map_one] at hcl
    have hχ1 : χ = 1 := hcl.symm
    rw [hχ1] at hχodd
    rw [DirichletCharacter.Odd] at hχodd
    have hval : (1 : DirichletCharacter ℂ N) (-1) = 1 := by
      exact MulChar.one_apply isUnit_neg_one
    rw [hval] at hχodd
    norm_num at hχodd
  have hAne : c ^ ((u + 1) / 2) ≠ 0 := by
    rw [Complex.cpow_def]
    simp [hc]
  have hBne : Complex.Gamma ((u + 1) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero (fun m h => ?_)
    have hre : ((u + 1) / 2).re = (u.re + 1) / 2 := by
      simp [Complex.add_re]
    have hre' := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at hre'
    rw [hre] at hre'
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hCne : DirichletCharacter.LFunction χ.primitiveCharacter u ≠ 0 :=
    grh_dirichletL_nonvanishing _ χ.primitiveCharacter u hu (Or.inl hχstar_ne1)
  have hAdiff : DifferentiableAt ℂ (fun x : ℂ => c ^ ((x + 1) / 2)) u := by
    have hfun : (fun x : ℂ => c ^ ((x + 1) / 2))
        = fun x => Complex.exp (Complex.log c * ((x + 1) / 2)) := by
      funext x
      rw [Complex.cpow_def]
      simp [hc]
    rw [hfun]
    fun_prop
  have hBdiff : DifferentiableAt ℂ (fun x : ℂ => Complex.Gamma ((x + 1) / 2)) u := by
    have hnotint : ∀ m : ℕ, ((u + 1) / 2) ≠ -(m : ℂ) := by
      intro m h
      have hre : ((u + 1) / 2).re = (u.re + 1) / 2 := by
        simp [Complex.add_re]
      have hre' := congrArg Complex.re h
      rw [Complex.neg_re, Complex.natCast_re] at hre'
      rw [hre] at hre'
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact (Complex.differentiableAt_Gamma _ hnotint).comp u (by fun_prop)
  have hCdiff : DifferentiableAt ℂ
      (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u :=
    DirichletCharacter.differentiableAt_LFunction _ _ (Or.inr hχstar_ne1)
  have h1 : logDeriv ((fun x : ℂ => c ^ ((x + 1) / 2)) *
      (fun x : ℂ => Complex.Gamma ((x + 1) / 2))) u
      = logDeriv (fun x : ℂ => c ^ ((x + 1) / 2)) u +
        logDeriv (fun x : ℂ => Complex.Gamma ((x + 1) / 2)) u :=
    logDeriv_mul u hAne hBne hAdiff hBdiff
  have h2 : logDeriv (((fun x : ℂ => c ^ ((x + 1) / 2)) *
      (fun x : ℂ => Complex.Gamma ((x + 1) / 2))) *
      (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x)) u
      = logDeriv ((fun x : ℂ => c ^ ((x + 1) / 2)) *
          (fun x : ℂ => Complex.Gamma ((x + 1) / 2))) u +
        logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u :=
    logDeriv_mul u (mul_ne_zero hAne hBne) hCne (hAdiff.mul hBdiff) hCdiff
  have hA := logDeriv_const_cpow_affine c hc u
  have hB := logDeriv_gamma_affine u hu
  have hΛ : (fun x => completedPrimitiveL χ x) =
      ((fun x : ℂ => c ^ ((x + 1) / 2)) *
          (fun x : ℂ => Complex.Gamma ((x + 1) / 2))) *
          (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) := by
    funext x
    rfl
  rw [hΛ, h2, h1, hA, hB]

/-- Difference form of the decomposition: the `log(d/π)` constant cancels. -/
theorem logDeriv_completedPrimitiveL_sub {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχodd : χ.Odd) {u u₀ : ℂ}
    (hu : (1 / 2 : ℝ) < u.re) (hu₀ : (1 / 2 : ℝ) < u₀.re) :
    logDeriv (fun x => completedPrimitiveL χ x) u -
      logDeriv (fun x => completedPrimitiveL χ x) u₀
      = (1 / 2) * (GammaLogDeriv ((u + 1) / 2) - GammaLogDeriv ((u₀ + 1) / 2)) +
        (logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u -
          logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u₀) := by
  rw [logDeriv_completedPrimitiveL_apply hχodd hu,
      logDeriv_completedPrimitiveL_apply hχodd hu₀]
  ring

/-- **(3.8)**: `g_χ(s) = (L'/L)(1/2+s,χ)` expressed through the zero series, the
Euler-factor corrections and the Gamma factor. -/
theorem gchi_eq_lemma34 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {Z : ZeroEnumeration χ} (H : Lemma33Data χ Z) (hχodd : χ.Odd)
    (heuler : ∀ u : ℂ, (1 / 2 : ℝ) < u.re →
      logDeriv (fun x => DirichletCharacter.LFunction χ x) u
        = logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) u
          + echi χ u)
    {s : ℂ} (hs : 0 < s.re) :
    gchi N χ s = Zchi Z.γ s + logDeriv (fun x => DirichletCharacter.LFunction χ x) 2
      - (1 / 2) * (GammaLogDeriv (3 / 4 + s / 2) - GammaLogDeriv (3 / 2))
      + echi χ (1 / 2 + s) - echi χ 2 := by
  have hu : (1 / 2 : ℝ) < (1 / 2 + s).re := by
    have hre : (1 / 2 + s).re = 1 / 2 + s.re := by simp
    linarith
  have hu₀ : (1 / 2 : ℝ) < (2 : ℂ).re := by norm_num
  have hz := Zchi_eq_logDeriv H hs
  have hsub := logDeriv_completedPrimitiveL_sub (χ := χ) hχodd hu hu₀
  have hargu : (((1 / 2 + s) + 1) / 2) = 3 / 4 + s / 2 := by ring
  have harg₀ : (((2 : ℂ) + 1) / 2) = 3 / 2 := by norm_num
  rw [hargu, harg₀] at hsub
  have hZ : Zchi Z.γ s =
      (1 / 2) * (GammaLogDeriv (3 / 4 + s / 2) - GammaLogDeriv (3 / 2)) +
        (logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) (1 / 2 + s) -
          logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) 2) := by
    rw [← hz]
    exact hsub
  have hkey : logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x)
        (1 / 2 + s) = Zchi Z.γ s
      - (1 / 2) * (GammaLogDeriv (3 / 4 + s / 2) - GammaLogDeriv (3 / 2))
      + logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) 2 := by
    rw [hZ]
    ring
  have he1 := heuler (1 / 2 + s) hu
  have he2 := heuler (2 : ℂ) hu₀
  have he2' : logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) 2
      = logDeriv (fun x => DirichletCharacter.LFunction χ x) 2 - echi χ 2 := by
    rw [he2]
    ring
  calc logDeriv (fun u => DirichletCharacter.LFunction χ u) (1 / 2 + s)
      = logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) (1 / 2 + s)
          + echi χ (1 / 2 + s) := he1
    _ = (Zchi Z.γ s - (1 / 2) * (GammaLogDeriv (3 / 4 + s / 2) - GammaLogDeriv (3 / 2))
          + logDeriv (fun x => DirichletCharacter.LFunction χ.primitiveCharacter x) 2)
          + echi χ (1 / 2 + s) := by rw [hkey]
    _ = (Zchi Z.γ s - (1 / 2) * (GammaLogDeriv (3 / 4 + s / 2) - GammaLogDeriv (3 / 2))
          + (logDeriv (fun x => DirichletCharacter.LFunction χ x) 2 - echi χ 2))
          + echi χ (1 / 2 + s) := by rw [he2']
    _ = Zchi Z.γ s + logDeriv (fun x => DirichletCharacter.LFunction χ x) 2
          - (1 / 2) * (GammaLogDeriv (3 / 4 + s / 2) - GammaLogDeriv (3 / 2))
          + echi χ (1 / 2 + s) - echi χ 2 := by ring

end BandCollapse