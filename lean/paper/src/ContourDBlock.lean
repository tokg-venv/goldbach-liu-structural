/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourTruncation
import H0Seven12Diag

/-!
# The `D_N` block in the language of the contour functional

`Operator.TquadForm` is the quadratic form of the residual operator
`T_N = P_N - D_N - K_N` on the contour `Γ_N = (α+iℝ) ⊔ (β+iℝ)`.  Its `D` summand
has kernel `D_N(s + conj z)`, and `Operator.T_quadForm_vanishes` isolates the
`D` block as an abstract hypothesis

    (hD)  quadD h = ∑_m Λ(m)²/m · H(m) · conj H(m).

This file supplies the **concrete functional** that `hD` should be about, in the
same language as `Tapply`/`TquadForm` (same two lines, same Hardy weight
`(1+s)(1+conj z)`, same outer conjugation), so that `hD` can eventually be
*proved* rather than assumed:

* `Dkernel`, `Dapply`, `DquadForm` — the `D` block of the operator;
* `Dkernel_eq_tsum` — the pointwise Dirichlet expansion of the kernel;
* `Dbilinear` — the conjugation-free core of `DquadForm` (one line, bilinear in
  the two slots);
* `Dkernel_mul_window` / `Dbilinear_eq_neg_doubleContourDN` — the identification
  with the paper's Lemma 7.2 object `H0Seven12Diag.doubleContourDN`: choosing the
  test function `h(t) = (1+σ+it) N^{σ+it} mellin Φ(σ+it)` cancels the Hardy
  weight and the `N^{s+z}`, leaving `-∫∫ diagIntegrand`;
* `Dbilinear_eq_diag` / `Dbilinear_eq_diagSum` — hence, by the already proved
  `seven5_double_contour_eq`, the `D` block **is** the diagonal sum
  `∑_n Λ(n)²/n · (2π Φ(n/N))²` (with the sign of `E_N = P_N - D_N - K_N`).

What is deliberately *not* attempted here: the passage from the Hermitian form
`DquadForm` to the bilinear core.  `DquadForm` conjugates the inner integral,
so matching it with `Dbilinear` needs the symmetry `conj ∫ n^{-s} h = ∫ n^{-conj s} h`
on the line, i.e. a reality hypothesis on the test function (for a window `Φ`
with real data on the line this is the paper's convention, but it is a genuine
hypothesis in the formal statement).  That is the only remaining interface
obligation on the `D` side; everything on this side is unconditional.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ArithmeticFunction
open scoped Topology

attribute [local instance] Classical.propDecidable

namespace BandCollapse

/-! ## 1. The kernel of the `D` block -/

/-- **The `D_N` summand of the bilinear kernel.**  This is the *conjugation-free*
kernel: it is what `Dbilinear` integrates, and it is the object that the paper's
(7.5) / Lemma 7.2 computes (`doubleContourDN`, which has `D_N(s + z)` and no
conjugation anywhere).  The quadratic form does **not** use this one. -/
noncomputable def Dkernel (N : ℕ) (s z : ℂ) : ℂ :=
  -DN N (s + z) / ((1 + s) * (1 + z))

/-- **The `D_N` summand of the kernel of `T_N`** (Round 154): the second slot
carries `conj z`, exactly as in `Operator.kernel`.  This is the kernel of the
quadratic form `DquadForm`; the conjugation it puts in the second slot is what
turns the `D` block into a modulus. -/
noncomputable def DkernelC (N : ℕ) (s z : ℂ) : ℂ :=
  -DN N (s + starRingEnd ℂ z) / ((1 + s) * (1 + starRingEnd ℂ z))

/-- The real coefficient `diagCoeff` cast to `ℂ` is the arithmetic weight
`Λ(n)²[n coprime N]` of `D_N`. -/
theorem diagCoeff_cast (N n : ℕ) :
    (diagCoeff N n : ℂ)
      = if Nat.Coprime n N then ((vonMangoldt n : ℂ) ^ 2) else 0 := by
  unfold diagCoeff
  split_ifs with h
  · push_cast
    ring
  · simp

/-- **Pointwise Dirichlet expansion of the `D` kernel**: the `tsum` defining
`D_N` pulled inside the Hardy weight. -/
theorem Dkernel_eq_tsum (N : ℕ) (s z : ℂ) :
    Dkernel N s z
      = ∑' n : ℕ,
          -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + (s + z))))
            / ((1 + s) * (1 + z)) := by
  rw [Dkernel, DN_eq_tsum_nat]
  simp_rw [← diagCoeff_cast]
  rw [div_eq_mul_inv, ← tsum_neg, ← tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  rw [div_eq_mul_inv]

/-! ## 2. The `D` block of the operator -/

/-- **The action of the `D` block** at the point `s` of the contour: the same
shape as `Operator.Tapply`, with the `D` kernel in place of the full one. -/
noncomputable def Dapply (N : ℕ) (alpha beta : ℝ) (s : ℂ) (h : ContourFun) : ℂ :=
  (∫ t : ℝ, DkernelC N s (onLine alpha t) * h.1 t)
    + (∫ t : ℝ, DkernelC N s (onLine beta t) * h.2 t)

/-- **The quadratic form of the `D` block**: the same shape as
`Operator.TquadForm`, so that `DquadForm N α β` is a legitimate instance for the
`quadD` slot of `Operator.T_quadForm_vanishes`. -/
noncomputable def DquadForm (N : ℕ) (alpha beta : ℝ) (h : ContourFun) : ℂ :=
  (∫ t : ℝ, (starRingEnd ℂ) (Dapply N alpha beta (onLine alpha t) h) * h.1 t)
    + (∫ t : ℝ, (starRingEnd ℂ) (Dapply N alpha beta (onLine beta t) h) * h.2 t)

/-- **The conjugation-free core of `DquadForm`** on a single line `σ + iℝ`:
bilinear in the two slots, no outer conjugation.  This is the object that the
paper's Lemma 7.2 computes. -/
noncomputable def Dbilinear (N : ℕ) (σ : ℝ) (g₁ g₂ : ℝ → ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, Dkernel N (onLine σ p.1) (onLine σ p.2) * g₁ p.1 * g₂ p.2

/-! ## 3. Identification with Lemma 7.2

The paper's (7.5) integrates `mellin Φ(s) mellin Φ(z) N^{s+z} D_N(s+z)` against
`|ds||dz|`, with no Hardy weight.  Choosing on each line

    h(t) = (1 + σ + it) · N^{σ+it} · mellin Φ(σ+it)

absorbs the weight `(1+s)(1+z)` and the factor `N^{s+z}`: the `D`-kernel
integrand becomes exactly `-diagIntegrand`.  That is the content of the next
lemma, and it is what makes `Dbilinear` recognizably the `D` block of the paper
rather than a new object. -/

/-- **Pointwise absorption of the Hardy weight.** -/
theorem Dkernel_mul_window {N : ℕ} (hN : N ≠ 0) {σ : ℝ} (hσ : -1 < σ)
    (Φ : ℝ → ℂ) (p : ℝ × ℝ) :
    Dkernel N (onLine σ p.1) (onLine σ p.2)
        * ((1 + onLine σ p.1) * (N : ℂ) ^ (onLine σ p.1) * mellin Φ (onLine σ p.1))
        * ((1 + onLine σ p.2) * (N : ℂ) ^ (onLine σ p.2) * mellin Φ (onLine σ p.2))
      = -diagIntegrand N Φ σ p := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h1 : ((1 : ℂ) + ((σ : ℂ) + (p.1 : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : ((1 : ℂ) + ((σ : ℂ) + (p.2 : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold Dkernel diagIntegrand
  simp only [onLine]
  have key : (N : ℂ) ^ ((σ : ℂ) + (p.1 : ℂ) * Complex.I +
        ((σ : ℂ) + (p.2 : ℂ) * Complex.I))
      = (N : ℂ) ^ ((σ : ℂ) + (p.1 : ℂ) * Complex.I) *
        (N : ℂ) ^ ((σ : ℂ) + (p.2 : ℂ) * Complex.I) :=
    Complex.cpow_add _ _ hNc
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h1 h2), key]
  ring

/-- **`Dbilinear` is minus the paper's double contour** for the window
`h = (1+·)N^{·}mellin Φ`.  The constant `(2π)²` disappears because
`doubleContourDN` carries the inversion factor `(2πi)^{-2}`. -/
theorem Dbilinear_eq_neg_doubleContourDN (N : ℕ) (hN : 0 < N) (Φ : ℝ → ℂ)
    {σ : ℝ} (hσ : -1 < σ) :
    Dbilinear N σ
        (fun t => (1 + onLine σ t) * (N : ℂ) ^ (onLine σ t) * mellin Φ (onLine σ t))
        (fun t => (1 + onLine σ t) * (N : ℂ) ^ (onLine σ t) * mellin Φ (onLine σ t))
      = -((2 * (Real.pi : ℂ)) ^ 2) * doubleContourDN N Φ σ := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero hπ
  rw [Dbilinear, doubleContourDN]
  simp_rw [Dkernel_mul_window hN.ne' hσ]
  rw [integral_neg]
  field_simp

/-- **The `D` block is the diagonal sum** (Lemma 7.2, `seven5_double_contour_eq`),
in the bilinear language: for a `C⁷` window `Φ` supported in `(1/3, 2/3)` and a
line `0 < σ ≤ 1/9`, the `D` double contour collapses onto `Ddiag`. -/
theorem Dbilinear_eq_diag {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {r σ : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) (hσ9 : σ ≤ 1 / 9) :
    Dbilinear N σ
        (fun t => (1 + onLine σ t) * (N : ℂ) ^ (onLine σ t) * mellin Φ (onLine σ t))
        (fun t => (1 + onLine σ t) * (N : ℂ) ^ (onLine σ t) * mellin Φ (onLine σ t))
      = -((2 * (Real.pi : ℂ)) ^ 2) * Ddiag N Φ := by
  rw [Dbilinear_eq_neg_doubleContourDN N hN Φ (by linarith),
    seven5_double_contour_eq hN hr hr2 hΦ hsupp hσ hσ9]

/-- **The diagonal shape used in `Operator.T_quadForm_vanishes`.**  Writing
`H(n) = 2π Φ(n/N)`, the `D` block is `-∑_n Λ(n)²/n · H(n)²`, i.e. the diagonal
sum with the sign of `E_N = P_N - D_N - K_N`.  (This is the bilinear — not
conjugated — form; see the module docstring.) -/
theorem Dbilinear_eq_diagSum {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℂ} {r σ : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 6) (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) (hσ9 : σ ≤ 1 / 9) :
    Dbilinear N σ
        (fun t => (1 + onLine σ t) * (N : ℂ) ^ (onLine σ t) * mellin Φ (onLine σ t))
        (fun t => (1 + onLine σ t) * (N : ℂ) ^ (onLine σ t) * mellin Φ (onLine σ t))
      = -∑' n : ℕ,
          (diagCoeff N n : ℂ) * (n : ℂ)⁻¹ *
            ((2 * (Real.pi : ℂ)) * Φ ((n : ℝ) / N)) ^ 2 := by
  rw [Dbilinear_eq_diag hN hr hr2 hΦ hsupp hσ hσ9]
  unfold Ddiag
  rw [neg_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr (fun n => ?_)
  ring

end BandCollapse
