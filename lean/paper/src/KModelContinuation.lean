/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KModel
import Kminus
import Beta
import H0Seven12SN
import PNProd
import PNProdHol
import KN212
import X1Hol
import Mathlib

set_option autoImplicit false

/-!
# Analytic continuation of the model term `K_N`

`KModel.KN` is built from `SN`, the density series `∑_k 𝔖(kN) k^{-w}`, as a `tsum`.
That series diverges for `Re w ≤ 1` (see `KModelVacuity.lean` and
`docs/LEMMA34-STATUS.md` §D.14), so on Li--Liu's contour `KModel.KN` degenerates to `0`
for the wrong reason.  The faithful model term is the analytic continuation

  (2.12)  `K_N(s,z) = N^{-(s+z)} · 𝔖(N) ζ(s+z) P_N(s+z) · K_-^G(s,z)`,

where `K_-^G` is the Gamma-quotient continuation of the signed sum of Beta functions
`K_-` (the substitution `B(u,v) = Γ(u)Γ(v)/Γ(u+v)` inside `Kminus`).

This file introduces that continuation (`KminusG`, `SNc`, `KNc`, `KNc212`) and proves the
elementary bridges to the original definitions:

* `SN_eq_SNc`: the Euler product for `Re w > 1` (`H0Seven12SN.SN_eq_eulerProduct`),
  so `SNc` extends `SN` there (for every `N`, with `SN` at `N = 0` computed separately);
* `KminusG_eq_Kminus`: the Beta/Gamma identity, valid on the region where all three Beta
  integrals converge;
* `KN_eq_KNc`: the resulting bridge `KN = KNc`, conditional on `Kminus = KminusG`;
* `KminusG_Gamma_factorization`: Li--Liu's Gamma factorization (4.4)
  `K_-^G = 2^{1-(s+z)} Γ(s+z) cos(π(s+z)/2) X_1(s) X_1(z)`;
* `KNc_eq_212`: Li--Liu Proposition 4.4, the identification of `KNc` with the form (2.12)
  through the functional equation of `ζ` (`riemannZeta_one_sub`).

Both (4.4) and Proposition 4.4 are proved on the strip `0 < Re s, Re z < 3/2` with the
non-degeneracy conditions `s, z ≠ 1/2` (and `s + z ≠ 1` for the zeta functional equation);
these exclusions are forced by Lean's `Γ(-n) = 0` junk convention, not by the mathematics.

**Correction to the naive hypothesis set.**  The pointwise comparison `Kminus = KminusG`
requires the three Beta integrals of `(4.2)` to converge, i.e.
`Re s < 1/2`, `Re z < 1/2` and `Re (s+z) > 0`.  It does **not** hold for all
`0 < Re s, 0 < Re z`: outside that region Mathlib's `betaIntegral` is the junk value `0`
(it is an interval integral of a non-integrable function), while the Gamma quotient is
generically nonzero.  Consequently the identity `KN = KNc` can only be assembled under the
*additional* hypothesis `Kminus s z = KminusG s z`; the hypotheses `0 < Re s`, `0 < Re z`,
`1 < Re (s+z)` of the intended statement are mutually inconsistent with that convergence
region (`betaRegion_disjoint` below records this).  The correct content is that `KNc` *is*
the continuation: it coincides with `KN` wherever both defining expressions are meaningful.
-/

noncomputable section

open scoped BigOperators Topology

namespace BandCollapse

/-- **The Gamma-quotient continuation `K_-^G`** of the model kernel `K_-` of Lemma 4.1:
replace each Beta function in `Kminus` by its Gamma expression
`B(u,v) = Γ(u)Γ(v)/Γ(u+v)`. -/
noncomputable def KminusG (s z : ℂ) : ℂ :=
  Complex.Gamma (1 / 2 - s) * Complex.Gamma (s + z) / Complex.Gamma (1 / 2 + z) +
    Complex.Gamma (1 / 2 - z) * Complex.Gamma (s + z) / Complex.Gamma (1 / 2 + s) -
    Complex.Gamma (1 / 2 - s) * Complex.Gamma (1 / 2 - z) / Complex.Gamma (1 - s - z)

/-- **The continued density series `S_N^c`**: the Euler-product form `𝔖(N) ζ(w) P_N(w)`,
which is the analytic continuation of `SN N` to `Re w > 0` (and, by `SN_eq_SNc`, equals it
for `Re w > 1`). -/
noncomputable def SNc (N : ℕ) (w : ℂ) : ℂ :=
  (singularSeries N : ℂ) * riemannZeta w * PNprod N w

/-- **The continued model term `K_N^c`**, the form (2.12) of Li--Liu. -/
noncomputable def KNc (N : ℕ) (s z : ℂ) : ℂ :=
  (N : ℂ) ^ (-(s + z)) * SNc N (s + z) * KminusG s z

/-- The continued model term in the exact shape of `KN212` (formula (2.12)). -/
noncomputable def KNc212 (N : ℕ) (s z : ℂ) : ℂ :=
  KN212 N (singularSeries N) s z

/-- `K_-^G` is symmetric in its two arguments, like `Kminus`. -/
theorem KminusG_comm (s z : ℂ) : KminusG s z = KminusG z s := by
  unfold KminusG
  rw [show s + z = z + s from by ring,
    show 1 - s - z = 1 - z - s from by ring,
    mul_comm (Complex.Gamma (1 / 2 - s)) (Complex.Gamma (1 / 2 - z))]
  ring

/-- `K_N^c` is symmetric in its two contour variables, like `KN`. -/
theorem KNc_comm (N : ℕ) (s z : ℂ) : KNc N s z = KNc N z s := by
  unfold KNc
  rw [show s + z = z + s from by ring, KminusG_comm]

/-- **The Gamma continuation agrees with `K_-` on the Beta region**: here all three Beta
integrals of `Kminus` converge, so the Gamma formula applies termwise.  The upper bounds
`Re s < 1/2`, `Re z < 1/2` are exactly the convergence of the first arguments; `Re (s+z) > 0`
then follows from the lower bounds. -/
theorem KminusG_eq_Kminus {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re)
    (hs2 : s.re < 1 / 2) (hz2 : z.re < 1 / 2) : KminusG s z = Kminus s z := by
  have hsz : 0 < (s + z).re := by
    rw [Complex.add_re]
    linarith
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have h1 : 0 < (1 / 2 - s).re := by
    rw [Complex.sub_re, hhalf]
    linarith
  have h2 : 0 < (1 / 2 - z).re := by
    rw [Complex.sub_re, hhalf]
    linarith
  unfold KminusG Kminus Beta
  rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 2 - s) (s + z) h1 hsz,
    Complex.betaIntegral_eq_Gamma_mul_div (1 / 2 - z) (s + z) h2 hsz,
    Complex.betaIntegral_eq_Gamma_mul_div (1 / 2 - s) (1 / 2 - z) h1 h2,
    show (1 / 2 - s) + (s + z) = 1 / 2 + z from by ring,
    show (1 / 2 - z) + (s + z) = 1 / 2 + s from by ring,
    show (1 / 2 - s) + (1 / 2 - z) = 1 - s - z from by ring]

/-- **The Euler product for `Re w > 1`, positive `N` case** (`SN_eq_eulerProduct`):
`SN` agrees with the Euler-product continuation `SNc` on the half-plane where it is defined as
a Dirichlet series. -/
theorem SN_eq_SNc_of_pos {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : 1 < w.re) : SN N w = SNc N w := by
  unfold SNc
  rw [SN_eq_eulerProduct hN hw]

/-- **The Euler product at `N = 0` is trivial**: `P_0(w) = 1`, because the index set
`{p // p.Prime ∧ p > 2 ∧ ¬ p ∣ 0}` is empty. -/
theorem PNprod_zero (w : ℂ) : PNprod 0 w = 1 := by
  have hempty : IsEmpty {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ 0} :=
    ⟨fun p => p.2.2.2 (dvd_zero p.1)⟩
  unfold PNprod
  exact tprod_empty

/-- **The density series at `N = 0`**: for `Re w > 1`,
`S_0(w) = ∑_k 𝔖(0) k^{-w} = 𝔖(0) ζ(w)`. -/
theorem SN_zero {w : ℂ} (hw : 1 < w.re) : SN 0 w = (singularSeries 0 : ℂ) * riemannZeta w := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  unfold SN
  have hterm : ∀ k : ℕ,
      (if k = 0 then (0 : ℂ) else (singularSeries (k * 0) : ℂ) * ((k : ℂ) ^ (-w)))
        = (singularSeries 0 : ℂ) * (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w)) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [ite_eq_right hk, ite_eq_right hk, Nat.mul_zero]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  rw [zeta_eq_tsum_one_div_nat_cpow hw]
  refine tsum_congr (fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp [Complex.zero_cpow hw0]
  · rw [ite_eq_right hk, Complex.cpow_neg, one_div]

/-- **The Euler product for `Re w > 1`**: `SN` agrees with the Euler-product continuation
`SNc` on the whole half-plane of convergence, with no restriction on `N` (the case `N = 0`
is `SN_zero` together with `PNprod_zero`). -/
theorem SN_eq_SNc {N : ℕ} {w : ℂ} (hw : 1 < w.re) : SN N w = SNc N w := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    unfold SNc
    rw [SN_zero hw, PNprod_zero, mul_one]
  · exact SN_eq_SNc_of_pos hN hw

/-- **The bridge `K_N = K_N^c`** on the region where both defining expressions are meaningful:
the density series converges (`Re (s+z) > 1`) and the Beta definition of `K_-` agrees with its
Gamma continuation.  The second hypothesis cannot be dropped: see the module docstring.  No
positivity of `N` is needed, because `SN_eq_SNc` holds for every `N` and the factor
`N^{-(s+z)}` is common to both sides. -/
theorem KN_eq_KNc {N : ℕ} {s z : ℂ} (hw : 1 < (s + z).re)
    (hK : Kminus s z = KminusG s z) : KN N s z = KNc N s z := by
  unfold KN KNc
  rw [SN_eq_SNc hw, hK]

/-- The Beta region of `Kminus` and the convergence half-plane of `SN` do not meet: the
hypothesis set `0 < Re s`, `0 < Re z`, `1 < Re (s+z)` can never hold together with
`Re s < 1/2`, `Re z < 1/2`.  This is why `KN_eq_KNc` cannot be stated unconditionally on the
intended range. -/
theorem betaRegion_disjoint {s z : ℂ} (hw : 1 < (s + z).re) :
    ¬(s.re < 1 / 2 ∧ z.re < 1 / 2) := by
  rintro ⟨h1, h2⟩
  rw [Complex.add_re] at hw
  linarith

/-- **Inverse reflection formula**, in the division-free shape used below:
`(Γ (1 - t))⁻¹ = Γ t * sin (π t) / π`.  No hypothesis on `sin` is needed: when
`sin (π t) = 0` both sides vanish in Lean's division-by-zero convention. -/
lemma inv_Gamma_one_sub {t : ℂ} (ht : Complex.Gamma t ≠ 0) :
    (Complex.Gamma (1 - t))⁻¹ = Complex.Gamma t * Complex.sin ((Real.pi : ℂ) * t) / (Real.pi : ℂ) := by
  by_cases hsin : Complex.sin ((Real.pi : ℂ) * t) = 0
  · have hprod : Complex.Gamma t * Complex.Gamma (1 - t) = 0 := by
      rw [Complex.Gamma_mul_Gamma_one_sub, hsin, div_zero]
    have hzero : Complex.Gamma (1 - t) = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h ht
      · exact h
    rw [hzero, inv_zero, hsin]
    simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h := Complex.Gamma_mul_Gamma_one_sub t
    rw [div_eq_mul_inv] at h
    have hG : Complex.Gamma (1 - t) =
        (Real.pi : ℂ) * (Complex.sin ((Real.pi : ℂ) * t))⁻¹ / Complex.Gamma t := by
      rw [eq_div_iff ht, mul_comm]
      exact h
    rw [hG]
    field_simp [ht, hsin, hpi]

/-- **The Gamma form of `X_1`**: for `a = 1/2 - s`,
`X_1(s) = Γ(a) 2^{1-a} sin(π a / 2) / √π`, which follows from Legendre's duplication formula
and Euler's reflection formula. -/
lemma X1_eq_Gamma_formula {a : ℂ}
    (hB : Complex.Gamma (1 - a / 2) ≠ 0)
    (hA2 : Complex.Gamma (a / 2) ≠ 0) :
    Complex.Gamma ((1 + a) / 2) / Complex.Gamma (1 - a / 2) =
      Complex.Gamma a * (2 : ℂ) ^ (1 - a) *
        Complex.sin ((Real.pi : ℂ) * a / 2) / ↑(Real.sqrt Real.pi) := by
  have hdup := Complex.Gamma_mul_Gamma_add_half (a / 2)
  have e1 : (2 : ℂ) * (a / 2) = a := by ring
  rw [e1] at hdup
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (a / 2)
  have hsin : Complex.sin ((Real.pi : ℂ) * a / 2) ≠ 0 := by
    intro h0
    have h0' : Complex.sin ((Real.pi : ℂ) * (a / 2)) = 0 := by
      rwa [show (Real.pi : ℂ) * (a / 2) = (Real.pi : ℂ) * a / 2 from by ring]
    have hz : Complex.Gamma (a / 2) * Complex.Gamma (1 - a / 2) = 0 := by
      rw [hrefl, h0', div_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hA2 h
    · exact hB h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnum : Complex.Gamma (a / 2 + 1 / 2)
      = Complex.Gamma a * (2 : ℂ) ^ (1 - a) * ↑(Real.sqrt Real.pi) /
        Complex.Gamma (a / 2) := by
    rw [eq_div_iff hA2, mul_comm]
    exact hdup
  have hmul : Complex.Gamma (a / 2) * Complex.Gamma (1 - a / 2) *
      Complex.sin ((Real.pi : ℂ) * a / 2) = (Real.pi : ℂ) := by
    have h := congrArg (fun z => z * Complex.sin ((Real.pi : ℂ) * a / 2)) hrefl
    have h' : Complex.sin ((Real.pi : ℂ) * (a / 2)) = Complex.sin ((Real.pi : ℂ) * a / 2) := by
      rw [show (Real.pi : ℂ) * (a / 2) = (Real.pi : ℂ) * a / 2 from by ring]
    rw [h'] at h
    rw [div_mul_cancel₀] at h
    · simpa only [mul_assoc] using h
    · exact hsin
  have hden : Complex.Gamma (1 - a / 2) =
      (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * a / 2) * Complex.Gamma (a / 2)) := by
    rw [eq_div_iff (mul_ne_zero hsin hA2)]
    linear_combination hmul
  rw [show (1 + a) / 2 = a / 2 + 1 / 2 from by ring, hnum, hden]
  have hsqrt : (↑(Real.sqrt Real.pi) : ℂ) ≠ 0 := by
    have : Real.sqrt Real.pi ≠ 0 := by
      rw [Real.sqrt_ne_zero']
      exact Real.pi_pos
    exact_mod_cast this
  field_simp [hA2, hsin, hpi, hsqrt]
  have hsq : (↑(Real.sqrt Real.pi) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hsq]

/-- **Trigonometric identity** behind Li--Liu (4.4): for `a + b + w = 1`,
`sin (πa) + sin (πb) - sin (πw) = 4 cos (πw/2) sin (πa/2) sin (πb/2)`. -/
lemma sin_trig_identity {a b w : ℂ} (habw : a + b + w = 1) :
    Complex.sin ((Real.pi : ℂ) * a) + Complex.sin ((Real.pi : ℂ) * b) -
        Complex.sin ((Real.pi : ℂ) * w)
      = 4 * Complex.cos ((Real.pi : ℂ) * w / 2) * Complex.sin ((Real.pi : ℂ) * a / 2) *
          Complex.sin ((Real.pi : ℂ) * b / 2) := by
  let A : ℂ := (Real.pi : ℂ) * a
  let B : ℂ := (Real.pi : ℂ) * b
  have hw1 : w = 1 - a - b := by linear_combination habw
  have hw : (Real.pi : ℂ) * w = (Real.pi : ℂ) - (A + B) := by
    simp only [A, B]
    rw [hw1]
    ring_nf
  have hsinw : Complex.sin ((Real.pi : ℂ) * w) = Complex.sin (A + B) := by
    rw [hw, Complex.sin_pi_sub]
  have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) = Complex.sin ((A + B) / 2) := by
    have harg : (Real.pi : ℂ) * w / 2 = (Real.pi : ℂ) / 2 - (A + B) / 2 := by
      rw [hw]
      ring_nf
    rw [harg, Complex.cos_pi_div_two_sub]
  have hsum : Complex.sin A + Complex.sin B =
      2 * Complex.sin ((A + B) / 2) * Complex.cos ((A - B) / 2) := by
    have h1 : A = (A + B) / 2 + (A - B) / 2 := by ring_nf
    have h2 : B = (A + B) / 2 - (A - B) / 2 := by ring_nf
    rw [h1, h2, Complex.sin_add, Complex.sin_sub]
    ring_nf
  have hsin2 : Complex.sin (A + B) =
      2 * Complex.sin ((A + B) / 2) * Complex.cos ((A + B) / 2) := by
    calc Complex.sin (A + B) = Complex.sin (2 * ((A + B) / 2)) :=
          congrArg Complex.sin (show A + B = 2 * ((A + B) / 2) from by ring_nf)
      _ = 2 * Complex.sin ((A + B) / 2) * Complex.cos ((A + B) / 2) :=
          Complex.sin_two_mul ((A + B) / 2)
  have hdiff : Complex.cos ((A - B) / 2) - Complex.cos ((A + B) / 2) =
      2 * Complex.sin (A / 2) * Complex.sin (B / 2) := by
    have h1 : (A - B) / 2 = A / 2 - B / 2 := by ring_nf
    have h2 : (A + B) / 2 = A / 2 + B / 2 := by ring_nf
    rw [h1, h2, Complex.cos_sub, Complex.cos_add]
    ring_nf
  have hmain : Complex.sin A + Complex.sin B - Complex.sin (A + B) =
      4 * Complex.sin ((A + B) / 2) * Complex.sin (A / 2) * Complex.sin (B / 2) := by
    rw [hsum, hsin2]
    calc 2 * Complex.sin ((A + B) / 2) * Complex.cos ((A - B) / 2) -
          2 * Complex.sin ((A + B) / 2) * Complex.cos ((A + B) / 2)
        = 2 * Complex.sin ((A + B) / 2) *
            (Complex.cos ((A - B) / 2) - Complex.cos ((A + B) / 2)) := by ring_nf
      _ = 2 * Complex.sin ((A + B) / 2) *
            (2 * Complex.sin (A / 2) * Complex.sin (B / 2)) := by rw [hdiff]
      _ = 4 * Complex.sin ((A + B) / 2) * Complex.sin (A / 2) * Complex.sin (B / 2) := by
            ring
  rw [hsinw, hcos]
  simp only [A, B] at hmain ⊢
  linear_combination hmain

/-- **Li--Liu (4.4), the Gamma factorization of `K_-^G`**:
for `0 < Re s, Re z < 3/2` and `s, z ≠ 1/2` (the points where the Gamma quotients have
zero denominators in Lean's convention),

`K_-^G(s,z) = 2^{1-(s+z)} Γ(s+z) cos (π(s+z)/2) X_1(s) X_1(z)`.

The restrictions `s ≠ 1/2`, `z ≠ 1/2` are artifacts of Mathlib's convention
`Γ(-n) = 0`: at `s = 1/2` the product `Γ(1/2-s) Γ(s+z) / Γ(1/2+z)` has a junk value.
The identity itself is the standard Beta/Gamma factorization. -/
theorem KminusG_Gamma_factorization {s z : ℂ} (hs : 0 < s.re) (hs2 : s.re < 3 / 2) (hsne : s ≠ 1 / 2)
    (hz : 0 < z.re) (hz2 : z.re < 3 / 2) (hzne : z ≠ 1 / 2) :
    KminusG s z =
      (2 : ℂ) ^ (1 - (s + z)) * Complex.Gamma (s + z) *
        Complex.cos ((Real.pi : ℂ) * (s + z) / 2) * X1 s * X1 z := by
  set a : ℂ := 1 / 2 - s with ha_def
  set b : ℂ := 1 / 2 - z with hb_def
  set w : ℂ := s + z with hw_def
  have habw : a + b + w = 1 := by
    simp only [ha_def, hb_def, hw_def]
    ring
  have hre_a : a.re = 1 / 2 - s.re := by simp [ha_def, Complex.sub_re]
  have hre_b : b.re = 1 / 2 - z.re := by simp [hb_def, Complex.sub_re]
  have hre_w : w.re = s.re + z.re := by simp [hw_def, Complex.add_re]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : (↑(Real.sqrt Real.pi) : ℂ) ≠ 0 := by
    have : Real.sqrt Real.pi ≠ 0 := by
      rw [Real.sqrt_ne_zero']
      exact Real.pi_pos
    exact_mod_cast this
  -- Gamma non-vanishing
  have ha : Complex.Gamma a ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : a.re = -(m : ℝ) := by rw [hm]; simp
    have hgt : -1 < a.re := by rw [hre_a]; linarith
    rw [hre] at hgt
    have hm0 : m = 0 := by
      have hmlt : (m : ℝ) < 1 := by linarith
      have hm1 : m < 1 := by exact_mod_cast hmlt
      omega
    subst hm0
    simp only [Nat.cast_zero, neg_zero] at hm
    have haeq : (1 : ℂ) / 2 - s = 0 := by simpa [ha_def] using hm
    exact hsne (by linear_combination -haeq)
  have hb : Complex.Gamma b ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : b.re = -(m : ℝ) := by rw [hm]; simp
    have hgt : -1 < b.re := by rw [hre_b]; linarith
    rw [hre] at hgt
    have hm0 : m = 0 := by
      have hmlt : (m : ℝ) < 1 := by linarith
      have hm1 : m < 1 := by exact_mod_cast hmlt
      omega
    subst hm0
    simp only [Nat.cast_zero, neg_zero] at hm
    have hbeq : (1 : ℂ) / 2 - z = 0 := by simpa [hb_def] using hm
    exact hzne (by linear_combination -hbeq)
  have hw : Complex.Gamma w ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : w.re = -(m : ℝ) := by rw [hm]; simp
    rw [hre_w] at hre
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have ha2 : Complex.Gamma (a / 2) ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : (a / 2).re = -(m : ℝ) := by rw [hm]; simp
    have hgt : -1 / 2 < (a / 2).re := by
      rw [Complex.div_re, hre_a]; norm_num; linarith
    rw [hre] at hgt
    have hm0 : m = 0 := by
      have hmlt : (m : ℝ) < 1 := by linarith
      have hm1 : m < 1 := by exact_mod_cast hmlt
      omega
    subst hm0
    simp only [Nat.cast_zero, neg_zero] at hm
    have ha0 : a = 0 := by
      have h2a := congrArg (fun t : ℂ => 2 * t) hm
      simpa using h2a
    have haeq : (1 : ℂ) / 2 - s = 0 := by simpa [ha_def] using ha0
    exact hsne (by linear_combination -haeq)
  have hb2 : Complex.Gamma (b / 2) ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : (b / 2).re = -(m : ℝ) := by rw [hm]; simp
    have hgt : -1 / 2 < (b / 2).re := by
      rw [Complex.div_re, hre_b]; norm_num; linarith
    rw [hre] at hgt
    have hm0 : m = 0 := by
      have hmlt : (m : ℝ) < 1 := by linarith
      have hm1 : m < 1 := by exact_mod_cast hmlt
      omega
    subst hm0
    simp only [Nat.cast_zero, neg_zero] at hm
    have hb0 : b = 0 := by
      have h2b := congrArg (fun t : ℂ => 2 * t) hm
      simpa using h2b
    have hbeq : (1 : ℂ) / 2 - z = 0 := by simpa [hb_def] using hb0
    exact hzne (by linear_combination -hbeq)
  have hBa : Complex.Gamma (1 - a / 2) ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : (1 - a / 2).re = -(m : ℝ) := by rw [hm]; simp
    have hgt : 3 / 4 < (1 - a / 2).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.div_re, hre_a]
      norm_num
      linarith
    rw [hre] at hgt
    have hmlt : (m : ℝ) < 0 := by linarith
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hBb : Complex.Gamma (1 - b / 2) ≠ 0 := by
    intro hzero
    rw [Complex.Gamma_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    have hre : (1 - b / 2).re = -(m : ℝ) := by rw [hm]; simp
    have hgt : 3 / 4 < (1 - b / 2).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.div_re, hre_b]
      norm_num
      linarith
    rw [hre] at hgt
    have hmlt : (m : ℝ) < 0 := by linarith
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have haux : Complex.Gamma a * Complex.Gamma w / Complex.Gamma (1 - b) +
      Complex.Gamma b * Complex.Gamma w / Complex.Gamma (1 - a) -
      Complex.Gamma a * Complex.Gamma b / Complex.Gamma (1 - w) =
      Complex.Gamma a * Complex.Gamma b * Complex.Gamma w *
        (Complex.sin ((Real.pi : ℂ) * a) + Complex.sin ((Real.pi : ℂ) * b) -
          Complex.sin ((Real.pi : ℂ) * w)) / (Real.pi : ℂ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      inv_Gamma_one_sub hb, inv_Gamma_one_sub ha, inv_Gamma_one_sub hw]
    field_simp [hpi]
    ring
  have hX1s : X1 s = Complex.Gamma a * (2 : ℂ) ^ (1 - a) *
      Complex.sin ((Real.pi : ℂ) * a / 2) / ↑(Real.sqrt Real.pi) := by
    unfold X1
    have e1 : (3 / 2 - s) / 2 = (1 + a) / 2 := by simp [ha_def]; ring
    have e2 : (3 / 2 + s) / 2 = 1 - a / 2 := by simp [ha_def]; ring
    rw [e1, e2]
    exact X1_eq_Gamma_formula hBa ha2
  have hX1z : X1 z = Complex.Gamma b * (2 : ℂ) ^ (1 - b) *
      Complex.sin ((Real.pi : ℂ) * b / 2) / ↑(Real.sqrt Real.pi) := by
    unfold X1
    have e1 : (3 / 2 - z) / 2 = (1 + b) / 2 := by simp [hb_def]; ring
    have e2 : (3 / 2 + z) / 2 = 1 - b / 2 := by simp [hb_def]; ring
    rw [e1, e2]
    exact X1_eq_Gamma_formula hBb hb2
  have hpow : (2 : ℂ) ^ (1 - w) * (2 : ℂ) ^ (1 - a) * (2 : ℂ) ^ (1 - b) = 4 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have e : (1 : ℂ) - w + ((1 : ℂ) - a + ((1 : ℂ) - b)) = 2 := by
      linear_combination -habw
    calc (2 : ℂ) ^ (1 - w) * (2 : ℂ) ^ (1 - a) * (2 : ℂ) ^ (1 - b)
        = (2 : ℂ) ^ (1 - w) * ((2 : ℂ) ^ (1 - a) * (2 : ℂ) ^ (1 - b)) := by ring
      _ = (2 : ℂ) ^ (1 - w) * (2 : ℂ) ^ ((1 - a) + (1 - b)) := by
          rw [Complex.cpow_add (x := (2 : ℂ)) (1 - a) (1 - b) h2]
      _ = (2 : ℂ) ^ ((1 - w) + ((1 - a) + (1 - b))) := by
          rw [Complex.cpow_add (x := (2 : ℂ)) (1 - w) ((1 - a) + (1 - b)) h2]
      _ = (2 : ℂ) ^ (2 : ℂ) := by rw [e]
      _ = 4 := by norm_num
  have hsqrt2 : (↑(Real.sqrt Real.pi) : ℂ) * ↑(Real.sqrt Real.pi) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  unfold KminusG
  have e1 : (1 : ℂ) / 2 + z = 1 - b := by simp [hb_def]; ring
  have e2 : (1 : ℂ) / 2 + s = 1 - a := by simp [ha_def]; ring
  have e3 : 1 - s - z = 1 - w := by simp [hw_def]; ring
  rw [e1, e2, e3, haux, hX1s, hX1z, sin_trig_identity habw]
  field_simp [hpi, hsqrt]
  rw [show (↑(Real.sqrt Real.pi) : ℂ) ^ 2 = (Real.pi : ℂ) from by rw [sq, hsqrt2]]
  ring_nf
  rw [← hpow]
  ring

/-- **The exponential factor of (2.12)**: for `N > 0`,
`N^{-w} 2^{1-w} = (π/N)^w · 2 (2π)^{-w}`.  This is the elementary `cpow` identity that turns
the `K_-^G` term `2^{1-w} Γ(w) cos(πw/2)` into the zeta functional-equation factor. -/
theorem cpow_N_two_factor {N : ℕ} (hN : 0 < N) (w : ℂ) :
    (N : ℂ) ^ (-w) * (2 : ℂ) ^ (1 - w) =
      ((Real.pi : ℂ) / N) ^ w * (2 * (2 * (Real.pi : ℂ)) ^ (-w)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  -- nonvanishing of powers
  have h2w : (2 : ℂ) ^ w ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact h2
  have hpw : (Real.pi : ℂ) ^ w ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact hpi
  have hNw : (N : ℂ) ^ w ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact hNc
  have h2mw : (2 : ℂ) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact h2
  have hpmw : (Real.pi : ℂ) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact hpi
  have hNmw : (N : ℂ) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact hNc
  have hdiv : ((Real.pi : ℂ) / N) ^ w = (Real.pi : ℂ) ^ w / (N : ℂ) ^ w := by
    have := Complex.div_cpow_ofReal_nonneg (a := Real.pi) (b := (N:ℝ)) Real.pi_pos.le (Nat.cast_nonneg N) w
    simpa using this
  have h1 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    have h1w : (1 : ℂ) - w = 1 + (-w) := by ring
    rw [h1w, Complex.cpow_add (x := (2 : ℂ)) 1 (-w) h2]
    norm_num
  have h2pimw : (2 * (Real.pi : ℂ)) ^ (-w) = (2 : ℂ) ^ (-w) * (Real.pi : ℂ) ^ (-w) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (-w)
    simpa using this
  have hpi_inv : (Real.pi : ℂ) ^ w * (Real.pi : ℂ) ^ (-w) = 1 := by
    rw [← Complex.cpow_add _ _ hpi]
    simp
  have h2_inv : (2 : ℂ) ^ w * (2 : ℂ) ^ (-w) = 1 := by
    rw [← Complex.cpow_add _ _ h2]
    simp
  have hN_inv : (N : ℂ) ^ w * (N : ℂ) ^ (-w) = 1 := by
    rw [← Complex.cpow_add _ _ hNc]
    simp
  rw [h1, hdiv, h2pimw]
  -- now pure algebra in cpow atoms
  field_simp [h2w, hpw, hNw, h2mw, hpmw, hNmw]
  rw [mul_comm ((N : ℂ) ^ (-w)) ((N : ℂ) ^ w), hN_inv, hpi_inv]

/-- **Li--Liu Proposition 4.4**: for `N > 0` and `0 < Re s, Re z < 3/2` (with `s, z ≠ 1/2`
and `s + z ≠ 1`), the continued model term `K_N^c` equals the form (2.12)

`K_N(s,z) = 𝔖(N) (π/N)^{s+z} P_N(s+z) ζ(1-s-z) X_1(s) X_1(z)`.

Proof: substitute `K_-^G` by its Gamma factorization (`KminusG_Gamma_factorization`) and apply
the functional equation `riemannZeta_one_sub`; the exponential factors match by
`cpow_N_two_factor`.  The hypotheses `s, z ≠ 1/2` are the Lean junk-value artifacts of the
Gamma quotients (see `KminusG_Gamma_factorization`); `s + z ≠ 1` is where the functional
equation for `ζ` is stated. -/
theorem KNc_eq_212 {N : ℕ} (hN : 0 < N) {s z : ℂ}
    (hs : 0 < s.re) (hs2 : s.re < 3 / 2) (hsne : s ≠ 1 / 2)
    (hz : 0 < z.re) (hz2 : z.re < 3 / 2) (hzne : z ≠ 1 / 2) (hw1 : s + z ≠ 1) :
    KNc N s z = (singularSeries N : ℂ) * ((Real.pi : ℂ) / N) ^ (s + z) *
      PNprod N (s + z) * riemannZeta (1 - (s + z)) * X1 s * X1 z := by
  unfold KNc SNc
  rw [KminusG_Gamma_factorization hs hs2 hsne hz hz2 hzne]
  set w : ℂ := s + z with hw_def
  have hw1' : w ≠ 1 := by rw [hw_def]; exact hw1
  have hwre : 0 < w.re := by rw [hw_def, Complex.add_re]; linarith
  have hwneg : ∀ n : ℕ, w ≠ -↑n := by
    intro n h
    have hre : w.re = -(n : ℝ) := by rw [h]; simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hζ := riemannZeta_one_sub (s := w) hwneg hw1'
  have hkey := cpow_N_two_factor (N := N) hN w
  calc (N : ℂ) ^ (-w) * ((singularSeries N : ℂ) * riemannZeta w * PNprod N w) *
        ((2 : ℂ) ^ (1 - w) * Complex.Gamma w * Complex.cos ((Real.pi : ℂ) * w / 2) *
          X1 s * X1 z)
      = ((N : ℂ) ^ (-w) * (2 : ℂ) ^ (1 - w)) *
          ((singularSeries N : ℂ) * riemannZeta w * PNprod N w * Complex.Gamma w *
            Complex.cos ((Real.pi : ℂ) * w / 2) * X1 s * X1 z) := by ring
    _ = (((Real.pi : ℂ) / N) ^ w * (2 * (2 * (Real.pi : ℂ)) ^ (-w))) *
          ((singularSeries N : ℂ) * riemannZeta w * PNprod N w * Complex.Gamma w *
            Complex.cos ((Real.pi : ℂ) * w / 2) * X1 s * X1 z) := by rw [hkey]
    _ = (singularSeries N : ℂ) * ((Real.pi : ℂ) / N) ^ w * PNprod N w *
          (2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
            Complex.cos ((Real.pi : ℂ) * w / 2) * riemannZeta w) * X1 s * X1 z := by ring
    _ = (singularSeries N : ℂ) * ((Real.pi : ℂ) / N) ^ w * PNprod N w *
          riemannZeta (1 - w) * X1 s * X1 z := by
        rw [← hζ]

/-- `KNc` coincides with the definition `KNc212` (which is `KN212` at `S = 𝔖(N)`) on the
same strip; this is `KNc_eq_212` read through the definition of `KN212`. -/
theorem KNc_eq_KNc212 {N : ℕ} (hN : 0 < N) {s z : ℂ}
    (hs : 0 < s.re) (hs2 : s.re < 3 / 2) (hsne : s ≠ 1 / 2)
    (hz : 0 < z.re) (hz2 : z.re < 3 / 2) (hzne : z ≠ 1 / 2) (hw1 : s + z ≠ 1) :
    KNc N s z = KNc212 N s z := by
  rw [KNc_eq_212 hN hs hs2 hsne hz hz2 hzne hw1]
  unfold KNc212 KN212
  rfl

end BandCollapse