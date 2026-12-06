import Mathlib
import UH

/-!
# The Hardy space of a strip, after Li--Liu

From the primary source (`docs/refs/LiLiu-conditional-Goldbach-2026-11.txt`).
For a strip `S = {s : alpha < Re s < beta}`, Li--Liu (5.1) define `H^2(S)` as
the holomorphic functions on `S` with

    ||h||^2 = sup over 0 < eps < (beta-alpha)/2 of
                int_t ( |h(alpha+eps+it)|^2 + |h(beta-eps+it)|^2 ) dt

finite, and (5.2) the Fourier--Laplace transform

    (U_H psi)(s) = (1/sqrt(2 pi)) int_tau psi(tau) e^(s tau) dtau,

which by (5.3) is a unitary from `L^2(R, w dtau)`, with
`w(tau) = e^(2 alpha tau) + e^(2 beta tau)`, onto `H^2(S)`.

This file records the definitions faithfully.  Note that an earlier attempt
in `Hardy.lean` modelled the space by the Paley--Wiener condition (Fourier
transform supported on a half-line); that is a different object.  Li--Liu's
space consists of holomorphic functions on a strip with two boundary
components carrying a compatibility condition. -/

open MeasureTheory

namespace BandCollapse

/-- **The strip** `S = {s : alpha < Re s < beta}`. -/
def strip (α β : ℝ) : Set ℂ := {s | α < s.re ∧ s.re < β}

theorem isOpen_strip (α β : ℝ) : IsOpen (strip α β) := by
  have h : strip α β = {s : ℂ | α < s.re} ∩ {s : ℂ | s.re < β} := by
    ext s
    simp [strip]
  rw [h]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_nonempty {α β : ℝ} (h : α < β) : (strip α β).Nonempty := by
  refine ⟨((α + β) / 2 : ℝ), ?_, ?_⟩ <;> simp [] <;> linarith

/-- The sum of squared line norms at equal distances from the two edges. -/
noncomputable def hardyInteriorEnergy (α β ε : ℝ) (h : ℂ → ℂ) : ℝ :=
  ∫ t : ℝ, ‖h ((α + ε : ℝ) + t * Complex.I)‖ ^ 2
      + ‖h ((β - ε : ℝ) + t * Complex.I)‖ ^ 2

/-- **The squared norm of a Hardy function**, as the supremum in (5.1). -/
noncomputable def hardyNormSq (α β : ℝ) (h : ℂ → ℂ) : ℝ :=
  sSup {v : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < (β - α) / 2 ∧ v = hardyInteriorEnergy α β ε h}

/-- **The Hardy space of a nonempty strip.** The interior line data lie
in L² and their squared norms have a common finite upper bound. -/
def HardyStrip (α β : ℝ) (h : ℂ → ℂ) : Prop :=
  α < β ∧ DifferentiableOn ℂ h (strip α β) ∧ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < (β-α)/2 →
    MemLp (fun t : ℝ => h ((α + ε : ℝ) + t * Complex.I)) 2 volume ∧
    MemLp (fun t : ℝ => h ((β - ε : ℝ) + t * Complex.I)) 2 volume ∧
    hardyInteriorEnergy α β ε h ≤ C

/-- A nonzero constant has infinite line L² norm on every strip. -/
theorem not_hardyStrip_const {α β : ℝ} {c : ℂ} (hc : c ≠ 0) :
    ¬ HardyStrip α β (fun _ => c) := by
  rintro ⟨hab,_,C,hC⟩
  have h := (hC ((β-α)/4) (by linarith) (by linarith)).1
  simp [memLp_const_iff (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤),hc] at h

/-- The weight `w_{H,alpha,beta}(tau) = e^(2 alpha tau) + e^(2 beta tau)` of
(5.3). -/
noncomputable def hardyWeight (α β τ : ℝ) : ℝ :=
  Real.exp (2 * α * τ) + Real.exp (2 * β * τ)

theorem hardyWeight_pos (α β τ : ℝ) : 0 < hardyWeight α β τ := by
  unfold hardyWeight
  positivity

end BandCollapse
