import ContourKernelBlocks
import ContourIntegrableD
import ContourPIdentBand
import ContourIntegrableP
import ContourIntegrableK

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Final assembly: the quadratic form of `T_N` vanishes on the band-limited class

This file performs the final assembly of Corollary 3.3 in the contour language.  On the
band-limited class (`BandContour`) the argument is:

* `hadd_holds` splits the quadratic form of `T_N` into the three block quadratic forms;
* the P block equals the arithmetic form and collapses to the diagonal sum
  (`PN_collapse_on_band`, Theorem 3.1);
* the D block equals the same diagonal sum up to sign (`hD_on_band`);
* `BandContour.Hreal` identifies the two diagonal sums;
* the K block vanishes (`KquadFormBlock = 0`, Theorem 3.2).

The remaining inputs are stated explicitly and uniformly over the class:

* `KernelIntegrable` for the three blocks (the Li--Liu Proposition 5.3 input);
* `TquadFormKernel Pkernel = PquadForm` (the Fubini identification of the P block);
* `KquadFormBlock = 0` (Theorem 3.2, the K-block vanishing).

These are exactly the outstanding analytic inputs; everything else is proved.
-/

noncomputable section

open scoped BigOperators
open ArithmeticFunction

namespace BandCollapse

set_option maxHeartbeats 2400000 in
private theorem quadForm_vanishes_on_band_of_model {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (model : ℂ → ℂ → ℂ)
    (hN : 1 ≤ N) (hN0 : 0 < N) (hM : 2 * M < N)
    (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4) (hK0 : 0 ≤ K)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hIntP : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => Pkernel N s z) α β h)
    (hIntD : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => DkernelC N s z) α β h)
    (hIntK : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => -model s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h)
    (hPident : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadFormKernel (fun s z => Pkernel N s z) α β h = PquadForm N α β h)
    (hKvan : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadFormKernel (fun s z => -model s (starRingEnd ℂ z) /
        ((1 + s) * (1 + starRingEnd ℂ z))) α β h = 0) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadForm N model α β h = 0 := by
  intro h B
  have hsplit := hadd_holds_of_model model (hIntP h B) (hIntD h B) (hIntK h B)
  have hP := PN_collapse_on_band hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth
    hN0 hM h B
  have hD := hD_on_band (N := N) (M := M) hα hβ hαc hβc hC2 hK0 h B
  have hdiag : (∑ x ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
      (vonMangoldt x : ℂ) ^ 2 / (x : ℂ) * HcontourAt h α β x
        * (starRingEnd ℂ) (HcontourAt h α β x))
      = ∑ x ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
      (vonMangoldt x : ℂ) ^ 2 / (x : ℂ) * KcontourAt h α β x
        * (starRingEnd ℂ) (KcontourAt h α β x) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [B.Hreal x]
  rw [hsplit, hPident h B, hKvan h B]
  have hD' : DquadForm N α β h
      = -∑ x ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
        (vonMangoldt x : ℂ) ^ 2 / (x : ℂ) * KcontourAt h α β x
          * (starRingEnd ℂ) (KcontourAt h α β x) := by
    have hneg := congrArg (fun z : ℂ => -z) hD
    simpa using hneg
  rw [hD', ← hdiag, hP]
  ring

set_option maxHeartbeats 2400000 in
/-- **Corollary 3.3 on the band-limited class, assembled.**  The quadratic form of `T_N`
vanishes on every band-limited contour element, given the three outstanding analytic
inputs (integrability of the blocks, the P-block Fubini identification, and Theorem 3.2). -/
theorem T_N_quadForm_vanishes_on_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hN0 : 0 < N) (hM : 2 * M < N)
    (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4) (hK0 : 0 ≤ K)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hIntP : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => Pkernel N s z) α β h)
    (hIntD : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => DkernelC N s z) α β h)
    (hIntK : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => Kkernel N s z) α β h)
    (hPident : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadFormKernel (fun s z => Pkernel N s z) α β h = PquadForm N α β h)
    (hKvan : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlock N α β h = 0) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadForm N (fun s z => KN N s z) α β h = 0 :=
  quadForm_vanishes_on_band_of_model (KN N) hN hN0 hM hα hβ hαc hβc hc hCI hC2 hC4 hK0
    hgchi_hol hgrowth hIntP hIntD hIntK hPident hKvan

/-- Corollary 3.3 on the band-limited class, with the P/D inputs discharged.
The P-block and D-block integrability and the P-block Fubini identification are
now theorems (kernelIntegrable_Pkernel_forall, kernelIntegrable_DkernelC_forall,
TquadFormKernel_Pkernel_eq_PquadForm_of_band), so only the K-block integrability
and the K-block vanishing remain as explicit inputs. -/
theorem T_N_quadForm_vanishes_on_band_PDI {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hN0 : 0 < N) (hM : 2 * M < N)
    (hα : 0 < α) (hβ : 0 < β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hc : 1 / 2 < c) (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4) (hK0 : 0 ≤ K)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hIntK : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => Kkernel N s z) α β h)
    (hKvan : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlock N α β h = 0) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadForm N (fun s z => KN N s z) α β h = 0 := by
  have hIntP : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => Pkernel N s z) α β h :=
    kernelIntegrable_Pkernel_forall (N := N) (M := M)
      hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth
  have hIntD : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KernelIntegrable (fun s z => DkernelC N s z) α β h :=
    kernelIntegrable_DkernelC_forall (N := N) (M := M)
      hα hβ hαc hβc hC2
  have hPident : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadFormKernel (fun s z => Pkernel N s z) α β h = PquadForm N α β h :=
    fun h B => TquadFormKernel_Pkernel_eq_PquadForm_of_band (N := N) (M := M)
      B hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth B.lineReal
  exact T_N_quadForm_vanishes_on_band hN hN0 hM hα hβ hαc hβc hc hCI hC2 hC4 hK0
    hgchi_hol hgrowth hIntP hIntD hIntK hPident hKvan

/-- Corollary 3.3 for the analytically continued model on the open Beta
region, with the K-block vanishing as the remaining block input. -/
theorem T_Nc_quadForm_vanishes_on_band {N M : ℕ} [NeZero N]
    {α β c C_I C_h2 C_h4 K Ξ : ℝ} {Ψ : ℝ → ℂ}
    (hN : 1 ≤ N) (hN0 : 0 < N) (hM : 2 * M < N)
    (hα : 0 < α) (hβ : 0 < β) (hα₂ : α < 1 / 2) (hβ₂ : β < 1 / 2)
    (hαc : α ≤ c) (hβc : β ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hC2 : 0 ≤ C_h2) (hC4 : 0 ≤ C_h4) (hK0 : 0 ≤ K)
    (hgchi_hol : ∀ χ : DirichletCharacter ℂ N,
      DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ χ : DirichletCharacter ℂ N, ∀ σ ∈ Set.Icc (min α β) c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    (hKvan : ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      KquadFormBlockC N α β h = 0) :
    ∀ h : ContourFun, BandContour M α β c C_h2 C_h4 K Ξ Ψ h →
      TquadForm N (KNc N) α β h = 0 := by
  have hIntP (h : ContourFun) (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
      KernelIntegrable (Pkernel N) α β h :=
    kernelIntegrable_Pkernel B hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth
  have hIntD (h : ContourFun) (B : BandContour M α β c C_h2 C_h4 K Ξ Ψ h) :
      KernelIntegrable (DkernelC N) α β h :=
    kernelIntegrable_DkernelC B hα hβ hαc hβc hC2
  exact quadForm_vanishes_on_band_of_model (KNc N) hN hN0 hM hα hβ hαc hβc hc hCI hC2 hC4 hK0
    hgchi_hol hgrowth hIntP hIntD (fun _ B => kernelIntegrable_KkernelC B hα hβ hα₂ hβ₂)
    (fun _ B => TquadFormKernel_Pkernel_eq_PquadForm_of_band
      B hN hα hβ hαc hβc hc hCI hC2 hC4 hgchi_hol hgrowth B.lineReal) hKvan

end BandCollapse
