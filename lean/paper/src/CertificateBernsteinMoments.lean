import CertificateWeightChords

/-! # Exact cell moments for the affine secant bounds -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The integral of a polynomial of degree at most four, in the local
unit coordinate of an interpolation cell. -/
private theorem unit_poly_integral (a b c d e : ℝ) :
    (∫ x in (0:ℝ)..1, a+b*x+c*x^2+d*x^3+e*x^4)=a+b/2+c/3+d/4+e/5 := by
  have hadd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      (∫ x in (0:ℝ)..1, f x+g x)=(∫ x in (0:ℝ)..1, f x)+(∫ x in (0:ℝ)..1,g x) :=
    intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)
  rw [hadd (by fun_prop) (by fun_prop),hadd (by fun_prop) (by fun_prop),
    hadd (by fun_prop) (by fun_prop),hadd (by fun_prop) (by fun_prop)]
  rw [intervalIntegral.integral_const_mul b (fun x : ℝ => x),integral_id]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul,
    integral_pow]
  norm_num
  ring

/-- The mean of three interpolated real functions. This covers the
linear weight times a squared affine function and both model factors. -/
theorem unit_three_affine_moment (l r a b c d : ℝ) :
    (∫ t in (0:ℝ)..1, ((1-t)*l+t*r)*((1-t)*a+t*b)*((1-t)*c+t*d)) =
    (l*((a+b)*(c+d)+2*a*c)+r*((a+b)*(c+d)+2*b*d))/12 := by
  let A := l*a*c
  let B := (r-l)*a*c+l*(b-a)*c+l*a*(d-c)
  let C := (r-l)*(b-a)*c+(r-l)*a*(d-c)+l*(b-a)*(d-c)
  let D := (r-l)*(b-a)*(d-c)
  calc
    _ = ∫ t in (0:ℝ)..1, A+B*t+C*t^2+D*t^3+0*t^4 := by
      apply intervalIntegral.integral_congr
      intro t _; dsimp [A,B,C,D]; ring
    _ = _ := by rw [unit_poly_integral]; dsimp [A,B,C,D]; ring

/-- The mean of a linear weight times the cube of the physical coordinate.
It is used for the derivative energy of the upper window. -/
theorem unit_affine_cubic_moment (l r a b : ℝ) :
    (∫ t in (0:ℝ)..1, ((1-t)*l+t*r)*((1-t)*a+t*b)^3) =
    (l*(4*a^3+3*a^2*b+2*a*b^2+b^3)+r*(a^3+2*a^2*b+3*a*b^2+4*b^3))/20 := by
  let h := b-a
  let A := l*a^3
  let B := (r-l)*a^3+3*l*a^2*h
  let C := 3*(r-l)*a^2*h+3*l*a*h^2
  let D := 3*(r-l)*a*h^2+l*h^3
  let E := (r-l)*h^3
  calc
    _ = ∫ t in (0:ℝ)..1, A+B*t+C*t^2+D*t^3+E*t^4 := by
      apply intervalIntegral.integral_congr
      intro t _; dsimp [A,B,C,D,E,h]; ring
    _ = _ := by rw [unit_poly_integral]; dsimp [A,B,C,D,E,h]; ring

end BandCollapse
