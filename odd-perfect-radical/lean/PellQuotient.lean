import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra for the second order divisibility and the small quotient.
The variable D here denotes the integer called d in the note. -/
namespace OddPerfect.PellQuotient

theorem first_cancel (x C s t J r L a e μ D : ℤ)
    (hs : x^2+x+1 = C*s)
    (ha : a = t^2+t+J) (he : e = C*a+2*t)
    (hm : x*μ = C*e*r+t*(C^2+C+1-L*C^2*t^2)-e)
    (hd : μ = t*(x+1)+C*D) (hc : C ≠ 0) :
    x*D = t*(2*r-s)-t^2-J+C*(a*r+t-L*t^3) := by
  apply mul_left_cancel₀ hc
  linear_combination hm - x*hd - t*hs + (C*r-1)*he - C*ha

theorem expand_M (x C s t J e μ D M : ℤ)
    (hs : x^2+x+1 = C*s) (hm : M = t*μ^2-C*J*e^2)
    (hd : μ = t*(x+1)+C*D) :
    M = t^3*x+C*(t^3*s+2*t^2*(x+1)*D+C*t*D^2-J*e^2) := by
  rw [hm, hd]
  linear_combination t^3*hs

theorem small_quotient (x C s t J r L a e μ D M V K b : ℤ)
    (he : e = C*a+2*t) (hd : μ = t*(x+1)+C*D)
    (hx : x*D = t*(2*r-s)-t^2-J+C*(a*r+t-L*t^3))
    (hv : V = 1-x+C*(x+4*r-s)+12*C^2*t^4*K^2)
    (hb : b = t^3*s+2*t^2*(x+1)*D+C*t*D^2-J*e^2)
    (hm : M = t^3*x+C*b) :
    8*t^2*μ+4*t^3*(V-3-2*C*t)-3*C^2*t^3-4*(1+C)*M-24*C*J*t^2 =
    C^2*(4*(-2*t^2*(a*r+t-L*t^3)+12*t^7*K^2-t*D^2+J*(4*t*a+C*a^2)-b)-3*t^3) := by
  rw [hd, hv, hm, hb, he]
  linear_combination -8*C*t^2*hx

theorem cancel_main (t J a C n M μ V e γ δ η z : ℚ)
    (hn : C^2*n = 8*t^2*μ+4*t^3*(V-3-2*C*t)-3*C^2*t^3-4*(1+C)*M-24*C*J*t^2)
    (hm : μ = e*γ+δ) (he : e = C*a+2*t)
    (hv : V = 3-C+2*C*t+6*γ^2+3*C^2/4+4*(C-1)*γ+C*z/6+η)
    (hg : t*γ^2 = C*J) :
    C^2*n = 8*t^2*C*(a+2*t)*γ+C*t^3*(2*z/3-4)-4*(1+C)*M+8*t^2*δ+4*t^3*η := by
  rw [hn, hm, hv, he]
  linear_combination 24*t^2*hg

#print axioms first_cancel
#print axioms expand_M
#print axioms small_quotient
#print axioms cancel_main
end OddPerfect.PellQuotient
