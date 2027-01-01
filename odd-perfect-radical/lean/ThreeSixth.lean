import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identities and local height comparisons for three-sixth.
No assertion here about the geometric inputs or a complete odd perfect number proof. -/
namespace OddPerfect.ThreeSixth

section Algebra
variable {K : Type*} [CommRing K]

theorem positive_sign (P S m dm : K) :
    dm*P+m*(2*S+1-5*P)+(5*S-2*P-1) =
      (5+2*m)*(m*P+S)+P*(dm-2*(m^2+5*m+1))-(1-m) := by ring

theorem negative_sign (P S m dm : K) :
    dm*P+m*(2*S+1-5*P)-(5*S-2*P-1) =
      (5-2*m)*(m*P-S-1)+P*(dm+2*(m^2-5*m+1))-(m-6) := by ring

theorem derivative_factor {F H n T F' : K}
    (h : (H-1)*F = T-1) (hd : H*(H-1)*F'+H*F = n*T) :
    H*(H-1)*F' = ((n-1)*H-n)*F+n := by
  linear_combination hd - n*h

theorem no_denominator {P H n y Z Z' m' : K}
    (hf : H*(H-1)*(P*m'*Z+y*Z') = ((n-1)*H-n)*(y*Z)+n) :
    P*H*(H-1)*Z*m'-n = y*(((n-1)*H-n)*Z-H*(H-1)*Z') := by
  linear_combination hf

theorem two_expressions {P y D E c d b n A M : K}
    (hd : y*D = c*y+P*(M+d)-b) (he : y*E = P*A-n) :
    P*(n*(M+d)-b*A) = y*(n*(D-c)-b*E) := by
  linear_combination -n*hd + b*he

theorem nonzero_norm {y a b : K}
    (hf : y^2+y+1 = 0) (hr : y*a+b = 0) :
    b^2-b*a+a^2 = 0 := by
  linear_combination a^2*hf+(b-a-y*a)*hr

theorem opposite_terms (x y d : K) :
    d^2*(x+y)^2-(d*(x-y))^2 = 4*d^2*x*y := by ring

end Algebra

theorem positivity {x y : ℝ} (hx : 0 < x) :
    0 < x^2-x*y+y^2 := by
  have h : 0 < x^2 := by exact sq_pos_of_pos hx
  linarith [sq_nonneg (x-2*y)]

theorem growth {e r w z : ℝ} (he : 4 ≤ e) (hr : 0 < r)
    (hz : 0 ≤ z) (h : z = e*r-1-w) (hu : (e+2)*r ≤ 2) :
    2*r < 1 ∧ r-1 < 0 ∧ r+w-1 < 0 ∧ w+2*r+z-1 ≤ 0 := by
  have h' : 0 ≤ (e-4)*r := mul_nonneg (sub_nonneg.mpr he) hr.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem order_at_infinity {e h j : ℝ} (hh : 0 < h) (hj : j ≤ e*h) :
    j+2*h+(e*h-j)+(j-h)-j = (e+1)*h ∧ j < (e+1)*h := by
  constructor
  · ring
  · linarith

theorem remaining {e r : ℝ} (he : e = 4 ∨ e = 6)
    (hu : (e-2)*r ≤ 1) (hl : 2 < (e+2)*r) :
    e = 4 ∧ 1/3 < r ∧ r ≤ 1/2 := by
  rcases he with rfl | rfl
  · exact ⟨rfl, by linarith, by linarith⟩
  · linarith

#print axioms positive_sign
#print axioms negative_sign
#print axioms derivative_factor
#print axioms no_denominator
#print axioms two_expressions
#print axioms nonzero_norm
#print axioms opposite_terms
#print axioms positivity
#print axioms growth
#print axioms order_at_infinity
#print axioms remaining
end OddPerfect.ThreeSixth
