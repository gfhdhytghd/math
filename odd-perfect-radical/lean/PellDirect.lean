import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial checks for the marked Pell case

The equalities after substitution are in ℤ.  The last two identities are
polynomial certificates for substitutions valid also modulo powers of y.
-/
namespace OddPerfect.PellDirect

def f (x : ℤ) := x*x + x + 1

theorem half_square (T w b : ℤ) (hf : f T = 3*w^2) (hb : 2*T+1 = 3*b) :
    (2*w-1)*(2*w+1) = 3*b^2 := by
  unfold f at hf
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
  linear_combination (2*T+1+3*b)*hb - 4*hf

theorem transforms (x C s w : ℤ) (hc : C*s = f x) (hw : w = 2*s+x) :
    (4*x+C+2)^2-4*C*(2*w-1) = C^2+8*C-12 ∧
    (4*x+C+2)^2-4*C*(2*w+1) = C^2-12 := by
  unfold f at hc
  constructor <;> linear_combination -16*hc - 8*C*hw

theorem substitute (p s J t : ℤ) :
    f (s-t*p) - J*p = f s + p*(t^2*p-J-t*(2*s+1)) := by
  unfold f
  ring

theorem s_elimination (t J L z : ℤ) :
    (J+t*z)^2 + t^2*(J+t*z) + t^4*L =
      J^2+(J-3)*t^2+L*t^4+t*(2*J+t^2)*z+t^2*(z^2+3) := by ring

theorem inverse_test (t J L : ℤ) :
    (J^2+(J-3)*t^2+L*t^4) - J*((4*L-1)*J+6) =
      (t^2+2*J)*(J-3+L*(t^2-2*J)) := by ring

theorem w_elimination (s x z : ℤ) (hz : z = 4*s+2*x+1) :
    16*f s = 2*(5-2*x+2*x^2+(1-2*x)*z) + (z^2+3) := by
  rw [hz]
  unfold f
  ring

theorem resultant (p D E L : ℤ) :
    E^2+E*D+L*D^2 = D^2*(p^2+p+L)+(E-p*D)*(E+p*D+D) := by ring

#print axioms half_square
#print axioms transforms
#print axioms substitute
#print axioms s_elimination
#print axioms inverse_test
#print axioms w_elimination
#print axioms resultant
end OddPerfect.PellDirect
