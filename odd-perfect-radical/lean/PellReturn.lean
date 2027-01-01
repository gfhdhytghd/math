import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local identities for the two shortest paths to the maximal square base. -/
namespace OddPerfect.PellReturn

theorem s_relation (F p s J t : ℤ)
    (hF : F = 2*t*s+t+J-t^2*p) (hp : p*F = s^2+s+1) :
    (F-J-t^2*p)^2+t^2*(3-4*J*p) = 0 := by
  linear_combination (F-J+t^2*p+t*(2*s+1))*hF - 4*t^2*hp

theorem w_relation (F w s C : ℤ)
    (hs : 4*s = 4*w+2+C-F) (hw : s*F = w^2+w+1) :
    F^2-(4*w+2+C)*F+4*(w^2+w+1) = 0 := by
  linear_combination F*hs - 4*hw

theorem reduce_w (F w C : ℤ) :
    3*(F^2-(4*w+2+C)*F+4*(w^2+w+1)) =
    3*F^2-3*(C+2)*F+16+12*w*(1-F)+4*(3*w^2-1) := by ring

theorem quadratic_norm (z a b c : ℤ) :
    (a*z+b)*(a*(-1-z)+b)+a^2*(z^2+z+c) = b^2-a*b+c*a^2 := by ring

theorem linear_at_ell (w T d : ℤ) :
    3*d^2*w+4*d^2+d+1 =
    3*d^2*(w^2+w+1)+d^2*(T^2+T+1-3*w^2)-(d*T-1)*(d*T+1+d) := by ring

theorem norm_at_ell (w d : ℤ) :
    13*d^4+5*d^3+6*d^2+2*d+1 =
    (3*d^2*w+4*d^2+d+1)*(3*d^2*(-1-w)+4*d^2+d+1)+9*d^4*(w^2+w+1) := by ring

#print axioms s_relation
#print axioms w_relation
#print axioms reduce_w
#print axioms quadratic_norm
#print axioms linear_at_ell
#print axioms norm_at_ell
end OddPerfect.PellReturn
