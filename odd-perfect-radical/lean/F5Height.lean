import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Divisibility identities for the F5 height certificate. -/

namespace OddPerfect.F5Height

theorem firstLift {L p z a q : ℤ}
    (hp : L*p^2=z^4+z^3+z^2+z+1) (hq : p^2+p+1=a*q) :
    L*p+(a+1)*L+1=L*a*(q+1)-z*(z^3+z^2+z+1) := by
  linear_combination L*hq-hp

theorem secondLift {w T L p z : ℤ}
    (hp : L*p^2=z^4+z^3+z^2+z+1) (hw : z*w=L*p+T) :
    T^2-L=z*(w^2*z-2*w*L*p+L*(z^3+z^2+z+1)) := by
  linear_combination L*hp-(T+z*w-L*p)*hw

theorem thirdLift {w T L p z C : ℤ}
    (hp : L*p^2=z^4+z^3+z^2+z+1) (hw : z*w=L*p+T)
    (hc : T^2-L=z*C) (hn : z ≠ 0) :
    z*(w^2-L*(z^2+z+1))=2*T*w-C+L := by
  have hz : z*(z*(w^2-L*(z^2+z+1))-(2*T*w-C+L))=0 := by
    linear_combination L*hp + (z*w-T+L*p)*hw - hc
  have h := (mul_eq_zero.mp hz).resolve_left hn
  linarith

theorem quotientW {w p L z C a : ℤ}
    (hw : z*w=L*p+a*L+1) (hc : z*C=(a*L+1)^2-L) :
    z*(w-C)=L*(p-a^2*L-a+1) := by
  linear_combination hw-hc

theorem quotientV {w L z C W : ℤ} (hw : w-C=L*W) :
    w^2-L*(z^2+z+1)-C^2=L*(2*C*W+L*W^2-(z^2+z+1)) := by
  linear_combination (w+C+L*W)*hw

theorem reciprocal (C z : ℤ) :
    z^4*(C^4+C^3+C^2+C+1)-(z^4+z^3+z^2+z+1) =
      (z*C-1)*(z^3+z^2*(z*C+1)+z*((z*C)^2+z*C+1)+
        ((z*C)^3+(z*C)^2+z*C+1)) := by
  ring

theorem noSmallInteger (x : ℤ) (h : x%2 ≠ 0 ∨ x%3 ≠ 0)
    (h₁ : -1 < x) (h₂ : x < 1) : False := by
  omega

#print axioms OddPerfect.F5Height.firstLift
#print axioms OddPerfect.F5Height.secondLift
#print axioms OddPerfect.F5Height.thirdLift
#print axioms OddPerfect.F5Height.quotientW
#print axioms OddPerfect.F5Height.quotientV
#print axioms OddPerfect.F5Height.reciprocal
#print axioms OddPerfect.F5Height.noSmallInteger

end OddPerfect.F5Height
