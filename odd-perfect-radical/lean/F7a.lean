import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The algebra for the F7a polynomial certificate.
The coefficient and region checks are done separately by check_f7a.py. -/

namespace OddPerfect.F7a

theorem core {z p L A H u v : ℤ}
    (h₁ : L*p^2 = 1+z+z^2+z^3+z^4+z^5+z^6)
    (h₂ : L*(p^2+p+A+1) = H*z*(u*v)^2) :
    z*(H*(u*v)^2-(1+z+z^2+z^3+z^4+z^5)) = L*p+(A+1)*L+1 := by
  linear_combination h₁ - h₂

theorem product {z p L A H d u v B J q : ℤ}
    (h₁ : H=A*L*d) (h₂ : A*q=p^2+p+1) (h₃ : q+1=d*z*u^2*v^2)
    (h₄ : B*z=u^2+u+1) (h₅ : J*z^2=v^2+v+1) :
    H*B*J*z^4*q*u^2*v^2 =
    L*(p^2+p+1)*(q+1)*(u^2+u+1)*(v^2+v+1) := by
  rw [h₁, ← h₂, h₃, ← h₄, ← h₅]
  ring

theorem input_square {z p L T w : ℤ}
    (h₁ : L*p^2 = 1+z+z^2+z^3+z^4+z^5+z^6)
    (h₂ : z*w = L*p+T) :
    T^2-L = z*(w^2*z-2*w*L*p+L*(1+z+z^2+z^3+z^4+z^5)) := by
  linear_combination L*h₁ - (T+z*w-L*p)*h₂

theorem norm_div {U k z B m : ℤ} (h₁ : U^2+3=4*B*z) (h₂ : B+k*U=m*z) :
    B^2+3*k^2=z*(m*(B-k*U)+4*k^2*B) := by
  linear_combination k^2*h₁ + (B-k*U)*h₂

theorem signed_inputs {z Y V J t : ℝ} (ht : t^2=1)
    (h₁ : V=2*t*z*Y) (h₂ : V^2+3=4*J*z^2) :
    4*J*z^2=4*z^2*Y^2+3 := by
  rw [h₁] at h₂
  linear_combination 4*z^2*Y^2*ht - h₂

theorem denominator {z X Y u v H w : ℝ}
    (hu : z*X=u+1/2) (hv : z*Y=v+1/2)
    (hw : H*(u*v)^2=1+z+z^2+z^3+z^4+z^5+w) :
    H*(2*z*X-1)^2*(2*z*Y-1)^2=16*(1+z+z^2+z^3+z^4+z^5+w) := by
  rw [mul_assoc 2 z X, mul_assoc 2 z Y, hu, hv, ← hw]
  ring

theorem impossible {D : ℝ} {p : ℤ} {m : ℕ}
    (hmin : 1 ≤ |(p : ℝ)|) (hpos : 1/2 < D^m)
    (hsmall : |D^m * (p : ℝ)| < 1/2) : False := by
  rw [abs_mul, abs_of_pos (show 0 < D^m by linarith)] at hsmall
  nlinarith

#print axioms OddPerfect.F7a.core
#print axioms OddPerfect.F7a.product
#print axioms OddPerfect.F7a.input_square
#print axioms OddPerfect.F7a.norm_div
#print axioms OddPerfect.F7a.signed_inputs
#print axioms OddPerfect.F7a.denominator
#print axioms OddPerfect.F7a.impossible

end OddPerfect.F7a
