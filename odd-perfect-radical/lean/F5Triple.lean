import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact identities for the last F5 t=1 case and the denominator descent. -/

namespace OddPerfect.F5Triple

theorem firstLift (y J z H w : ℤ)
    (hy : y^2+y+1=J*z^3) (hh : H*y=z^3+z^2+z+1+w) :
    (J*H-(y+1))*y=J*(z^2+z+1+w)+1 := by
  linear_combination J*hh-hy

theorem squareLift (z T w L C X : ℤ) (hz : z ≠ 0)
    (hc : z*C=T^2-L) (hw : z*w=X+T)
    (hx : X^2=L*(z^4+z^3+z^2+z+1)) :
    z*(w^2-L*(z^2+z+1))=2*T*w-C+L := by
  apply mul_left_cancel₀ hz
  linear_combination (z*w-T+X)*hw+hc+hx

theorem secondLift (z I J L w y : ℤ)
    (hi : I*y=J*(z^2+z+1+w)+1) (hy : y^2+y+1=J*z^3) :
    ((z-1)*I^2-(2*y+1)*I+J*(z^2+z+1-L))*y^2 =
      (J*(w+L)+1)*y + J^2*((z-1)*(w^2-L*(z^2+z+1))-(z^2+z+1)-2*w-L)
        + J*(z^2+z-1+L+2*z*w)+z+1 := by
  linear_combination ((z-1)*(I*y+J*(z^2+z+1+w)+1)-(2*y+1)*y)*hi
    - (J*L+2*J*w+J*z^2+J*z+J+2)*hy

theorem modSix (z I J L y : ℤ) (hz : z%6=1) (hi : I%6=2)
    (hj : J%6=1) (hl : L%6=5) (hy : y%6=5) :
    ((z-1)*I^2-(2*y+1)*I+J*(z^2+z+1-L))%6=0 := by
  rw [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.sub_emod z 1, hz,
      Int.mul_emod (2*y+1), hi, Int.add_emod (2*y), Int.mul_emod 2 y, hy,
      Int.mul_emod J, hj, Int.sub_emod (z^2+z+1), hl, Int.add_emod (z^2+z),
      Int.add_emod (z^2), hz, sq z, Int.mul_emod z z, hz, sq I, Int.mul_emod I I, hi]
  decide

theorem singleNorm (v x I : ℤ) :
    (x*I-v)^2+(x*I-v)*I+I^2 =
       (x^2+x+1)*I^2+v*(v-(2*x+1)*I) := by
  ring

theorem mixedRoots (r x t k B F s : ℤ) (hr : r ≠ 0)
    (hx : x^2+x+1=B*r^2) (ht : t^2+t+1=F*r)
    (hs : s^2=1) (hk : s*(2*x+1)=2*t+1+2*k*r) :
    (B-k^2)*r=F+k*(2*t+1) := by
  apply mul_left_cancel₀ (show 4*r ≠ 0 by omega)
  linear_combination -4*hx+4*ht+(s*(2*x+1)+2*t+1+2*k*r)*hk-(2*x+1)^2*hs

theorem mixedNorm (r t m k F : ℤ)
    (ht : t^2+t+1=F*r) (hm : m*r=F+k*(2*t+1)) :
    F^2+3*k^2=r*(m*(F-k*(2*t+1))+4*k^2*F) := by
  linear_combination 4*k^2*ht-(F-k*(2*t+1))*hm

theorem projection (u l j b : ℝ)
    (hu : 128*u<121*b-45*j+640) (hl : j+l>b+5) (hb : 230 ≤ b) :
    128*u<78*b+45*l := by linarith

#print axioms OddPerfect.F5Triple.firstLift
#print axioms OddPerfect.F5Triple.squareLift
#print axioms OddPerfect.F5Triple.secondLift
#print axioms OddPerfect.F5Triple.modSix
#print axioms OddPerfect.F5Triple.singleNorm
#print axioms OddPerfect.F5Triple.mixedRoots
#print axioms OddPerfect.F5Triple.mixedNorm
#print axioms OddPerfect.F5Triple.projection

end OddPerfect.F5Triple
