import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local identities in the single double-share exclusion. -/

namespace OddPerfect.F5DoubleEnd

theorem liftY {J z y H w : ℤ} (hy : y^2+y+1=J*z^2)
    (hh : H*y=z^3+z^2+z+1+w) :
    (J*H-(z+1)*(y+1))*y=J*w+(J+1)*(z+1) := by
  linear_combination J*hh-(z+1)*hy

theorem norm (E J L : ℤ) :
    J*(J*(E^2-4*(J+1)^2*L)-2*E)+1 =
       (J*E-1)^2-4*J^2*(J+1)^2*L := by
  ring

theorem mixedCongruence {a V W P F h k d e : ℤ}
    (hv : a=h*V+d) (hw : a=k*W+e) (hf : d^2+d+1=F*V)
    (hp : a^2+a+1=P*V*W) (hV : V ≠ 0) :
    P*(d-e)-(k*F+h*k*(2*d+1))=V*(k*h^2-P*h) := by
  have h1 : V*(P*W-F-h*(2*d+1)-h^2*V)=0 := by
    linear_combination hf-hp+(a+h*V+d+1)*hv
  have h2 := (mul_eq_zero.mp h1).resolve_left hV
  linear_combination k*h2+P*hw-P*hv

theorem abundance (V F x : ℤ) (hf : x^2+x+1=F*V) :
    (x^2+x+1)*(V^4+V^3+V^2+V+1)=
        V^4*(x^2+x+1+F)+V*F*(V^2+V+1) := by
  linear_combination (V^3+V^2+V+1)*hf

theorem reflected (x n : ℤ) :
    n^2+n+1-(x^2+x+1)=(n+x+1)*(n-x) := by
  ring

theorem lastInteger (x t n A B E : ℤ)
    (he : n*x*t^2=x^2*t+A*t^2+x*t+x^2*B+E) :
    x*t*(n*(n*t-x-1)-A-n^2*B) =
      (A*t-n*B*x)*(n*t-x)+n*E := by
  linear_combination n*he

theorem lastResidue (x t F G n : ℤ)
    (hx : x%3=2) (ht : t%3=2) (hf : F%3=1) (hg : G%3=1) :
    (n*(n*t-x-1)-(1+F)-n^2*(1+G))%3=1 := by
  obtain ⟨a,ha⟩ : ∃ a, x=3*a-1 := ⟨x/3+1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, t=3*b-1 := ⟨t/3+1,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, F=3*c+1 := ⟨F/3,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, G=3*d+1 := ⟨G/3,by omega⟩
  have h : n*(n*t-x-1)-(1+F)-n^2*(1+G) =
      1+3*(n^2*(b-d-1)-n*a-c-1) := by rw [ha,hb,hc,hd]; ring
  omega

#print axioms OddPerfect.F5DoubleEnd.liftY
#print axioms OddPerfect.F5DoubleEnd.norm
#print axioms OddPerfect.F5DoubleEnd.mixedCongruence
#print axioms OddPerfect.F5DoubleEnd.abundance
#print axioms OddPerfect.F5DoubleEnd.reflected
#print axioms OddPerfect.F5DoubleEnd.lastInteger
#print axioms OddPerfect.F5DoubleEnd.lastResidue

end OddPerfect.F5DoubleEnd
