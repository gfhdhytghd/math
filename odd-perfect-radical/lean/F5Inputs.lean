import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Selected exact identities for F5, t=1, j=0 or 1. -/

namespace OddPerfect.F5Inputs

theorem inputCopy (x W L : ℤ) :
    (W*x+1)^2-L*x = W^2*(x^2+x+1)-((W^2-2*W+L)*x+W^2-1) := by
  ring

theorem inputNorm (x G E : ℤ) :
    E^2-E*G+G^2 =
      (G*x+E)*(E-G-G*x)+G^2*(x^2+x+1) := by
  ring

theorem normGap (E G : ℤ) (hg : 0<G) (he : G<E) :
    0<E^2-E*G+G^2 ∧ E^2-E*G+G^2<E^2 := by
  constructor
  · nlinarith [sq_nonneg (E-G)]
  · nlinarith

theorem largeSingle (v k r : ℤ) :
    let I := r-k^2*(v+2)
    I^2+3*k^2*I+3*k^4 =
      k^4*(v^2+v+1)+r*(r-k^2*(2*v+1)) := by
  dsimp
  ring

theorem smallSingle (u k r : ℤ) :
    let I := r-k*(u+1)
    I^2+k*I+k^2 =
      k^2*(u^2+u+1)+r*(r-k*(2*u+1)) := by
  dsimp
  ring

theorem quadraticTail (r : ℤ) :
    1-(1+r)^2*(1-2*r+3*r^2) = -r^3*(4+3*r) := by
  ring

theorem oddRemainder (H k z d B : ℤ)
    (hh : H%2=0) (hz : z%2=1) (hb : B%2=1) :
    k^4*H-k^2*(z+1)+2*k*d-3*B ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, H=2*a := ⟨H/2, by omega⟩
  obtain ⟨b,hb'⟩ : ∃ b, B=2*b+1 := ⟨B/2, by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, z+1=2*c := ⟨z/2+1, by omega⟩
  rw [ha,hb',hc]
  have h : k^4*(2*a)-k^2*(2*c)+2*k*d-3*(2*b+1) =
           2*(k^4*a-k^2*c+k*d-3*b-2)+1 := by ring
  omega

theorem secondInteger (H m B z t U R a k : ℤ) :
    z^2*(m^2*H*B-t*m*(U+2)+t*a)
      - ((m*z-B)*R*z-t*(2*B+3*k)*z+H*B^3) =
    (m*z-B)*(m*H*B*z-t*(U+2)*z-R*z+H*B^2)
      +t*z*(a*z-B*U+3*k) := by
  ring

#print axioms OddPerfect.F5Inputs.inputCopy
#print axioms OddPerfect.F5Inputs.inputNorm
#print axioms OddPerfect.F5Inputs.normGap
#print axioms OddPerfect.F5Inputs.largeSingle
#print axioms OddPerfect.F5Inputs.smallSingle
#print axioms OddPerfect.F5Inputs.quadraticTail
#print axioms OddPerfect.F5Inputs.oddRemainder
#print axioms OddPerfect.F5Inputs.secondInteger

end OddPerfect.F5Inputs
