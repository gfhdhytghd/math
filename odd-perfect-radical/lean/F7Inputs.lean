import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Selected identities used to finish the F7 allocations with t=1. -/

namespace OddPerfect.F7Inputs

theorem liftZ (X T C z w L : ℤ) (hz : z ≠ 0)
    (hX : X^2=L*(z^6+z^5+z^4+z^3+z^2+z+1))
    (hw : z*w=X+T) (hc : z*C=T^2-L) :
    z*(w^2-L*(z^4+z^3+z^2+z+1))=2*T*w-C+L := by
  apply mul_left_cancel₀ hz
  linear_combination (z*w-T+X)*hw+hc+hX

theorem tripleProduct (C L y z J w : ℤ)
    (hf : y^2+y+1=J*z^3)
    (hq : C*L*y^2=z^5+z^4+z^3+z^2+z+1+w) :
    C*L*J*z^3*y^2=(z^5+z^4+z^3+z^2+z+1+w)*(y^2+y+1) := by
  linear_combination -C*L*y^2*hf+(y^2+y+1)*hq

theorem tripleScale (C L I P z J : ℤ)
    (hp : P=J*I^2-z) (hi : I=C*L*J-(z^2+z+1)) :
    C*L*(z+P)=I^2*(z^2+z+1+I) := by
  linear_combination C*L*hp-I^2*hi

theorem tripleResidues (P I z U : ℤ) (hp : P%6=0) (hi : I%3=2)
    (hz : z%3=1) (hu : U%3=2) :
    let T := 4*I*U-8*z^2-4*P*z+P^2
    T%4=0 ∧ T%3=2 := by
  dsimp
  obtain ⟨a,ha⟩ : ∃ a, P=6*a := ⟨P/6,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, I=3*b-1 := ⟨I/3+1,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, z=3*c+1 := ⟨z/3,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, U=3*d-1 := ⟨U/3+1,by omega⟩
  have h : 4*I*U-8*z^2-4*P*z+P^2 =
      12*(3*b*d-b-d-6*c^2-4*c-6*a*c-2*a+3*a^2)-4 := by
    rw [ha,hb,hc,hd]; ring
  omega

theorem tripleGap (C T P : ℤ) (hc : C%3=2) (ht : T%3=2)
    (h4 : T%4=0) (hp : P%6=0) :
    C*T-2*P-8 ≤ -4 ∨ 4 ≤ C*T-2*P-8 := by
  have h : C*T%3=1 := by rw [Int.mul_emod,hc,ht]; decide
  have g : C*T%4=0 := by rw [Int.mul_emod,h4]; simp
  omega

theorem norm (w k B U m : ℤ)
    (hu : U^2=4*B*w-3) (hm : m*w=B+k*U) :
    B^2+3*k^2=w*(m*(B-k*U)+4*k^2*B) := by
  linear_combination k^2*hu-(B-k*U)*hm

theorem liftedNorm (z B k U m J h : ℤ)
    (hu : U^2=4*B*z-3) (hm : m*z=B+k*U) (hj : m=J*h-k^2) :
    (m*z+B)^2-3*m=(4*B*z-3)*J*h := by
  linear_combination (m*z-B+k*U)*hm + k^2*hu + (4*B*z-3)*hj

theorem mixedQuotient (z B m J n : ℤ) (hz : z ≠ 0)
    (hv : (m*z+B)^2-3*m=(4*B*z-3)*J*z) (hn : n*z=B^2-3*m) :
    n+2*B*m+3*J=z*(4*B*J-m^2) := by
  apply mul_left_cancel₀ hz
  linear_combination hv+hn

theorem smallRoot (z B k U m : ℤ)
    (hu : U^2=4*B*z-3) (hm : m*z=B+k*U) :
    B*U-3*k=z*(m*U-4*B*k) := by
  linear_combination -k*hu-U*hm

#print axioms OddPerfect.F7Inputs.liftZ
#print axioms OddPerfect.F7Inputs.tripleProduct
#print axioms OddPerfect.F7Inputs.tripleScale
#print axioms OddPerfect.F7Inputs.tripleResidues
#print axioms OddPerfect.F7Inputs.tripleGap
#print axioms OddPerfect.F7Inputs.norm
#print axioms OddPerfect.F7Inputs.liftedNorm
#print axioms OddPerfect.F7Inputs.mixedQuotient
#print axioms OddPerfect.F7Inputs.smallRoot

end OddPerfect.F7Inputs
