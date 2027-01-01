import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integer equalities and strict gaps in the mixed F5 argument. -/

namespace OddPerfect.F5Pair

theorem quotient {p L z w E A : ℤ}
    (hp : L*p^2=z^4+z^3+z^2+z+1) (ha : p^2+p+1=A*(z*E-1))
    (hw : L*p+(A+1)*L+1=z*w) (hz : z ≠ 0) :
    A*L*E=z^3+z^2+z+1+w := by
  have h : z*(A*L*E-(z^3+z^2+z+1+w))=0 := by
    linear_combination hp-L*ha+hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz)

theorem signedLift {U V B J k z : ℤ}
    (hu : U^2=4*B*z-3) (hv : V^2=4*J*z^2-3)
    (hk : V=U+2*k*z) (hz : z ≠ 0) :
    B+k*U=(J-k^2)*z := by
  have h : z*(B+k*U-(J-k^2)*z)*4=0 := by
    linear_combination hv-hu-(V+U+2*k*z)*hk
  have h' : z*(B+k*U-(J-k^2)*z)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hz)

theorem squareSum {U B m k z : ℤ} (hu : U^2=4*B*z-3)
    (hk : B+k*U=m*z) : z ∣ B^2+3*k^2 := by
  refine ⟨m*(B-k*U)+4*B*k^2, ?_⟩
  linear_combination (B-k*U)*hk + k^2*hu

theorem positiveSquareSum {B k : ℤ} (hb : B>0) : 0<B^2+3*k^2 := by
  nlinarith [sq_nonneg k]

theorem supplierSplit {r u v : ℤ}
    (hu : r ∣ u^2+u+1) (hv : r ∣ v^2+v+1) :
    r ∣ (u-v)*(u+v+1) := by
  rw [show (u-v)*(u+v+1)=(u^2+u+1)-(v^2+v+1) by ring]
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  exact ⟨i-j, by rw [hi, hj, mul_sub]⟩

theorem oneDenominator (r n : ℤ) (hl : 0<n-r-1) (hu : n-r-1<1) : False := by
  omega

theorem twoCopies {n J r : ℤ} (hj : 0<J) (hd : 2*J ∣ n)
    (hn : r<n) (hu : 1000*n<1001*r) :
    199*J<100*r := by
  obtain ⟨k,h⟩ := hd
  have hk : 0<k := by
    by_contra! hk
    nlinarith
  have h1 : 1≤k := by omega
  have h2 : 2*J≤n := by nlinarith
  omega

#print axioms OddPerfect.F5Pair.quotient
#print axioms OddPerfect.F5Pair.signedLift
#print axioms OddPerfect.F5Pair.squareSum
#print axioms OddPerfect.F5Pair.positiveSquareSum
#print axioms OddPerfect.F5Pair.supplierSplit
#print axioms OddPerfect.F5Pair.oneDenominator
#print axioms OddPerfect.F5Pair.twoCopies

end OddPerfect.F5Pair
