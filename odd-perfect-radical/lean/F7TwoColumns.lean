import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra and final integer gaps used in f7-two-columns.md. -/

namespace OddPerfect.F7TwoColumns

theorem liftedIdentity {m z B k U : ℤ}
    (hU : U^2+3=4*B*z) (hm : m*z=B+k*U) :
    (m*z+B)^2-3*m=(4*B*z-3)*(k^2+m) := by
  linear_combination k^2*hU + (m*z-B+k*U)*hm

theorem reducedSquare (m z R C : ℤ) :
    (m*z+R*C)^2-3*m = m*(m*z^2+2*R*C*z-3)+R^2*C^2 := by
  ring

theorem multiplyLift (b n R C z : ℤ) :
    b*((3*b+n*R)*z^2+2*R*C*z-3)
      = R*(n+3*b+2*C*b*z+n*R)+(3*b+n*R)*(b*z^2-1-R) := by
  ring

theorem eliminateRoot (b n C z : ℤ) :
    (n+3*b)^2-4*C^2*b =
      (n+3*b+2*C*b*z)*(n+3*b-2*C*b*z)+4*C^2*b*(b*z^2-1) := by
  ring

theorem normEstimate {R A B : ℤ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : A < R) (h₂ : B < R) (h : R ∣ A-B) : A=B := by
  obtain ⟨k,hk⟩ := h
  by_cases hk0 : k=0
  · rw [hk0] at hk
    omega
  rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with hn | hp <;> nlinarith

theorem separateSupply {y S F : ℤ} (hy : y^2+y+1=F*S) :
    F*S*(y+1)-(y+2)*y^2=2*y+1 := by
  linear_combination (y+1)*(-hy)

theorem singleRemainder (T y F : ℤ) :
    let w := F*T-y-2
    w^2+3*w+3 = y^2+y+1 + F*T*(F*T-2*y-1) := by
  dsimp
  ring

theorem singleGap (w F : ℤ) (hw : 0 < w)
    (hf : 100*w^2 < F) (hd : F ∣ w^2+3*w+3) : False := by
  have h : F ≤ w^2+3*w+3 := Int.le_of_dvd (by nlinarith) hd
  nlinarith

theorem doubleGap (n F : ℤ) (h : -1 < n^2-F ∧ n^2-F < 1)
    (hf : ∀ t : ℤ, t^2 ≠ F) : False := by
  apply hf n
  omega

#print axioms OddPerfect.F7TwoColumns.liftedIdentity
#print axioms OddPerfect.F7TwoColumns.reducedSquare
#print axioms OddPerfect.F7TwoColumns.multiplyLift
#print axioms OddPerfect.F7TwoColumns.eliminateRoot
#print axioms OddPerfect.F7TwoColumns.normEstimate
#print axioms OddPerfect.F7TwoColumns.separateSupply
#print axioms OddPerfect.F7TwoColumns.singleRemainder
#print axioms OddPerfect.F7TwoColumns.singleGap
#print axioms OddPerfect.F7TwoColumns.doubleGap

end OddPerfect.F7TwoColumns
