import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Numerical end of the simultaneous curve argument

All letters are limiting logarithmic sizes. The analytic and divisibility
arguments establishing the inputs are separate in common-curve.md.
-/

namespace OddPerfect.HeightBudget

theorem sextic_gap {P R η : ℝ}
    (h₁ : P ≤ 4*R) (h₂ : P ≤ 6)
    (h₃ : 2*P ≤ max (6*R+1) (R+8)) (hη : 4*η ≤ 1) :
    13*η < 2*(2*R+4-P) := by
  rcases le_max_iff.mp h₃ with h|h <;> linarith

theorem decic_gap {P R η : ℝ}
    (h₂ : P ≤ 10) (h₃ : 11 < 5*R) (hη : 4*η ≤ 1) :
    17*η < 2*(2*R+8-P) := by
  linarith

/-- A non-base row with two copies from q+1 uses one copy plus η. -/
theorem square_cost {Y S η : ℝ} (hη : 0 ≤ η) (hout : S ≤ 2*Y)
    (h : S ≤ Y+η) :
    S ≤ min (2*Y) (Y+η) ∧ S ≤ 2*Y+η := by
  exact ⟨le_min hout h, by linarith⟩

/-- The two alternatives correspond to q free, or just p free over the curve. -/
theorem obstruction {P C γ ω η k L : ℝ}
    (hη : 0 ≤ η) (hw : 0 ≤ ω)
    (hg : (k+3)*η < 2*(C-P))
    (hQ : C+γ ≤ 2*P-ω)
    (hcount : 2*P ≤ 2*γ+L+k*η)
    (hder : L ≤ ω+η ∨ L ≤ 2*ω+3*η) : False := by
  rcases hder with h | h <;> linarith

/-- The identity used to remove p after differentiating G. -/
theorem identity (p B S : ℝ) :
    S^2+S+B = (p^2+p+B) + (S-p)*(S+p+1) := by
  ring

/-- A pointwise estimate for G. Here S = s/t and the logarithmic derivative
of G is r/d. The nonzero integer factor avoids a division by zero. -/
theorem pointwise (p B G s t d r : ℤ)
    (hB : 1 ≤ B) (hG : G = p^2+p+B)
    (ht : 1 ≤ t) (hd : 1 ≤ d)
    (h : d*(s-p*t) = G*(r-2*d)*t) :
    G*t ≤ d*(s^2+s*t+B*t^2) := by
  let k := d*t + (r-2*d)*(s+p*t+t)
  have e : d*(s^2+s*t+B*t^2) = G*t*k := by
    unfold k
    linear_combination (s+p*t+t)*h - d*t^2*hG
  have hc : 0 < s^2+s*t+B*t^2 := by
    nlinarith [sq_nonneg (2*s+t), mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg t)]
  have hgt : 0 < G*t := mul_pos (by nlinarith [sq_nonneg (2*p+1)]) (by linarith)
  have hk : 0 < k :=
    pos_of_mul_pos_right (e ▸ mul_pos (by linarith : 0 < d) hc) hgt.le
  rw [e]
  exact le_mul_of_one_le_right hgt.le (by omega)

#print axioms sextic_gap
#print axioms decic_gap
#print axioms square_cost
#print axioms obstruction
#print axioms identity
#print axioms pointwise
end OddPerfect.HeightBudget
