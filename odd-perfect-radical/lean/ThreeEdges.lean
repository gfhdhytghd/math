import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic steps of three-two-steps and the scale comparisons in
three-edge-cost. The asymptotic and geometric hypotheses are inputs. -/
namespace OddPerfect.ThreeEdges

section Algebra
variable {K : Type*} [CommRing K]

theorem tangent (P S : K) :
    (2*P+1-5*S)*(2*S+1-5*P)+(2*S+1-5*P)*(5*S-2*P-1) = 0 := by ring

theorem plus (P S m m' D : K) :
    (S+m*P)*D - ((5*S-2*P-1)+m*(2*S+1-5*P)+P*m') =
    S*(D-5-2*m)+1-m + P*(m*D+2+5*m-m') := by ring

theorem minus (P S m m' D : K) :
    m*(2*S+1-5*P)+P*m'-(5*S-2*P-1) - (m*P-S-1)*D =
    S*(D+2*m-5)+D+m+1 + P*(2-5*m+m'-m*D) := by ring

theorem norm (a b S : K) (hs : S^2+S+1 = 0)
    (h : a*S+b = 0) : a^2-a*b+b^2 = 0 := by
  linear_combination (b-a-a*S)*h + a^2*hs

theorem plus_disc (P S m : K) (hp : P^2+P+S^2+S+1 = 5*P*S)
    (hy : S+m*P = 0) (hd : 5*S-2*P-1+m*(2*S+1-5*P) = 0) :
    -3*m^2-22*m-3 = 0 := by
  have hc : (m^2+5*m+1)*P^2+(1-m)*P+1 = 0 := by
    linear_combination hp - (S-m*P+1-5*P)*hy
  have hl : 2*(m^2+5*m+1)*P+(1-m) = 0 := by
    linear_combination (5+2*m)*hy-hd
  linear_combination (2*(m^2+5*m+1)*P+(1-m))*hl - 4*(m^2+5*m+1)*hc

theorem minus_disc (P S m : K) (hp : P^2+P+S^2+S+1 = 5*P*S)
    (hy : m*P-S-1 = 0) (hd : m*(2*S+1-5*P)-(5*S-2*P-1) = 0) :
    32+8*m-3*m^2 = 0 := by
  have hc : (m^2-5*m+1)*P^2+(6-m)*P+1 = 0 := by
    linear_combination hp + (S+m*P-5*P)*hy
  have hl : 2*(m^2-5*m+1)*P+(6-m) = 0 := by
    linear_combination hd+(2*m-5)*hy
  linear_combination (2*(m^2-5*m+1)*P+(6-m))*hl - 4*(m^2-5*m+1)*hc

end Algebra

theorem at_least_ten {e r w : ℝ} (he : 10 ≤ e) (hr : 0 ≤ r)
    (h : (e-2)*r ≤ 1) (hh : 1+w ≤ e*r) (hb : 1 ≤ 2*(r+w)) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he) hr]

theorem nine {r w : ℝ} (h : 6*r ≤ 1) (hh : 1+w ≤ 6*r)
    (hw : 0 < w) : False := by linarith

theorem six {r w : ℝ} (h : 4*r ≤ 1) (hh : 1+w ≤ 6*r)
    (hb : 1 ≤ 2*(r+w)) :
    3/14 ≤ r ∧ r ≤ 1/4 ∧ 5/4 ≤ 1+w ∧ 1+w ≤ 3/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem four {r w : ℝ} (hh : 1+w ≤ 4*r) (hb : 1 ≤ 2*(r+w)) :
    3/10 ≤ r := by linarith

theorem max_parent {z x b c : ℝ} (hx : x ≤ z) (hc : z ≤ c)
    (hb : 0 ≤ b) (h : b+c ≤ x) : x = z ∧ b = 0 := by
  constructor <;> linarith

end OddPerfect.ThreeEdges

#print axioms OddPerfect.ThreeEdges.tangent
#print axioms OddPerfect.ThreeEdges.plus
#print axioms OddPerfect.ThreeEdges.minus
#print axioms OddPerfect.ThreeEdges.norm
#print axioms OddPerfect.ThreeEdges.plus_disc
#print axioms OddPerfect.ThreeEdges.minus_disc
#print axioms OddPerfect.ThreeEdges.at_least_ten
#print axioms OddPerfect.ThreeEdges.nine
#print axioms OddPerfect.ThreeEdges.six
#print axioms OddPerfect.ThreeEdges.four
#print axioms OddPerfect.ThreeEdges.max_parent
