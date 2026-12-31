import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic identities and size comparisons in mixed-shares.md. -/
namespace OddPerfect.MixedShares

theorem pair13 (u v : ℤ) :
    let d := u-v
    let B := v^2 + 3
    u^6+21*u^4-24*u^3*v+27*u^2-72*u*v-81 =
      d^6+6*d^5*v+15*d^4*B-24*d^4+20*d^3*B*v+15*d^2*B^2-36*d^2*B+
      6*d*B^2*v-24*d*B*v+B^3-12*B^2 := by
  dsimp
  ring

theorem pair23a (u v : ℤ) :
    let d := u-v
    let B := v^2 + 3
    3*u^4-4*u^3*v+18*u^2-36*u*v+12*v^2-9 = 3*d^4+8*d^3*v+6*d^2*B-B^2 := by
  dsimp
  ring

theorem pair23b (u v : ℤ) :
    let d := u-v
    let B := v^2 + 3
    5*u^6-6*u^5*v+135*u^4-420*u^3*v+540*u^2*v^2+135*u^2-360*u*v^3-
      270*u*v+96*v^4+108*v^2-27 =
      5*d^6+24*d^5*v+45*d^4*B+40*d^3*B*v+15*d^2*B^2-B^3 := by
  dsimp
  ring

theorem pair24 (u v : ℤ) :
    let d := u-v
    let B := v^2 + 3
    u^5+12*u^3-6*u^2*v+27*u-18*v =
      d^5+5*d^4*v+10*d^3*B-18*d^3+10*d^2*B*v+5*d*B^2-6*d*B+B^2*v := by
  dsimp
  ring

theorem sum13 {x y : ℝ} (hy : 2 ≤ y) (hh : 4 ≤ 6*x ∨ 4 ≤ 3*x+y) :
    8/3 ≤ x+y := by
  rcases hh with h | h <;> linarith

theorem sum23 {x y : ℝ} (hx : 1 ≤ x) (hy : 2 ≤ y)
    (h₆ : 6 ≤ 4*x ∨ 6 ≤ 3*x+y ∨ 6 ≤ 2*y)
    (h₉ : y < 9/4 → x < y → 9 ≤ 6*x ∨ 9 ≤ 5*x+y ∨ 9 ≤ 4*y) :
    17/5 ≤ x+y := by
  by_contra! h
  by_cases h' : y < 9/4
  · rcases h₉ h' (by linarith) with ha | hb | hc <;> linarith
  · rcases h₆ with ha | hb | hc <;> linarith

theorem sum24 {x y : ℝ} (hy : 3 ≤ y) (hh : 6 ≤ 5*x ∨ 6 ≤ 2*x+y) :
    21/5 ≤ x+y := by
  rcases hh with h | h <;> linarith

theorem sum123 {x y z : ℝ} (hx : 1/2 ≤ x) (hz : 2 ≤ z)
    (h₃ : x < 2/3 → 2 ≤ y) (h₄ : x < 3/4 → 3/2 ≤ y) (h : 17/5 ≤ y+z) :
    83/20 ≤ x+y+z := by
  by_cases ht : x < 2/3
  · linarith [h₃ ht]
  by_cases hu : x < 3/4
  · linarith [h₄ hu]
  linarith

#print axioms pair13
#print axioms pair23a
#print axioms pair23b
#print axioms pair24
#print axioms sum13
#print axioms sum23
#print axioms sum24
#print axioms sum123
end OddPerfect.MixedShares
