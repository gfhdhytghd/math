import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial and integer bounds for two different high-exponent inputs. -/

namespace OddPerfect.HighOrders

theorem fifthReduction (X Y : ℤ) :
    Y^4+Y^3+Y^2+Y+1-(X^2+X+1+Y*(X+1)) =
    (Y^2-X)*(Y^2+X+Y+1) := by ring

theorem smallFifth (X Y : ℤ) (hx : 3 ≤ X) (hy : X ≤ Y) :
    0 < X^2+X+1+Y*(X+1) ∧ X^2+X+1+Y*(X+1) < 3*X*Y := by
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ X-1 by omega) (show 0 ≤ Y-X by omega)]

theorem degreeGap (n d : ℤ) (hn : 9 ≤ n) (hd : 3*d ≤ n) :
    2*d ≤ n-3 := by omega

theorem commonFactor (s h : ℤ) (hs : 3 ≤ s) :
    s*(h-1) ≤ s*h-3 := by nlinarith

theorem lastRoot (n i : ℤ) (hl : 2*i < n)
    (hr : n-3 < 2*i) (hn : n%2=1) :
    2*i=n-1 := by omega

theorem upperGap (T W : ℤ) (ht : 1 ≤ T) (hw : 2*T+1 ≤ W) :
    T*W < (T+1)*(W-1) := by nlinarith

theorem lowerGap (T Y W : ℤ) (ht : Y < T) (hy : 3 ≤ Y)
    (hw : T^2 ≤ W) :
    Y^3*W < T^2*(W-1)*(Y-1) := by
  have h1 : Y+1 ≤ T := by omega
  have h2 : Y^2+2*Y ≤ T^2-1 := by nlinarith
  have h3 : Y^3 < (T^2-1)*(Y-1) := by
    nlinarith [mul_nonneg (show 0 ≤ T^2-1-(Y^2+2*Y) by omega)
      (show 0 ≤ Y-1 by omega)]
  have h4 : 0 < W := by nlinarith
  nlinarith [mul_pos (show 0 < (T^2-1)*(Y-1)-Y^3 by omega) h4,
    mul_nonneg (show 0 ≤ W-T^2 by omega) (show 0 ≤ Y-1 by omega)]

theorem thirdBound (h v : ℤ) (hv : 1 ≤ v) :
    2*(2*h-2*v) ≤ 4*(3*h-3-(2*h-2*v)) := by omega

#print axioms OddPerfect.HighOrders.fifthReduction
#print axioms OddPerfect.HighOrders.smallFifth
#print axioms OddPerfect.HighOrders.degreeGap
#print axioms OddPerfect.HighOrders.commonFactor
#print axioms OddPerfect.HighOrders.lastRoot
#print axioms OddPerfect.HighOrders.upperGap
#print axioms OddPerfect.HighOrders.lowerGap
#print axioms OddPerfect.HighOrders.thirdBound

end OddPerfect.HighOrders
