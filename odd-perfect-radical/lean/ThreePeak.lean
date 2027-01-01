import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-! Selected arithmetic checks for three-peak and three-separated. -/
namespace OddPerfect.ThreePeak

theorem split {K : Type*} [CommRing K] (v x : K) :
    v^2+v+1 = (v-x)*(v+x+1)+(x^2+x+1) := by ring

theorem difference {K : Type*} [CommRing K]
    {v x c t : K} (ht : t = v+x+1) (hc : x^2+x+1 = c*t) :
    v^2+v+1 = (v-x+c)*t := by
  rw [ht] at *
  linear_combination hc

theorem residual {v x c t : ℝ} (ht : t = v+x+1)
    (hv : 1 < v) (hx : 1 < x) (hc : x^2+x+1 = c*t) :
    0 < c ∧ c < x := by
  have hp : 0 < t := by linarith
  constructor
  · by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hp.le, sq_nonneg x]
  · by_contra! h
    have h' : 1 < x*v := by linarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hv)]
    linarith [mul_le_mul_of_nonneg_right h hp.le, congrArg (fun y => x*y) ht]

theorem small_supply {r w a b : ℝ} (hr : 1/3 < r) (hw : 0 < w)
    (ha : a*r ≤ 2-4*r) (hb : (a+b)*r ≤ 1-w) :
    a < 2 ∧ a+b < 3 ∧ (2/5 < r → a < 1) ∧
      (1 < 2*r+w → a+b < 2) := by
  have hr' : 0 < r := by linarith
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hr'.le]
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hr'.le]
  · by_contra! h'
    linarith [mul_le_mul_of_nonneg_right h' hr'.le]
  · by_contra! h'
    linarith [mul_le_mul_of_nonneg_right h' hr'.le]

theorem both_places {i j u v : ℤ}
    (hi : 4*i = 1+u) (hj : 4*j = 1+v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 2 ≤ i+j := by omega

#print axioms split
#print axioms difference
#print axioms residual
#print axioms small_supply
#print axioms both_places
end OddPerfect.ThreePeak
