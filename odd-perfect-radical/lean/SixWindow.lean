import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination

/-! Local checks for six-window, six-relations and six-last. -/
namespace OddPerfect.SixWindow

theorem budget {P R γ ω : ℝ} (hR : R ≤ 7/4) (hg : 1/2 < γ) (hw : 0 ≤ ω)
    (h : 2*P ≤ max (4*R+1) (8-R)) (hp : P ≤ 4*R)
    (hq : 2*R+4+γ+ω ≤ 2*P) :
    2*P ≤ 8-R ∧ γ+ω ≤ 6*R-4 ∧ γ+ω ≤ 4-3*R ∧ γ+ω ≤ 4/3 := by
  have h' : 2*P ≤ 8-R := by
    rcases max_choice (4*R+1) (8-R) with h' | h' <;> linarith
  refine ⟨h', ?_, ?_, ?_⟩ <;> linarith

theorem pair {d t γ : ℝ}
    (hd : 1/4 ≤ d) (ht : 1/6 ≤ t) (hu : γ ≤ 4/3)
    (hl : 2*d+4*t+7/80 ≤ γ)
    (hm : 2 ≤ max (6*d+t) (d+8*t)) : False := by
  rcases max_choice (6*d+t) (d+8*t) with h | h <;> linarith

theorem window {R γ r ω : ℝ}
    (hl : 1/2 ≤ r) (hr : 2*r ≤ γ) (hw : 0 < ω)
    (h1 : γ+ω ≤ 6*R-4) (h2 : γ+ω ≤ 4-3*R) :
    5/6 < R ∧ R < 1 ∧ γ < 4/3 ∧ r < 2/3 ∧ 2*γ-1-R < 5/6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem projection {R r d : ℝ} (hr : r < 2/3)
    (hR : 5/6 < R) (hd : 1/4 ≤ d) : r-d < R/2 := by linarith

theorem estimates {P R Q j ω : ℝ} (hR : R < 1) (hw : 0 < ω)
    (hq : 2*R+5 ≤ Q) (hp : Q = 2*P-ω) (hj : j = 4*R-P) :
    2*j+ω < R ∧ j < 1/2 ∧ 3*R < P := by refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mixed_bound {γ R x : ℝ}
    (hg : γ < 4/3) (hR : 5/6 < R) (hx : 1/2 ≤ x) :
    2*γ+1-R < 6*x ∧ 2*γ+1-R < 8*x := by constructor <;> linarith

theorem directions {a b : ℤ}
    (h1 : -2 ≤ a ∧ a ≤ 2) (h2 : -2 ≤ b ∧ b ≤ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0)
    (hd : -1 ≤ a+b ∧ a+b ≤ 1) : 2*a+b = 0 ∨ a+2*b = 0 := by omega

theorem smallest_order {x y l h : ℝ}
    (hx : 0 < x) (he : x = y) (hu : x < 1) (hl : 1+x ≤ l) (hh : 1 ≤ h) :
    x < 2*y ∧ 2*y < l ∧ 2*y < 2*h := by refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem one_v {P R : ℝ} (hp : R+5/2 ≤ P)
    (hr : 5/6 < R) : 6-P-R < 2 := by linarith

theorem descent {u M P R γ : ℝ} (hu : 1 ≤ u) (hr : 5/6 < R)
    (hp : 2*P ≤ 8-R) (hg : γ < 4/3) (hm : 2*u-(2*γ-1-R) ≤ M) :
    P < 2+2*u ∧ u < M := by constructor <;> linarith

section Binary
variable {K : Type*} [CommRing K] [CharP K 2]

theorem common_square (Z W D Y : K)
    (h : Y^2*(W+W^8)+(Z+Z^6)*D^2 = 0) :
    (D*Z^3+Y*W^4)^2 = D^2*Z+Y^2*W := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination h+(D*Z^3*Y*W^4-D^2*Z-Y^2*W)*h2

theorem derivative_bound (Z W D Y Zp Dp Yp : K) :
    Y*(Dp*Z^3+D*Z^2*Zp+Yp*W^4)+(D*Z^3+Y*W^4)*Yp =
    Z^2*(Y*Dp*Z+D*Y*Zp+D*Z*Yp) := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (Y*Yp*W^4)*h2

end Binary

#print axioms budget
#print axioms pair
#print axioms window
#print axioms projection
#print axioms estimates
#print axioms mixed_bound
#print axioms directions
#print axioms smallest_order
#print axioms one_v
#print axioms descent
#print axioms common_square
#print axioms derivative_bound
end OddPerfect.SixWindow
