import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Linear parts of the exclusion of orders divisible by three. -/
namespace OddPerfect.ThirdOrder

theorem basic {γ R r u : ℝ}
    (hγ : 19*γ ≤ 34*R) (hR : 11 < 5*R) (hr : 2*r ≤ γ-2*u)
    (hu : R ≤ 2*u) (hr' : 0 ≤ r) :
    38*r ≤ 15*R ∧ r < u ∧ u < R ∧ R+1+r < 2*R :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem ninth {γ R t r : ℝ} (h₁ : γ ≤ 4*R-7) (h₂ : γ ≤ 12-2*R)
    (hr : 2*r ≤ γ-6*t) (habc : 7*t ≤ R+1+r) :
    9*t < 2*R := by
  linarith

theorem higher {γ R r u : ℝ}
    (h₁ : γ ≤ 4*R-7) (hγ : 19*γ ≤ 34*R)
    (h₂ : 2*r ≤ γ-12*u/5) (hr : 0 ≤ r)
    (hu : 2*R ≤ 3*u) :
    114*u ≤ 85*R ∧ 4*u < 3*R ∧ 35 ≤ 12*R ∧ 95*r ≤ 9*R ∧
      2*(R+1+r) < 3*R :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

#print axioms basic
#print axioms ninth
#print axioms higher
end OddPerfect.ThirdOrder
