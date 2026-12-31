import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Degree bounds after the common-zero estimate in t01-index.md.
The existence of the common curve and the derivative estimate are inputs. -/
namespace OddPerfect.CommonZero

/-- s is (a−4)t. For a ≥ 10 it is at least 6t. -/
theorem small {R γ x r t s : ℝ} (hR : 0 < R)
    (hc : 19*γ ≤ 34*R) (he : 2*r + s ≤ γ)
    (ht : R ≤ s+4*t) (ha : 6*t ≤ s)
    (hx : R ≤ 2*x) (h : x ≤ r) :
    3*x+t < 2*R ∧ x+(s+5*t) ≤ 37*R/19 := by
  constructor <;> linarith

theorem large {R γ x r t s : ℝ} (hR : 0 < R)
    (hc : 19*γ ≤ 34*R) (he : 2*r + s ≤ γ)
    (ht : R ≤ s+4*t) (ha : 6*t ≤ s)
    (hx : R ≤ 2*x) (hw : 2*R ≤ max (3*x+t) (x+(s+5*t))) :
    r < x := by
  by_contra! h
  obtain ⟨u,v⟩ := small hR hc he ht ha hx h
  rcases le_max_iff.mp hw with h' | h' <;> linarith

theorem triple {R γ x r t s : ℝ} (hu : γ ≤ 4*R-7) (hv : γ ≤ 12-2*R)
    (he : 2*r+s ≤ γ) (ht : R ≤ s+4*t) (ha : 6*t ≤ s)
    (hx : 2*R ≤ x) (hy : x ≤ R+1+r) : False := by
  linarith

/-- The pole of the logarithmic derivative costs one only at unequal orders. -/
theorem common_order {l u v : ℕ} (ha : l ≤ u) (hb : l ≤ v) :
    2*l + (if u = v then 0 else 1) ≤ u+v := by
  split <;> omega

#print axioms small
#print axioms large
#print axioms triple
#print axioms common_order
end OddPerfect.CommonZero
