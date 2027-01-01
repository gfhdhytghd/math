import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Degree bounds after the common-zero estimate in t01-index.md.
The existence of the common curve and the derivative estimate are inputs. -/
namespace OddPerfect.CommonZero

/-- s = (a−4)t. If the second term prevails, a ≥ 12 is impossible. -/
theorem small {R γ x r t s : ℝ} (hR : 0 < R)
    (hc : 19*γ ≤ 34*R) (he : 2*r + s ≤ γ)
    (ht : R ≤ s+4*t) (ha : 6*t ≤ s)
    (hx : R ≤ 2*x) (h : x ≤ r) :
    3*x+t < 2*R ∧ (8*t ≤ s → x+(s+6*t) < 2*R) := by
  constructor
  · linarith
  · intro hs
    linarith

/-- The additional repeat budget is for T01, where g = 0. -/
theorem large {R γ x r t s E P : ℝ} (hR : 0 < R)
    (hc : 19*γ ≤ 34*R) (he : 2*r + E = γ)
    (ht : R ≤ s+4*t) (ha : 6*t ≤ s) (hs : s ≤ E)
    (hx : R ≤ 2*x) (hw : 2*R ≤ max (3*x+t) (x+(s+6*t)))
    (hu : γ ≤ 4*R - 7) (hp : 2*P ≤ 6*R+1)
    (hb : 3*(r+E) ≤ 6+2*P-5*R) :
    r < x := by
  by_contra! h
  have hm := (small hR hc (by linarith : 2*r+s ≤ γ) ht ha hx h).1
  rcases le_max_iff.mp hw with h' | h' <;> linarith

theorem budget {R P w r E S D M C h k l : ℝ}
    (hv : 2*S+D = 3*R+10-l-h-k+4*r+E)
    (hm : M ≤ r) (hd : M ≤ D)
    (hc : P+10-h-S-M ≤ C)
    (hu : C ≤ 24-2*P+2*w-h)
    (hw : w ≤ 2*P-2*R-8-2*r-E) :
    3*(r+E)+h+l+k ≤ 6+2*P-5*R := by
  linarith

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
#print axioms budget
#print axioms triple
#print axioms common_order
end OddPerfect.CommonZero
