import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Double pole, degree ten

Arithmetic implications in three-fibres.md and ten-double.md.
The input degrees, valuations, abc bounds and analytic estimates are hypotheses.
-/
namespace OddPerfect.TenDouble

theorem repeated_kind {P R x γ r : ℝ}
    (hc : 2*R + 8 + γ ≤ 2*P)
    (hγ : 2*r ≤ γ) (hp : 2*P ≤ 6*R + 1) (hp' : P ≤ 10)
    (hx : 2*R ≤ x) (h : x ≤ R + 1 + r) :
    R+r < x ∧ x < 3*R ∧ x < 2*R+2 ∧ 5 ≤ 2*R ∧ 2*R ≤ 7 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem ranges {P R x γ ω r δ : ℝ}
    (hc : 2*R + 8 + γ + ω ≤ 2*P)
    (hω : 0 ≤ ω) (hγ : 2*r ≤ γ) (hp : 2*P ≤ 6*R+1) (hp' : P ≤ 10)
    (hx : 2*R ≤ x) (h : x ≤ R + 1 + r) (hd : δ = P-2*R-3) :
    0 ≤ δ ∧ 3*δ ≤ 2 ∧ γ - 2*r ≤ 2*δ ∧ x ≤ 2*R+δ ∧ 19*γ ≤ 34*R ∧
      4*R-P < x ∧ 10-P < x ∧ γ < x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem qq_positive_Z {P R δ : ℝ} (hd : δ = P-2*R-3) (hu : 3*δ ≤ 2)
    (h : 2*R ≤ 4*R-P+4*δ) : False := by
  linarith

theorem qq_binary_short {P Q R j ω : ℝ} (hq : 4*R+6 ≤ Q) (hp : P ≤ 10)
    (h : 2*R < P) (hj : j = 4*R-P) (hw : ω = 2*P-Q) :
    2*(j-R) < j ∧ 2*(ω+2*j-2*R) < j := by
  constructor <;> linarith

theorem qq_binary_derivative {P R ω x : ℝ}
    (h : 2*R+3 < P) (hp : 2*P ≤ 6*R+1)
    (hw : 3*ω ≤ 4) (hx : 2*R ≤ x) (hu : x ≤ 2*R+2/3) :
    P < 2*x ∧ x < 2*R+1 ∧
    ((3*R < P ∧ ω+4*R-P < P ∧ ω < 2*R) ∨
      (9 < P ∧ ω+10-P < P ∧ ω < 8)) := by
  refine ⟨by linarith, by linarith, ?_⟩
  rcases le_total R 3 with hR | hR
  · left
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The defect in the local gcd at a nonzero root is paid by D/Z². -/
theorem local_gcd {d l z : ℕ} (h : 2*z ≤ d) (h' : 2*z+l ≤ 2*d) :
    l + 2*z ≤ min l d + d := by
  rcases le_total l d with h₁ | h₁
  · rw [min_eq_left h₁]
    exact Nat.add_le_add_left h _
  · rw [min_eq_right h₁]
    linarith

/-- E = F₅(T)/X and gcd(T,X-1) divides E-1 after reduction. -/
theorem mutual_bound {t R x d : ℝ} (h : t + 2*R ≤ d+x) (hh : d ≤ 4*t-x) :
    2*R ≤ 3*t := by
  linarith

theorem qe_gap {R x t γ δ : ℝ} (h : 2*R ≤ 3*t) (hx : 2*R ≤ x)
    (hd : 3*δ ≤ 2) (hc : γ ≤ 2*R-2+2*δ) :
    2*(γ-2*t)+1/3 ≤ 2*x-2*R-1-t := by
  linarith

end OddPerfect.TenDouble

#print axioms OddPerfect.TenDouble.repeated_kind
#print axioms OddPerfect.TenDouble.ranges
#print axioms OddPerfect.TenDouble.qq_positive_Z
#print axioms OddPerfect.TenDouble.qq_binary_short
#print axioms OddPerfect.TenDouble.qq_binary_derivative
#print axioms OddPerfect.TenDouble.local_gcd
#print axioms OddPerfect.TenDouble.mutual_bound
#print axioms OddPerfect.TenDouble.qe_gap
