import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Degree inequalities for T20

The polynomial identities, heights, and disk hypotheses are mathematical
inputs. See ten-cap.md and ten-ledger.md.
-/
namespace OddPerfect.TenCap

theorem large_p {m M S a : ℝ}
    (hm : M ≤ 2*m) (ha : a = 2*m-M) (hu : M < 6*S)
    (h : 8*S+m < 2*M) :
    a < 2*S ∧ 0 < 3*S-M/2 ∧ 4*(3*S-M/2) < S+(3*S-M/2) := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem large_Z {m M S a : ℝ}
    (hm : m ≤ 4*S) (ha : a = 2*m-M) (h : m ≤ 2*a) :
    2*M ≤ 8*S+m := by
  linarith

theorem units {m M S : ℝ}
    (hm : m ≤ 4*S) (h : 3*M < 10*S+2*m) : 2*M < 8*S+m := by
  linarith

theorem cap {P Q R r γ : ℝ}
    (hu : 2*Q ≤ 8*R+P) (hp : P ≤ 10) (hw : Q ≤ 2*P)
    (hc : 2*R+8+γ ≤ Q) (hr : 2*r ≤ γ) :
    γ ≤ 2*R-3 ∧ γ ≤ 12-2*R ∧ 2*γ ≤ 9 ∧ r+3/2 ≤ R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem local_multiplicity {a b : ℕ}
    (ha : 0 < a) : b+a-1 ≤ 2*(a-1)+b := by
  have : 1 ≤ a := ha
  omega

theorem product_budget {P R w r E h l K g D T N U m C : ℝ}
    (h₁ : 2*T+D = 2*R+10-l-h-K+4*r+E)
    (h₂ : N = P+10-g*R-h)
    (h₃ : C = N-T+U-m)
    (h₄ : C ≤ 24-2*P+2*w-(g-1)*R-h) :
    D+r-2*m+2*U ≤ 38-6*P+4*w+4*R-h-l-K+5*r+E := by
  linarith

end OddPerfect.TenCap

#print axioms OddPerfect.TenCap.large_p
#print axioms OddPerfect.TenCap.large_Z
#print axioms OddPerfect.TenCap.units
#print axioms OddPerfect.TenCap.cap
#print axioms OddPerfect.TenCap.local_multiplicity
#print axioms OddPerfect.TenCap.product_budget
