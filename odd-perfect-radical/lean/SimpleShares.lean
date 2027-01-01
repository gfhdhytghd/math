import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic implications used in simple-shares, six-simple, combined-cost
and branch-weight. The geometric and graph hypotheses are inputs. -/
namespace OddPerfect.SimpleShares

theorem simple_sum {x repeated single : ℝ}
    (h : 2*x = repeated + single) (hr : repeated ≤ x) : x ≤ single := by
  linarith

theorem other_side {opposite marked total rest : ℝ}
    (h : marked ≤ opposite) (ho : opposite ≤ total+rest) :
    marked ≤ total+rest := by
  linarith

theorem decic_repeat {R r x : ℝ}
    (h₁ : 2*r ≤ 4*R-7)
    (h₃ : 2*R ≤ x) (h₄ : x ≤ 1+r) : False := by
  linarith

theorem sextic_strict {R P γ r : ℝ}
    (h₁ : 2*r ≤ γ) (h₂ : 2*R+4+γ ≤ 2*P) (h₃ : P ≤ 4*R)
    (h₄ : P+R ≤ 6) (h₅ : 2*P+R ≤ max (6*R+1) (R+8))
    (h₆ : R = 1 → P < 4) :
    γ < 2 ∧ γ < 2*R ∧ r < 1 ∧ r < R := by
  rcases lt_trichotomy R 1 with h | h | h
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have := h₆ h
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rcases le_max_iff.mp h₅ with hm | hm <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem only_triple {γ : ℝ} (h : γ < 2)
    (cost : 1/2+2/3+4/5+7/120 ≤ γ) : False := by
  linarith

theorem sextic_outcomes {m K h : ℕ} (hs : m+K+h = 6)
    (h₁ : K ≤ 2) (h₂ : m ≤ 3) :
    h ≠ 0 ∧ (h = 1 → K = 2 ∧ m = 3) ∧
      (h = 2 → (K = 1 ∧ m = 3) ∨ (K = 2 ∧ m = 2)) := by
  omega

theorem mixed_cost {z cost : ℝ}
    (h : (3+z)/2 ≤ cost) (h' : 4 ≤ cost) : 3+(z-2)/3 ≤ cost := by
  linarith

theorem one_step {w v z b d m : ℝ}
    (h : w ≤ v) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hw : 0 ≤ w) (hb : 2*w = b+m*v)
    (hd : 2*v = d+z) (hpair : b+m*d ≤ w) :
    3*w ≤ 2*z ∧ v+w/2 ≤ z := by
  have hdiv : w ≤ m*(z-v) := by nlinarith
  have hp : 0 ≤ z-v := by
    by_contra! hn
    nlinarith
  have h₀ : w ≤ 2*(z-v) := by nlinarith
  constructor <;> linarith

theorem three_steps {w v z t : ℝ} (h : w ≤ v) (h'' : z ≤ t)
    (hg : 3*w ≤ 2*z ∨ 3*v ≤ 2*t) : 3*w ≤ 2*t := by
  rcases hg with hd | hd <;> linarith

theorem terminal_bound : (2:ℝ)*(10/9)^2*3/(1-5/7) < 26 := by
  norm_num

#print axioms simple_sum
#print axioms other_side
#print axioms decic_repeat
#print axioms sextic_strict
#print axioms only_triple
#print axioms sextic_outcomes
#print axioms mixed_cost
#print axioms one_step
#print axioms three_steps
#print axioms terminal_bound
end OddPerfect.SimpleShares
