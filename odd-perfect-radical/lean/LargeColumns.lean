import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Large columns

The following identities and implications are the numerical part of
large-columns.md. They do not formalize the number-field argument.
-/
namespace OddPerfect.LargeColumns

theorem margins {R γ η : ℝ}
    (h₁ : γ ≤ 4*R-7) (h₂ : γ ≤ 12-2*R) (hη : 4*η ≤ 1) :
    19*γ ≤ 34*R ∧ γ ≤ 2*R-2/3 ∧ γ/2 < R-η := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem outside_pair {R γ η b x : ℝ}
    (h : γ ≤ 2*R-2/3) (hη : 4*η ≤ 1) (hb : R ≤ b) (hc : b ≤ γ)
    (hx : R-η ≤ x) :
    b-R < x ∧ 2*(γ-b) < 2*x ∧ 2*x > γ := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem shift (w v M i j : ℤ) (h₁ : w - v = M*i)
    (h₂ : v^2 + 3 = M^2*j) :
    w^3 + 9*w - 6*v = M^2 * ((v+3*M*i)*j + 3*v*i^2 + M*i^3) := by
  have hw : w = v + M*i := by linarith
  rw [hw]
  linear_combination (v+3*M*i)*h₂

theorem third {R γ b u r : ℝ}
    (h : 19*γ ≤ 34*R) (hr : 2*r ≤ γ-b)
    (hR : 11 < 5*R) (hu : R ≤ 2*u) (hb : 3*u = b) (hc : b ≤ γ) :
    57*u ≤ 34*R ∧ 3*u < 2*R ∧ 76*r ≤ 11*R ∧ R+1+r < 2*R ∧ r < u := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

#print axioms margins
#print axioms outside_pair
#print axioms shift
#print axioms third
end OddPerfect.LargeColumns

namespace OddPerfect.LargeColumns

theorem rad_bridge {x d η r c : ℝ} (h₁ : x-η ≤ c)
    (h₂ : c ≤ 2*x-d) (h₃ : c ≤ r) :
    d-η ≤ x ∧ d ≤ r+2*η := by
  constructor <;> linarith

theorem last_degree {R P η r : ℝ} (n z m : ℕ)
    (hp : P ≤ 10) (hz : 2*P ≤ 6*R+1)
    (hq : 2*R+8+2*r ≤ 2*P) (hn : 4 ≤ n)
    (he : n*η = 1) (hR : n*R = z)
    (hm : 0 < m) (hP : n*P = 40*m) (hr : R ≤ r+2*η) :
    n = 4 ∧ z = 13 := by
  have hr' : r ≤ R-1/3 := by linarith
  have hη : 1/6 ≤ η := by linarith
  have hn' : n ≤ 6 := by
    have h : (n : ℝ) ≤ 6 := by nlinarith
    exact_mod_cast h
  have hₘ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm' : m ≤ 1 := by
    by_contra! hh
    have hm₂ : 2 ≤ (m : ℝ) := by exact_mod_cast hh
    have hn₂ : (n : ℝ) ≤ 6 := by exact_mod_cast hn'
    have hn₃ : 0 ≤ (n : ℝ) := by positivity
    nlinarith
  have h₄ : n = 4 := by
    by_contra hh
    have h₅ : 5 ≤ n := by omega
    have h₅' : 5 ≤ (n : ℝ) := by exact_mod_cast h₅
    have h₂ : (m : ℝ) ≤ 1 := by exact_mod_cast hm'
    have he' : 5*η ≤ 1 := by nlinarith
    nlinarith
  subst n
  norm_num at hP he hR
  have h₁₃ : 12 < (z : ℝ) := by linarith
  have h₁₃' : (z : ℝ) ≤ 13 := by linarith
  have hl : 12 < z := by exact_mod_cast h₁₃
  have hu : z ≤ 13 := by exact_mod_cast h₁₃'
  exact ⟨rfl, by omega⟩

#print axioms rad_bridge
#print axioms last_degree
end OddPerfect.LargeColumns
