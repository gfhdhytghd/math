import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Degree congruences after the common curve, and numerical consequences
of removing a supplier of order divisible by three. -/
namespace OddPerfect.SixDegrees

theorem possible_loss {n m k : ℕ}
    (h : 4 ≤ n) (hm : 6 ∣ m) (hk : 24 ∣ k)
    (h₁ : k ≤ 4*m) (h₂ : k+m ≤ 6*n) (h₃ : 2*k < max (8*n) (5*m+n))
    (h₄ : m+2*n+min m n ≤ k+2) : n = m+1 ∧ k = 4*m := by
  omega

theorem first_column {n m k : ℕ}
    (h : 4 ≤ n) (hm : 6 ∣ m) (hk : 24 ∣ k)
    (h₁ : k ≤ 4*m) (h₂ : k+m ≤ 6*n) (h₃ : 2*k < max (8*n) (5*m+n)) :
    k+3 ≤ m+3*n := by
  by_contra h'
  obtain ⟨_, _⟩ := possible_loss h hm hk h₁ h₂ h₃ (by omega)
  omega

theorem both_columns {n m k : ℕ}
    (h : 4 ≤ n) (he : 2 ∣ n) (hm : 6 ∣ m) (hk : 24 ∣ k)
    (h₁ : k ≤ 4*m) (h₂ : k+m ≤ 6*n) (h₃ : 2*k < max (8*n) (5*m+n)) :
    k+4 ≤ m+2*n+min m n := by
  by_contra h'
  obtain ⟨_, _⟩ := possible_loss h hm hk h₁ h₂ h₃ (by omega)
  omega

theorem after_removing {γ d r u y : ℝ}
    (h : γ < 2*d) (h₁ : 2*r+2*u ≤ γ) (h₂ : 0 ≤ r)
    (h₃ : d ≤ y) (h₄ : y ≤ 2*u) :
    u < d ∧ 2*r < d ∧ r < u ∧ γ-2*u < d :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem shares {g h K L w z : ℕ}
    (h₀ : g+h ≤ 2) (he : K+L ≤ 2)
    (hw : w+h+K = 6) (hz : z+g+L = 3) :
    5 ≤ w+z ∧ (w = 4 → z = 1 → g = 0 → L = 2) := by
  omega

theorem mixed_sizes {R x r : ℝ} (hR : R ≤ 7/4)
    (hr : 2*r < 1) (hr₀ : 0 ≤ r) (hRr : 2*r < R) (hu : x ≤ R+1+r) :
    x < R+2 ∧ x < 2*R+1 ∧ x < 4 :=
  ⟨by linarith, by linarith, by linarith⟩

theorem four_types {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hi' : i ≤ 3) (hk' : k ≤ 4) (hs : 4 ≤ i+k)
    (h₂ : 2 ≤ i → k ≤ 2) (h₃ : i = 3 → k ≤ 1) :
    (i = 3 ∧ k = 1) ∨ (i = 2 ∧ k = 2) ∨ (i = 1 ∧ k = 3) ∨
    (i = 1 ∧ k = 4) := by
  omega

theorem only_large {R γ x r : ℝ} (hg : γ < 2) (hr : 2*r < 1)
    (hc : 3*R/2 ≤ γ) (h₁ : 3 ≤ x) (h₂ : x ≤ R+1+r) : False := by
  linarith

theorem no_triple_ratio {v w : ℕ} (hv : v % 3 = 2) (hw : w % 3 = 2) :
    v ≠ 3*w ∧ w ≠ 3*v := by
  omega

#print axioms possible_loss
#print axioms first_column
#print axioms both_columns
#print axioms after_removing
#print axioms shares
#print axioms mixed_sizes
#print axioms four_types
#print axioms only_large
#print axioms no_triple_ratio
end OddPerfect.SixDegrees
