import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two-source T20 residue and the T01 projection inequalities. -/
namespace OddPerfect.TwoSources

theorem t20_gap {P Q γ R y d s : ℝ}
    (hp : P ≤ 10) (h : 2*P ≤ 6*R+1) (hq : 2*R+8+γ ≤ Q)
    (hb : Q ≤ 2*R+P)
    (hy : 2*y ≤ 2+γ) (hl : R ≤ 2*y)
    (hd : d = 3*R-P) (hs : s = 2*P-Q-R) :
    3 ≤ 4*γ ∧ y < 4*R-P ∧ y+d+s < R ∧ d+s < y ∧ 2*y-R < y := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem t20_expansion (v D Z C A : ℤ) (hf : v^2 + v + 1 = C*Z) :
    let J := v + D*Z
    (J^2 + J + 1) + Z*(2+J+A*J^2) =
      Z*(C+(2*D+1-A)*v+D+2-A) +
      Z^2*(D^2+D+A*(C+2*D*v+D^2*Z)) := by
  dsimp
  rw [show Z^2*(D^2+D+A*(C+2*D*v+D^2*Z)) =
           Z^2*(D^2+D+A*(2*D*v+D^2*Z))+Z*A*(C*Z) by ring,
      ← hf]
  linear_combination hf

theorem t20_mod_three {A C D v : ℤ} (ha : A % 3 = 1) (hc : C % 3 = 1)
    (h : C+(2*D+1-A)*v+D+2-A = 0) (hs : 2*D+1-A = 0) : False := by
  rw [hs, zero_mul] at h
  omega

theorem t01_gap {R r : ℝ} (h₁ : 2*r+3*R/5 ≤ 4*R-7)
    (h₂ : 2*r+3*R/5 ≤ 12-2*R) : r ≤ 113/60 ∧ 1+r < R := by
  constructor <;> linarith

theorem t01_angle {x y R r u : ℝ} (hr : 1+r < R) (hx : R ≤ x)
    (hx' : x ≤ R+1+r) (hy : 0 ≤ y) (hy' : y ≤ R+1+r)
    (hu : min x y ≤ u) (hv : 3*u ≤ x+2*y-2*R) : False := by
  rcases min_le_iff.mp hu with h | h <;> linarith

#print axioms t20_gap
#print axioms t20_expansion
#print axioms t20_mod_three
#print axioms t01_gap
#print axioms t01_angle

theorem t11_single {P R γ r y : ℝ} (h : 2*P ≤ 6*R+1)
    (hp : P ≤ 10) (hc : 3*R+8+γ ≤ 2*P) (he : R/2+7/20 ≤ γ)
    (hr : 2*r ≤ γ) (hy : y ≤ 1+r) :
    147/50 ≤ R ∧ R ≤ 233/70 ∧ y < 4*R-P ∧ 4*R-P < R :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem t11_payer {R γ r t : ℝ} (hu : γ ≤ 3*R-7) (hv : γ ≤ 12-3*R)
    (hp : 2*(r-t)+R/2 ≤ γ) :
    19*γ ≤ 15*R ∧ 2*(r-t) ≤ 11/12 ∧ γ ≤ 5/2 ∧ γ < R ∧ γ < 2*R-2 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem t11_sixth {R γ r t : ℝ} (hu : γ ≤ 3*R-7) (hv : γ ≤ 12-3*R)
    (hp : 2*r+2*t ≤ γ) (ht : R ≤ 6*t) : r ≤ 13/18 := by
  linarith

#print axioms t11_single
#print axioms t11_payer
#print axioms t11_sixth
end OddPerfect.TwoSources
