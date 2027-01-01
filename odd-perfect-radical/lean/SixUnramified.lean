import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local checks for six-cubic, six-four and six-second. The graph,
angular projection, valuation and Laurent support lemmas are inputs. -/
namespace OddPerfect.SixUnramified

theorem unequal_frobenius {R P γ : ℝ}
    (hr : 4/5 < R) (hg : 0 < γ) (hp : 2*R+4+γ ≤ 2*P)
    (hd : P ≤ R/2+2) : False := by linarith

theorem opposite_frobenius {R : ℝ}
    (hr : 4/5 < R) (hd : 5*R/6 ≤ 1/2) : False := by linarith

theorem unramified_cost {R nW nZ : ℝ}
    (hw : nW ≤ 1/2) (hz : nZ ≤ R/2) (hc : R ≤ nW+nZ) :
    R ≤ 1 ∧ R/2 ≤ nW ∧ R-1/2 ≤ nZ := by
  constructor
  · linarith
  constructor <;> linarith

theorem cross_charge {R γ : ℝ} (hr : R ≤ 1) (hg : γ ≤ 6*R-4)
    (h : 1+5*R/4 ≤ γ ∨ 3/4+3*R/2 ≤ γ) : False := by
  rcases h with h | h <;> linarith

theorem four_rows {R r H L : ℝ}
    (hr : R ≤ 1) (he : r < 1)
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (h1 : 2*H ≤ 1+R+r) (h2 : 2*L ≤ 1+R+r) :
    H-L < 1 ∧ L-H < 1 := by constructor <;> linarith

theorem angle_three {H L Y : ℝ} (hH : -1 ≤ H ∧ H ≤ 1)
    (hL : -1 ≤ L ∧ L ≤ 1) (hY : Y = 0)
    (h : H-L-2*Y ≥ 3 ∨ H-L-2*Y ≤ -3) : False := by
  rcases h with h | h <;> linarith

theorem two_external {R γ : ℝ} (hg : γ ≤ 6*R-4)
    (hu : γ < 2) (hc : R+(2+R)/3 ≤ γ) : False := by linarith

theorem second_entry {R γ P Q j ω : ℝ}
    (hr : R ≤ 1) (hg : γ ≤ 6*R-4) (hl : 1/4+5*R/4 ≤ γ)
    (hp : Q = 2*P-ω) (hw : 0 ≤ ω) (hq : 2*R+4+γ ≤ Q) (hj : j = 4*R-P) :
    17/19 ≤ R ∧ 8-R < 2*P ∧ 3*R < P ∧ 2*j+ω ≤ 1/2 ∧ 3 < Q-4*R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem second_widths {P R j ω e b m : ℝ}
    (hr : R ≤ 1) (hj : j = 4*R-P) (hq : 3 < 2*P-ω-4*R)
    (hb : b ≤ j) (he : 2*e ≤ b) (hm : m = (P-b)/2) :
    2*e+P-b-2 ≤ P-2 ∧ P-2 ≤ m ∧ 3/2+2*e+ω/2-b < m := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem even_gap {j ω : ℝ}
    (hj : 0 < j) (ht : 2*j+ω ≤ 1/2) (hw : 2*j ≤ ω) :
    3/2+2*j+ω/2 < 2 ∧ j+3/2 < 2 := by constructor <;> linarith

section Binary
variable {K : Type*} [CommRing K] [CharP K 2]

theorem bad_Z (Z : K) :
    Z^4+Z^3+Z^2+Z = Z*(Z+1)^3 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (-Z^3-Z^2)*h2

theorem second_mod (Y E M D N : K) (h : Y^2*N = E*(M+D)) :
    Y^4*(N^2+Y^3*(E*D)^2) = E^2*(M^2+(Y^7+1)*D^2) := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (Y^2*N+E*(M+D))*h + E^2*M*D*h2

theorem second_factor (Y : K) :
    (Y+1)*(Y^6+Y^5+Y^4+Y^3+Y^2+Y+1) = Y^7+1 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (Y^6+Y^5+Y^4+Y^3+Y^2+Y)*h2

end Binary

#print axioms unequal_frobenius
#print axioms opposite_frobenius
#print axioms unramified_cost
#print axioms cross_charge
#print axioms four_rows
#print axioms angle_three
#print axioms two_external
#print axioms second_entry
#print axioms second_widths
#print axioms even_gap
#print axioms bad_Z
#print axioms second_mod
#print axioms second_factor
end OddPerfect.SixUnramified
