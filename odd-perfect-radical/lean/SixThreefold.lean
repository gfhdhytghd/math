import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The polynomial interpolation identity, numerical consequences and local
multiplicities for six-interpolation.md and six-threefold.md. Curve reduction,
divisibility and separability are inputs to these checks. -/
namespace OddPerfect.SixThreefold

theorem identity {K : Type*} [CommRing K] (z d : K)
    (hd : d^4+d^3+d^2+d+1 = 0) :
    (z-d) * (z*(z-1)*(z+2+d) + (3+2*d+d^2)*z - d^4)
      = z^4+z^3+z^2+z+1 := by
  have h : (z-d) * (z*(z-1)*(z+2+d) + (3+2*d+d^2)*z - d^4)
      - (z^4+z^3+z^2+z+1) = (d-1-z)*(d^4+d^3+d^2+d+1) := by ring
  rw [hd, mul_zero] at h
  exact sub_eq_zero.mp h

theorem cap_three {P R c : ℝ} (hr : 2 ≤ R) (hp : P ≤ 6)
    (ha : 7*P ≤ 4*max (2*R+5) (5*R-2)) (hc : c+2*R+4 ≤ 2*P) :
    c ≤ 3 ∧ 5*c ≤ 6*R := by
  rcases le_max_iff.mp (show 7*P/4 ≤ max (2*R+5) (5*R-2) by linarith) with h | h <;>
    constructor <;> linarith

theorem cap_two {P R c : ℝ} (hp : P ≤ 6)
    (ha : 7*P ≤ 4*max (2*R+6) (5*R-1)) (hc : c+2*R+4 ≤ 2*P) :
    c ≤ 7/2 := by
  rcases le_max_iff.mp (show 7*P/4 ≤ max (2*R+6) (5*R-1) by linarith) with h | h <;>
    linarith

theorem no_higher_Z {R P : ℝ} (hr : R < 3) (hp : R+2 < P)
    (hc : P ≤ 1+4*R/3) : False := by linarith

theorem no_higher_W {R P k : ℝ} (hk : 1 ≤ k) (hp : R+2 < P)
    (hc : P ≤ R-k+2) : False := by linarith

theorem derivative_cost {m l c : ℕ} (hl : 3*m ≤ l)
    (hc : l ≤ c+1) (hm : l % 3 = 0 → l ≤ c) :
    3*m ≤ c := by omega

theorem unramified_two {R w z : ℝ} (hr : R < 3) (hw : w ≤ 1/2)
    (hz : z ≤ R/2) (hs : 2 ≤ w+z) : False := by linarith

theorem residual {R c w : ℝ} (hr : 1 < R) (hc : 5*R/4 ≤ c)
    (hm : c ≤ max (4*R-5) (2-R)) (hu : c ≤ 8-2*R) (hw : c+w ≤ 7/2) :
    20/11 ≤ R ∧ R ≤ 32/13 ∧ w < R := by
  rcases le_max_iff.mp hm with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

#print axioms identity
#print axioms cap_three
#print axioms cap_two
#print axioms no_higher_Z
#print axioms no_higher_W
#print axioms derivative_cost
#print axioms unramified_two
#print axioms residual
end OddPerfect.SixThreefold
