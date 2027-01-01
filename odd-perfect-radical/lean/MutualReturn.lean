import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Estimates in three-maximum.md and basic identities from three-return.md. -/
namespace OddPerfect.MutualReturn

theorem six_shares (j : ℕ) (hj : j ≤ 6) :
    (2 : ℝ)*(167/100)^2 * 10^17 < 3^(52-2*j) := by
  have hx : (3 : ℝ)^40 ≤ 3^(52-2*j) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hx ⊢
  linarith

theorem single_payment {p x : ℝ} (hp : 3^26 < p)
    (hx : 0 ≤ x) (hf : 0.85*p ≤ x^2+x+1) : 0.849*p < x^2 := by
  by_contra! h
  have a : x ≤ 0.001*p-1 := by
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp)]
  nlinarith [sq_nonneg (x-2000)]

theorem two_steps {p T v : ℝ} (hb : 3^26 < p)
    (ht : 2.74*p < T) (hv : T - 0.337*p ≤ v) :
    2.4*p < v ∧ 2*T+1 < 3*v := by
  constructor <;> linarith

theorem close_to_max {p v x : ℝ} (hp : 0 < p) (hv : 2.4*p < v)
    (hx : 1 ≤ x) (h : v*x < 1/10^19*p^2) :
    x+1 < 1/10^19*p := by
  apply lt_of_mul_lt_mul_left _ hp.le
  nlinarith

theorem residue {w x y : ℤ} (hx : x % 3 = 2) (hw : w % 3 = 1)
    (hy : y % 3 = 1) (hd : -y < w-x) (hd' : w-x < 2*y)
    (hs : 0 < w+x+1) (hs' : w+x+1 < 2*y)
    (h : y ∣ w-x ∨ y ∣ w+x+1) : w = y-x-1 := by
  have pos : 0 < y := by omega
  rcases h with ⟨k,hk⟩ | ⟨k,hk⟩
  · have ha : -1 < k := by nlinarith
    have hb : k < 2 := by nlinarith
    have choices : k = 0 ∨ k = 1 := by omega
    rcases choices with h0 | h1
    · rw [h0,mul_zero] at hk
      omega
    · rw [h1,mul_one] at hk
      omega
  · have ha : 0 < k := by nlinarith
    have hb : k < 2 := by nlinarith
    have : k = 1 := by omega
    rw [this,mul_one] at hk
    omega

theorem climb {p y w z : ℝ} (hp : 0 < p) (hy : 0.86*p ≤ y)
    (hw : y - 1/10^19*p < w) (hz : 1.49*w < z) :
    0.85*p < w ∧ 1.48*y < z := by
  constructor <;> linarith

theorem pair_transport {x y : ℤ} (h : x^2+x+y^2+y+1=5*x*y) :
    let z := 5*y-x-1
    y^2+y+z^2+z+1=5*y*z := by
  dsimp
  linear_combination h

theorem root_discriminant {u v : ℝ} (h : u*v = 4/7) :
    1-4*u*v = -9/7 := by linarith

theorem root_distances {u v : ℝ} (h : u = v ∨ min u v = 1) :
    (u+v=2 → u=1 ∧ v=1) ∧ (u+v=1 → u=1/2 ∧ v=1/2) := by
  rcases h with he | he
  · constructor <;> intro <;> constructor <;> linarith
  · have a := min_le_left u v
    have b := min_le_right u v
    constructor <;> intro <;> constructor <;> linarith

#print axioms six_shares
#print axioms single_payment
#print axioms two_steps
#print axioms close_to_max
#print axioms residue
#print axioms climb
#print axioms pair_transport
#print axioms root_discriminant
#print axioms root_distances
end OddPerfect.MutualReturn
