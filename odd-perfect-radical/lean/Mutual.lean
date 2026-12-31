import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Arithmetic in three-mutual.md. Graph and size assumptions are explicit.
-/
namespace OddPerfect.Mutual

theorem norm_identity (a b s : ℤ) :
    (a*s+b)*(a*s^2+b) =
      a^2-a*b+b^2+(s^2+s+1)*(a^2*(s-1)+a*b) := by
  ring

theorem residue {a b p s : ℤ} (hf : p ∣ s^2+s+1) (he : p ∣ a*s+b) :
    p ∣ a^2-a*b+b^2 := by
  have h := dvd_mul_of_dvd_left he (a*s^2+b)
  rw [norm_identity] at h
  exact (dvd_add_left (dvd_mul_of_dvd_left hf _)).mp h

theorem norm_separation {a b p : ℝ} (hp : 0 < p)
    (ha : a^2 < p/4) (hb : b^2 < p/4) (hn : b ≠ 0) :
    0 < a^2-a*b+b^2 ∧ a^2-a*b+b^2 < p := by
  constructor
  · nlinarith [sq_nonneg (2*a-b), sq_pos_of_ne_zero hn]
  · nlinarith [sq_nonneg (a+b)]

theorem eliminate_pair {p s t u d e : ℤ}
    (ht : 5*t-u-1=d*p) (hu : 5*u-t-1=e*s) :
    24*t = 5*d*p+e*s+6 := by
  linear_combination 5*ht+hu

theorem two_powers {t u p : ℝ} (hp : 0 < p)
    (hu : 7.58*p < u) (hu' : u < 7.67*p)
    (ht : 4.19*p < t) (ht' : t < 4.25*p) (hl : 10^6 < p) :
    3*t^2 < u^2+u+1 ∧ u^2+u+1 < 4*t^2 := by
  constructor
  · nlinarith
  · nlinarith

theorem provider_cost (j : ℕ) (hj : j ≤ 4) :
    (2 : ℝ)*(167/100)^2 * 10^19 < 3^(52-2*j) := by
  have hx : (3 : ℝ)^44 ≤ 3^(52-2*j) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hx ⊢
  linarith

end OddPerfect.Mutual

#print axioms OddPerfect.Mutual.norm_identity
#print axioms OddPerfect.Mutual.residue
#print axioms OddPerfect.Mutual.norm_separation
#print axioms OddPerfect.Mutual.eliminate_pair
#print axioms OddPerfect.Mutual.two_powers
#print axioms OddPerfect.Mutual.provider_cost
