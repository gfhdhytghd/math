import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Local calculations for the rotation lemma and the decic reflection argument.
The orbit description, polynomial divisibilities and height inputs are external. -/

namespace OddPerfect.TenCircles

theorem smaller_row {P Q R r y : ℝ}
    (hQ : 2*R+8+2*r ≤ Q) (hP : P ≤ 10) (h : 2*Q ≤ 8*R+P)
    (hy : y ≤ 1+r) : y ≤ R-1/2 := by linarith

theorem centered_range {P Q R r y : ℝ}
    (hR : 11 < 5*R) (hQ : 2*R+8+2*r ≤ Q)
    (hP : P ≤ 10) (hpq : Q ≤ 2*P) (h : R ≤ y) (hy : y ≤ 1+r) :
    4*R+6 ≤ Q ∧ 2*R+3 ≤ P ∧ R ≤ 7/2 ∧ 6 < P ∧ 8*R < 3*P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem orbit_ratio {P R m l : ℝ}
    (hl : 0 < l) (hR : 0 < R)
    (h : 8*R < 3*P) (hs : l*P ≤ 4*R*m) : 2*l < 3*m := by
  by_contra! hh
  have h1 := mul_lt_mul_of_pos_left h hl
  have h2 := mul_le_mul_of_nonneg_left hh (le_of_lt hR)
  linarith

theorem dense_modes {l : ℝ} (hl : 31 ≤ l) :
    2*l/3 < 9*(l-1)/10 := by linarith

theorem reflection_bound {M P Q R δ ω : ℝ} (h1 : 2*M ≤ 6*R+1) (h2 : M ≤ 10)
    (hQ : 4*R+6 ≤ Q) (hd : δ = M-P) (hw : ω = 2*P-Q) :
    4*δ+2*ω < R := by linarith

section Algebra

variable {K : Type*} [CommRing K]

def resultant (x y b c : K) : K :=
  (x^2*c-y^2*b)^2-x*y*(x-y)*(x*c-y*b)

theorem eliminate (x y b c d : K)
    (hx : d^2*x^2+d*x+b = 0) (hy : d^2*y^2+d*y+c = 0) :
    resultant x y b c = 0 := by
  have hb : b = -(d^2*x^2+d*x) := by linear_combination hx
  have hc : c = -(d^2*y^2+d*y) := by linear_combination hy
  rw [hb, hc, resultant]
  ring

theorem two_squares (x y b c : K) :
    4*resultant x y b c =
      (2*(x^2*c-y^2*b)-y*(x-y))^2+(4*b-1)*(y*(x-y))^2 := by
  rw [resultant]
  ring

theorem diff_moments (s u v c a b : K)
    (h1 : u = s-c*a) (h2 : v = s-c*b)
    (h3 : u^2+c*b = v^2+c*a) (h4 : u^3+c*a = v^3+c*b) :
    (u-v)*(u+v+1) = 0 ∧ (u-v)*(u^2+u*v+v^2-1) = 0 := by
  constructor
  · linear_combination h3 + h1 - h2
  · linear_combination h4 - h1 + h2

end Algebra

theorem moments {K : Type*} [Field K] (u v : K) (h : u ≠ v)
    (h1 : (u-v)*(u+v+1) = 0)
    (h2 : (u-v)*(u^2+u*v+v^2-1) = 0) :
    u*v = 0 := by
  have hu := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h)
  have hv := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h)
  linear_combination (u+v-1)*hu - hv

theorem real_reflection {x y b c : ℝ} (hy : y ≠ 0) (hb : 1 < b)
    (he : resultant x y b c = 0) : x = y ∧ b = c := by
  have h := two_squares x y b c
  rw [he] at h
  have hpos : 0 < 4*b-1 := by linarith
  have hxy : x = y := by
    by_contra hne
    have hs := sq_pos_of_ne_zero (mul_ne_zero hy (sub_ne_zero.mpr hne))
    have ht := mul_pos hpos hs
    linarith [sq_nonneg (2*(x^2*c-y^2*b)-y*(x-y))]
  subst x
  have hzero : (y^2*(c-b))^2 = 0 := by
    unfold resultant at he
    linear_combination he
  have : c-b = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hzero)).resolve_left (pow_ne_zero 2 hy)
  exact ⟨rfl, (sub_eq_zero.mp this).symm⟩

end OddPerfect.TenCircles

#print axioms OddPerfect.TenCircles.smaller_row
#print axioms OddPerfect.TenCircles.centered_range
#print axioms OddPerfect.TenCircles.orbit_ratio
#print axioms OddPerfect.TenCircles.dense_modes
#print axioms OddPerfect.TenCircles.reflection_bound
#print axioms OddPerfect.TenCircles.eliminate
#print axioms OddPerfect.TenCircles.two_squares
#print axioms OddPerfect.TenCircles.diff_moments
#print axioms OddPerfect.TenCircles.moments
#print axioms OddPerfect.TenCircles.real_reflection
