import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Some steps used in the single-pole disk, Laurent, and integer proofs.
No construction of the common curve or statement about all odd perfect numbers. -/
namespace OddPerfect.TwentyRefined

theorem exception {m M S a : ℝ}
    (hb : 3*M > 10*S+2*m) (hM : M ≤ 2*m) (hs : M < 6*S)
    (ha : a = 2*m-M) :
    5*S < M ∧ a < 2*S ∧ 0 < 3*S-M/2 ∧ 2*(3*S-M/2) < S := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem laurent_range {R P Q j : ℝ}
    (hr : 11 < 5*R) (hp : 2*P ≤ 6*R+1) (hq : Q ≤ 2*P)
    (h : 10*R+2*P < 3*Q) (hj : j = 4*R-P) :
    0 < j ∧ j < 3*R/2 ∧ max (j-R) (6*R-Q) < 2*j/3 := by
  refine ⟨?_, ?_, max_lt ?_ ?_⟩ <;> linarith

theorem monomial {R P Q j c : ℝ}
    (hr : 0 < R) (h : j < 3*R/2) (hl : c ≤ j-R ∨ c+2*R = 2*P-Q+2*j)
    (hj : j = 4*R-P) (hc : j = 2*c) :
    2*Q = 8*R+P := by
  rcases hl with h₁ | h₁ <;> linarith

section Binary
variable {K : Type*} [CommRing K] [CharP K 2]

theorem remainder (Y J D T : K) (hj : J = Y^2+D)
    (h : Y^4+Y^3+1+Y*J = J^2*T) :
    J^2*(T+1) = D^2+Y*D+1 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [hj] at h ⊢
  linear_combination -h + (Y^4+Y^3+Y^2*D)*h2

theorem constant_term (C D d J : K) (h : D*d = 1)
    (hc : C = D+1+d) (hj : J = D^2+D+d^2) :
    C*(D+1)^2 = 1+D*J := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [hc, hj]
  linear_combination (D-d)*h + (D^2+D+D*d+D)*h2

theorem complement (U X H L : K) (h : H*L = U)
    (hu : U = X^4+X^3+X^2+1) :
    X^3 ∣ L^2*(H^2+H+1) - (L^2+L+1+X^2*L) := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  refine ⟨X^5+X^3+X+L*(X+1), ?_⟩
  rw [show L^2*(H^2+H+1) = (H*L)^2+(H*L)*L+L^2 by ring, h, hu]
  linear_combination (X^7+X^6+X^5+X^4+X^3+X^2)*h2

end Binary

theorem integer_shift (D H B v : ℤ) :
    H*(1+H*D+B*(H*D)^2) - (B*D^2-D-(D-1)*v) =
    (H^2+H+1)*(D+B*D^2*(H-1)) + (1-D)*(H-v) := by ring

theorem norm_shift (a b H : ℤ) :
    a^2+a*b+b^2 = (a-b*H)*(a+b*H+b) + b^2*(H^2+H+1) := by ring

theorem sizes {R P Q x y w d : ℝ} (hw : w = 2*P-Q) (hd : d = 4*R-P-x)
    (h : R ≤ max (w+2*d) (d+y)) (ha : R ≤ 2*(w+2*d)) :
    (Q ≤ 7*R-2*x ∨ y ≥ P+x-3*R) ∧ 2*Q ≤ 15*R-4*x := by
  refine ⟨?_, by linarith⟩
  rcases le_max_iff.mp h with hx | hy
  · left
    linarith
  · right
    linarith

#print axioms exception
#print axioms laurent_range
#print axioms monomial
#print axioms remainder
#print axioms constant_term
#print axioms complement
#print axioms integer_shift
#print axioms norm_shift
#print axioms sizes
end OddPerfect.TwentyRefined
