import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite arithmetic and local identities used by binary-exits, third-copy,
and binary-variable. The infinite graph and the local model are inputs. -/

namespace OddPerfect.BinaryExits

theorem cancel_internal {overflow source target incoming : ℝ}
    (h : source + overflow = target + overflow) (hi : incoming ≤ target) :
    incoming ≤ source := by linarith

theorem positive_A {P Q R r γ : ℝ}
    (h : 2*R+8+γ ≤ Q) (hQ : Q = 2*P) (hm : P ≤ 2*R)
    (hP : P ≤ 10) (hr : 2*r ≤ γ)
    (hy : R/2 ≤ 1+r) : False := by linarith

theorem variable_range {P Q R l w : ℝ}
    (hq : 5*R < Q) (hp : Q ≤ 2*P) (h : 8*P-Q < 16*R)
    (hl : l = P-2*R) (hw : w = 2*P-Q) :
    R/2 < l ∧ l+w < R ∧ max (3*l+w/2) (R+w+l) < 2*R := by
  refine ⟨?_, ?_, max_lt ?_ ?_⟩ <;> linarith

theorem lower_p {P Q R : ℝ}
    (hq : 5*R < Q) (hm : 16*R ≤ 8*P-Q) :
    21*R < 8*P := by linarith

section Binary
variable {K : Type*} [CommRing K] [CharP K 2]

theorem extra_copy (z : K) (hz : z^5 = 1)
    (hf : z^4+z^3+z^2+z+1 = 0) :
    (z^4+z^2)^4+(z^4+z^2) = 1 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (z^11+z^6+z+z^3)*hz + hf +
    (2*z^14+3*z^12+2*z^10-1)*h2

theorem identity (p z b j : K)
    (hj : p*j = z^4+z^3+z^2+z+1) :
    p*(p+1+b*(1+z)*j) = p^2+p+b+b*z^5 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination b*(1+z)*hj + b*(z^4+z^3+z^2+z)*h2

theorem fourfold (p Z B H V D L E : K)
    (hh : H = p*V+Z^2*D)
    (hd : D = L*H+E)
    (hk : Z^2*(p*L+B*Z^3) = p^2+p+B) :
    H^2+H*V+B*V^2 =
      Z^2*E*V+Z^4*(D^2+(L*D+B*Z*V)*V) := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [hh] at hd ⊢
  linear_combination -V^2*hk+Z^2*V*hd+
    (p*V*Z^2*D+p*V^2*Z^2*L)*h2

theorem vanishing (p Z B L T J : K)
    (h : T = p+Z^2*L*T) (hl : Z^2*L = p+1+B*(1+Z)*J)
    (hb : B = T*(1+T)) :
    (1+T)*p = (1+T)*(T^2*(1+Z)*J) := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination -h-T*hl-T*(1+Z)*J*hb-
    (T^2*(1+T)*(1+Z)*J)*h2

end Binary
end OddPerfect.BinaryExits

#print axioms OddPerfect.BinaryExits.cancel_internal
#print axioms OddPerfect.BinaryExits.positive_A
#print axioms OddPerfect.BinaryExits.variable_range
#print axioms OddPerfect.BinaryExits.lower_p
#print axioms OddPerfect.BinaryExits.extra_copy
#print axioms OddPerfect.BinaryExits.identity
#print axioms OddPerfect.BinaryExits.fourfold
#print axioms OddPerfect.BinaryExits.vanishing

namespace OddPerfect.BinaryExits
theorem j_exception {Q R d P : ℝ} (hq : 3*Q = 16*R) (hd : 3*d = 4*R)
    (hj : P+d ≤ 4*R) (hw : Q < 2*P) : False := by linarith

theorem j_lower {R m a M : ℝ} (hm : m ≤ 4*R) (ha : a = 2*m-M)
    (hM : 5*R < M) : 2*(3*a-2*m) < 2*a-m := by linarith

theorem unit_w_bound {S w M m : ℝ} (hM : M < 6*S)
    (hm : M < 2*m) (hw : 2*w ≤ M-3*S) : 2*w < m := by linarith

theorem unit_w_from_a {S w M m : ℝ} (hM : 5*S < M)
    (hm : 3*m < 10*S) (hw : w ≤ 2*m-M) : 2*w < m := by linarith

theorem unit_w_from_l {S w M m y : ℝ} (hM : 5*S < M)
    (hm : M < 2*m) (hs : 0 < S) (hy : y < S)
    (hw : S+w ≤ 2*y) : 2*w < m := by linarith

end OddPerfect.BinaryExits

#print axioms OddPerfect.BinaryExits.j_exception
#print axioms OddPerfect.BinaryExits.j_lower
#print axioms OddPerfect.BinaryExits.unit_w_bound
#print axioms OddPerfect.BinaryExits.unit_w_from_a
#print axioms OddPerfect.BinaryExits.unit_w_from_l
