import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra on the residue field and degree comparisons from six-local-three.
The selection of a disk and divisibilities before reduction are hypotheses. -/

namespace OddPerfect.SixLocal

section
variable {K : Type*} [CommRing K] [CharP K 3]

theorem conic (D : K) :
    (D*(D-1)^2)^2 + (D-1)*(D*(D-1)^2) + 1 =
      1 - D + D^2 - D^3 + D^4 - D^5 + D^6 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (-D^5+2*D^4-2*D^3+D^2)*h3

theorem short_remainder (Z : K) :
    (1+Z+Z^2+Z^3+Z^4)^2 =
    1+2*Z+Z^3+2*Z^4+Z^5+Z^6*(2*Z+Z^2) := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (Z^6+Z^5+Z^4+Z^3+Z^2)*h3

omit [CharP K 3] in
theorem cubic {D H W V c : K}
    (h : H^2+(1-D)*H+1 = c*V)
    (hu : V = -1-D*W) (hw : W*H = (D-1)^2) :
    H^3-D*H^2+H^2+(1+c)*H+c*D*(D-1)^2 = 0 := by
  linear_combination H*h+c*H*hu-c*D*hw

theorem line_term (a D c : K) :
    (a*(D-1))^3-D*(a*(D-1))^2+(a*(D-1))^2+
       (1+c)*(a*(D-1))+c*D*(D-1)^2 =
    (a^3-a^2+c)*D^3+c*D^2+((1+c)*a+c)*D+(a^2-a^3-(1+c)*a) := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination ((-a^3+a^2-c)*D^2+(a^3-a^2)*D)*h3
end

theorem conic_degree {m w d : ℝ}
    (hd : d = 5*w-m) (h : 4*w ≤ m) (hS : w+d ≤ 2*d) :
    m = 4*w ∧ d = w := by constructor <;> linarith

theorem disk_unit {m w l : ℝ}
    (hm : m ≤ 6*w) (hw : 0 < w) (hl : m+3*w ≤ 4*l)
    (h : 3*w < l ∨ m < w+(4*l-3*w)/3) : m < 2*l := by
  rcases h with h | h <;> linarith

theorem disk_large {m w l t : ℝ}
    (h : m+3*w ≤ 4*l) (hw : m < 4*w) (ht : m ≤ 4*t) :
    2*m-t < 4*l := by linarith

theorem disk_square {m w l t : ℝ}
    (h : m+3*w ≤ 4*l) (hw : m ≤ 6*w) (ht : m ≤ 2*t)
    (he : m = 2*t → m = 6*w → False) : 2*m-t < 4*l := by
  by_contra! h'
  exact he (by linarith) (by linarith)

theorem subdisk {n s v j : ℝ}
    (hn : 0 < n) (hv : n ≤ 6*v) (h : n+3*v ≤ 4*s)
    (hj : 5*s ≤ 8*s-3*n+3*j) : 2*n-j < 4*s := by linarith

theorem window {Q R γ r : ℝ}
    (hQ : 2*R+4+γ ≤ Q) (h : Q < 4*R)
    (hR : R < 3) (hg : 7/10 ≤ γ) (hr : 2*r ≤ γ) :
    47/20 < R ∧ γ < 2*R-4 ∧ r < R-2 ∧ R-2 < 1 ∧
      γ < 2*R/3 ∧ (R/2+7/20 ≤ γ → 29/10 < R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> linarith

#print axioms conic
#print axioms short_remainder
#print axioms cubic
#print axioms line_term
#print axioms conic_degree
#print axioms disk_unit
#print axioms disk_large
#print axioms disk_square
#print axioms subdisk
#print axioms window
end OddPerfect.SixLocal
