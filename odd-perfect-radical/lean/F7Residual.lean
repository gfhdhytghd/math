import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integer identities for the F7b residual cases. -/

namespace OddPerfect.F7Residual

theorem liftOne {z B u : ℤ} (hf : u^2+u+1=B*z^3) :
    (2*u+1)^2=4*B*z^3-3 := by
  linear_combination 4*hf

theorem product {z B U : ℤ} (I : ℤ) (hu : U^2=4*B*z^3-3) :
    let P := B*I^2-z
    (4*I*U-8*z^2-4*P*z+P^2)*(4*I*U+8*z^2+4*P*z-P^2)
       = 8*z*P^3-P^4-48*I^2 := by
  dsimp
  linear_combination 16*I^2*hu

theorem difference (I P z T L : ℤ) :
    let K := I*(P-2)-2
    2*z*(4*L-K^2+3*I^2*T) =
      3*I^2*(2*z*T-P^3)-(2*z*(K^2-4*L)-3*I^2*P^3) := by
  dsimp
  ring

theorem nonzero (I L P T : ℤ) (hl : L % 3 = 1)
    (hi : I % 3 = 2) (hp : P % 3 = 0) :
    4*L-(I*(P-2)-2)^2+3*I^2*T ≠ 0 := by
  obtain ⟨u,hu⟩ : ∃ u, I=3*u-1 := ⟨I/3+1, by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, P=3*v := ⟨P/3, by omega⟩
  have h : 3 ∣ (I*(P-2)-2)^2 := by
    refine ⟨(u*(P-2)-v)*(I*(P-2)-2), ?_⟩
    rw [hu,hv]
    ring
  rw [mul_assoc (3 : ℤ) (I^2) T]
  omega

theorem noLCopy (a L x : ℤ) :
    (a*(x*L)+1)^2-x*L-(x^2+x+1)
      = x*(((a*L)^2-1)*x+(2*a*L-L-1)) := by
  ring

theorem strictGap (x W D : ℤ) (h₁ : 2 ≤ W) (h₂ : W < x)
    (h₃ : W ≤ D) :
    (W^2-1)*x+D < (x^2+x+1)*D := by
  have h : W^2-1 < (x+1)*D := by nlinarith
  have h' := mul_lt_mul_of_pos_right h (show 0 < x by omega)
  linarith

theorem signNorm (U J k z : ℤ) :
    (J-k^2)*z^2-3 =
      J*z^2-(U^2+3)+(U+(k*z))*(U-(k*z)) := by
  ring

theorem oppositeNorm (m b u : ℤ) :
    m^2+3*b*m+9*b^2 =
    (m-3*b*u)*(m+3*b*u+3*b)+9*b^2*(u^2+u+1) := by
  ring

theorem returnModSquare (c S : ℤ) :
    (1+S)^2+c*(1+S)+c^2 = (c^2+c+1)+S*(c+2)+S^2 := by
  ring

theorem fifthBetween (R : ℤ) (h : 4 ≤ R) :
    (8*R^2+4*R+3)^2 < 64*(R^4+R^3+R^2+R+1) ∧
    64*(R^4+R^3+R^2+R+1) < (8*R^2+4*R+4)^2 := by
  constructor
  · linarith
  · nlinarith

#print axioms OddPerfect.F7Residual.liftOne
#print axioms OddPerfect.F7Residual.product
#print axioms OddPerfect.F7Residual.difference
#print axioms OddPerfect.F7Residual.nonzero
#print axioms OddPerfect.F7Residual.noLCopy
#print axioms OddPerfect.F7Residual.strictGap
#print axioms OddPerfect.F7Residual.signNorm
#print axioms OddPerfect.F7Residual.oppositeNorm
#print axioms OddPerfect.F7Residual.returnModSquare
#print axioms OddPerfect.F7Residual.fifthBetween

end OddPerfect.F7Residual
