import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Identities for the two square rows in F7a

The hypotheses retain a signed second root. The height inequalities
are separate from the identities and the final parity test.
-/

namespace OddPerfect.Shift

theorem signed {B J z k U V : ℤ}
    (hx : U^2+3=4*B*z) (hy : V^2+3=4*J*z^2)
    (hv : V=U+2*k*z) (hz : 0 < z) :
    (J-k^2)*z=k*U+B := by
  apply mul_left_cancel₀ (show (4:ℤ)*z ≠ 0 by omega)
  linear_combination hx - hy + (V+U+2*k*z)*hv

theorem remainders {B J z k U m : ℤ}
    (hx : U^2+3=4*B*z) (hm : m*z=k*U+B) (hj : J=k^2+m) :
    (m*U-4*B*k)*z=B*U-3*k ∧
    (4*B*J-2*m*B-m^2*z)*z=B^2+3*k^2 := by
  constructor
  · linear_combination U*hm + k*hx
  · linear_combination 4*B*z*hj - (m*z-B+k*U)*hm - k^2*hx

theorem coefficient {B J z b m : ℤ}
    (hb : m^2*z=4*B*J-2*m*B-b) (hc : b*z=B^2+3*(J-m)) :
    m^3*z^2 = B*J*(4*m*z-8*B) + (3*m*B+2*b)*B-3*m*J+3*m^2 := by
  linear_combination (m*z-2*B)*hb - m*hc

theorem square_shift {u z B m k a : ℤ}
    (hu : B*z=u^2+u+1) (ha : m*(2*u+1)=4*B*k+a) :
    4*m*z*B*(u+1) = (8*k*B+2*a+6*m)*u^2+8*m*u+4*m := by
  linear_combination 4*m*(u+1)*hu + 2*u^2*ha

def error (m H z k B : ℤ) : ℤ := m^3*H-4*m*(z+1)-8*k+8*B

theorem positive_branch {m H z k B : ℤ}
    (hm : m%3=1) (hz : z%3=1) (hk : k%3=0)
    (hb : B%3=1) (hh : H%3≠0) :
    error m H z k B ≠ 0 := by
  intro he
  obtain ⟨a,ha⟩ : ∃ a : ℤ, m = 3*a+1 := ⟨m/3, by omega⟩
  obtain ⟨b,hb'⟩ : ∃ b : ℤ, B = 3*b+1 := ⟨B/3, by omega⟩
  obtain ⟨c,hc⟩ : ∃ c : ℤ, z = 3*c+1 := ⟨z/3, by omega⟩
  obtain ⟨d,hd⟩ : ∃ d : ℤ, k = 3*d := ⟨k/3, by omega⟩
  have hdiv : 3 ∣ error m H z k B - H := by
    refine ⟨H*a*(m^2+m+1)-4*m*c-8*a-8*d+8*b, ?_⟩
    unfold error
    rw [ha,hb',hc,hd]
    ring
  omega

theorem tiny_even {m H z k B : ℤ}
    (hh : 2 ∣ H) (hl : -2 < error m H z k B)
    (hu : error m H z k B < 2) : error m H z k B = 0 := by
  obtain ⟨T,hT⟩ := hh
  have he : 2 ∣ error m H z k B := by
    refine ⟨m^3*T-2*m*(z+1)-4*k+4*B,?_⟩
    unfold error
    rw [hT]
    ring
  omega

#print axioms signed
#print axioms remainders
#print axioms coefficient
#print axioms square_shift
#print axioms positive_branch
#print axioms tiny_even

end OddPerfect.Shift
