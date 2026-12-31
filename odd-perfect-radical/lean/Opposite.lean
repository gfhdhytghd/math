import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! F7a. The signs in this file refer to the two roots modulo z only.
These identities do not assume a sign at either external supplier. -/

namespace OddPerfect.Opposite

theorem square {P w T L z C : ℤ} (hp : P = z*w-T)
    (hc : C*z = T^2-L)
    (hs : P^2 = L*(1+z+z^2+z^3+z^4+z^5+z^6)) (hz : z ≠ 0) :
    2*T*w-(C-L) = z*(w^2-L*(1+z+z^2+z^3+z^4)) := by
  rw [hp] at hs
  apply mul_left_cancel₀ hz
  linear_combination -hs - hc

theorem numerator (a L g C : ℤ) :
    let T := a*L+1
    let h := g+2
    2*T+C-L+g*(T+T*L-L) = g*a*L^2+(h*a-1)*L+h+C := by
  dsimp
  ring

theorem second (a L g C : ℤ) :
    a*(g*a*L^2+((g+2)*a-1)*L+g+2+C)-g*((a*L+1)^2-L)
    = (2*a^2-a+g*(a-1)^2)*L+g*(a-1)+2*a+a*C := by
  ring

theorem descend (a L g C n : ℤ) :
    let r := a*n-g*C
    let k := r*L-(g+2)*C+2*n
    (a*k+C-n)*L - (C*(C+g+2)-n) =
      n*((a*L+1)^2-L) - C*(g*a*L^2+((g+2)*a-1)*L+g+2+C) := by
  dsimp
  ring

theorem residual (n k h C : ℤ) :
    h^2*(C*(C+h)-n) - ((2*n-k)^2+h^2*(n-k)) =
      (h*C+k-2*n)*(h*C+2*n-k+h^2) := by
  ring

def q₂ (g n r k : ℤ) := g*(g+2)*k + (g+2-r)*n
def q₁ (g n r k : ℤ) :=
  (g+2)*r*(k-n)+g*k^2-(2*g-1)*k*n-(g+4)*n^2
def q₀ (n r k : ℤ) := r*(k-n)^2+(2*n-k)*n^2

theorem eliminate (g n r k C : ℤ) :
    q₂ g n r k*C^2+q₁ g n r k*C+q₀ n r k =
     ((g*C+r)*k+n*(C-n))*((g+2)*C+k-2*n)-n*r*(C*(C+g+2)-n) := by
  unfold q₂ q₁ q₀
  ring

theorem nonzero (n r k H : ℤ) (hn : n%3=0) (hr : r%3=1) (hk : k%3=1) :
    q₀ n r k ≠ 0 ∧ (2*n-k)^2+(3*H)^2*(n-k) ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, n=3*t := ⟨n/3, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, r=3*v+1 := ⟨r/3, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, k=3*s+1 := ⟨k/3, by omega⟩
  have h1 : 3 ∣ q₀ n r k - 1 := by
    refine ⟨v*(k-n)^2+(s-t)*(k-n+1)+(2*n-k)*3*t^2,?_⟩
    unfold q₀
    rw [ht,hv,hs]
    ring
  have h2 : 3 ∣ (2*n-k)^2+(3*H)^2*(n-k)-1 := by
    refine ⟨(2*t-s)*(2*n-k-1)+3*H^2*(n-k),?_⟩
    rw [ht,hs]
    ring
  omega

theorem exceptional (g n r k C : ℝ) (x : ℝ) (hx : k=n*x) :
    ((g+2)*r*(k-n)+g*k^2-(2*g-1)*k*n-(g+4)*n^2)*C+
        (r*(k-n)^2+(2*n-k)*n^2)
      = n*(r*((g+2)*C*(x-1)+n*(x-1)^2) +
         n*(C*(g*(x-1)^2-2*g+x-4)+n*(2-x))) := by
  rw [hx]
  ring

#print axioms square
#print axioms numerator
#print axioms second
#print axioms descend
#print axioms residual
#print axioms eliminate
#print axioms nonzero
#print axioms exceptional
end OddPerfect.Opposite
