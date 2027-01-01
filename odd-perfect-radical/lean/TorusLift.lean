import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! The affine half-rotation in Section 3 of torus-descent.md.
Writing the displacement as exactly 2^(h-1) times an odd integer avoids
any division by two in the finite ring. The field input is not formalized. -/
namespace OddPerfect.TorusLift

def step (a b x : ℤ) : ℤ := a*x+b

theorem difference (a b : ℤ) (n : ℕ) (x y : ℤ) :
    (step a b)^[n] x - (step a b)^[n] y = a^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    unfold step at *
    rw [show a * (fun x => a*x+b)^[n] x + b - (a * (fun x => a*x+b)^[n] y + b) =
      a * ((fun x => a*x+b)^[n] x - (fun x => a*x+b)^[n] y) by ring, ih]
    ring

theorem double_step (a b : ℤ) (n : ℕ) :
    (step a b)^[n+n] 0 = (a^n+1)*(step a b)^[n] 0 := by
  rw [Function.iterate_add_apply]
  have e := difference a b n ((step a b)^[n] 0) 0
  rw [sub_zero] at e
  rw [sub_eq_iff_eq_add.mp e]
  ring

private theorem odd_square {a : ℤ} (h : a%2 = 1) : (a*a)%4 = 1 := by
  obtain ⟨u,rfl⟩ := Int.odd_iff.mpr h
  rw [show (2*u+1)*(2*u+1) = 4*(u^2+u)+1 by ring]
  omega

private theorem grow (a b : ℤ) (n : ℕ) (hn : 0 < n)
    (ha : a^n%4=1) (q : ℤ) (hq : Odd q) (he : (step a b)^[n] 0 = 4*q)
    (s : ℕ) : ∃ k : ℕ, 0 < k ∧ ∃ u : ℤ, Odd u ∧ (step a b)^[k] 0 = 2^(s+2)*u ∧ a^k%4=1 := by
  induction s with
  | zero => exact ⟨n,hn,q,hq,he,ha⟩
  | succ s ih =>
    obtain ⟨k,hk,u,hu,eh,ha'⟩ := ih
    have ht : Odd ((a^k+1)/2) := Int.odd_iff.mpr (by omega)
    refine ⟨k+k,by omega,_,hu.mul ht,?_,?_⟩
    · rw [double_step, eh, show s.succ+2=s+2+1 by omega, pow_succ]
      have ht' : a^k+1=2*((a^k+1)/2) := by omega
      conv_lhs => rw [ht']
      ring
    · rw [pow_add]
      exact odd_square (by omega)

private theorem move_point (u v : ℤ) (hu : Odd u) (s : ℕ) :
    ∃ x t : ℤ, Odd t ∧ u*x+v=2^s*t := by
  induction s with
  | zero =>
    by_cases h : Odd v
    · exact ⟨0,v,h,by ring⟩
    · refine ⟨1,u+v,?_,by ring⟩
      rw [Int.odd_iff] at *
      omega
  | succ s ih =>
    obtain ⟨x,t,ht,hx⟩ := ih
    have hodd : Odd ((t+u)/2) ∨ Odd ((t-u)/2) := by
      rw [Int.odd_iff] at ht hu
      simp only [Int.odd_iff]
      omega
    rcases hodd with h | h
    · refine ⟨x+2^s,_,h,?_⟩
      have e : 2*((t+u)/2)=t+u := by rw [Int.odd_iff] at ht hu; omega
      rw [pow_succ, mul_assoc, e]
      rw [show u*(x+2^s)+v=u*x+v+2^s*u by ring, hx]
      ring
    · refine ⟨x-2^s,_,h,?_⟩
      have e : 2*((t-u)/2)=t-u := by rw [Int.odd_iff] at ht hu; omega
      rw [pow_succ, mul_assoc, e]
      rw [show u*(x-2^s)+v=u*x+v-2^s*u by ring, hx]
      ring

theorem half_turn (a b : ℤ) (ha : a%8=3 ∨ a%8=5) (s : ℕ) :
    ∃ (n : ℕ) (x t : ℤ), 0 < n ∧ Odd t ∧ (step a b)^[n] x-x=2^(s+2)*t := by
  have hg : ∀ (n : ℕ), 0 < n → a^n%4=1 →
      ((step a b)^[n] 0)%8=4 →
      ∃ (k : ℕ) (x u : ℤ), 0 < k ∧ Odd u ∧ (step a b)^[k] x-x=2^(s+2)*u := by
    intro n hn hd hf
    obtain ⟨k,hk,u,hu,e,_⟩ := grow a b n hn hd ((step a b)^[n] 0/4)
      (Int.odd_iff.mpr (by omega)) (by omega) s
    exact ⟨k,0,u,hk,hu,by rwa [sub_zero]⟩
  have ho : a^2%4=1 := by rw [sq]; exact odd_square (by omega)
  have h2 : (step a b)^[2] 0=(a+1)*b := by
    rw [show 2=1+1 by rfl, double_step]; simp [step]
  rcases ha with h | h
  · by_cases hb : b%2=0
    · obtain ⟨x,t,ht,e⟩ := move_point ((a-1)/2) (b/2) (Int.odd_iff.mpr (by omega)) (s+1)
      refine ⟨1,x,t,by decide,ht,?_⟩
      simp only [Function.iterate_one, step]
      rw [show s+2=s+1+1 by omega, pow_succ]
      rw [show a*x+b-x = 2*((a-1)/2*x+b/2) by
            rw [show 2*((a-1)/2*x+b/2)=2*((a-1)/2)*x+2*(b/2) by ring,
                show 2*((a-1)/2)=a-1 by omega, show 2*(b/2)=b by omega]; ring, e]
      ring
    · apply hg 2 (by decide) ho
      rw [h2, Int.mul_emod, show (a+1)%8=4 by omega]
      omega
  · by_cases hb : b%4=0
    · obtain ⟨x,t,ht,e⟩ := move_point ((a-1)/4) (b/4) (Int.odd_iff.mpr (by omega)) s
      refine ⟨1,x,t,by decide,ht,?_⟩
      simp only [Function.iterate_one, step]
      rw [pow_add]
      rw [show a*x+b-x = 4*((a-1)/4*x+b/4) by
            rw [show 4*((a-1)/4*x+b/4)=4*((a-1)/4)*x+4*(b/4) by ring,
                show 4*((a-1)/4)=a-1 by omega, show 4*(b/4)=b by omega]; ring, e]
      ring
    · have hv : ((step a b)^[2] 0)%8 = (6*(b%8))%8 := by
        rw [h2, Int.mul_emod (a+1) b, show (a+1)%8=6 by omega]
      by_cases hb' : b%2=0
      · exact hg 2 (by decide) ho (by omega)
      · apply hg (2+2) (by decide) (by rw [pow_add]; exact odd_square (by omega))
        have he : a^2%8=1 := by rw [sq, Int.mul_emod, h]; decide
        rw [double_step, Int.mul_emod (a^2+1), hv, show (a^2+1)%8=2 by omega]
        omega

#print axioms difference
#print axioms double_step
#print axioms half_turn
end OddPerfect.TorusLift
