import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Arithmetic used by constant-disks.md and main-units.md.
The local factorization and the countable summation are inputs. -/
namespace OddPerfect.MainUnits

theorem disk_five {m s j : ℝ} (h : j = 4*s-m)
    (hr : j ≤ 4*(j-2*s)) : 3*m ≤ 4*s := by linarith

theorem disk_seven {m s j : ℝ} (h : j = 6*s-m)
    (hr : j ≤ 6*(j-3*s)) : 5*m ≤ 12*s := by linarith

theorem disk_seven_two {m s j : ℝ} (h : j = 6*s-m)
    (hr : j ≤ 3*(j-2*s)) : m ≤ 3*s := by linarith

theorem disk_eleven {m s j : ℝ} (h : j = 10*s-m)
    (hr : j ≤ 10*(j-4*s)) : 9*m ≤ 50*s := by linarith

theorem disk_eleven_three {m s j : ℝ} (h : j = 10*s-m)
    (hr : j ≤ 10*(j-3*s)) : 3*m ≤ 20*s := by linarith

theorem square_charge {M x v G : ℝ}
    (hb : 2*x-G ≤ 4*M*v) : x-G/2 ≤ 2*M*v := by linarith

theorem degree_margin {R s r P : ℝ}
    (hs : 2 ≤ s) (hp : R+s+r ≤ P) (hn : 0 ≤ r)
    (hr : r ≤ 3*R-s) (hu : r ≤ s+2-R) : 2*max 1 r < P := by
  rcases le_total 1 r with t | t
  · rw [max_eq_right t]
    rcases lt_or_ge R s with h | h <;> linarith
  · rw [max_eq_left t]
    linarith

theorem high_bound {P R r : ℝ} (hh : 2*r < P)
    (h : P ≤ 2*max R r) : P ≤ 2*R := by
  rcases le_total R r with t | t
  · rw [max_eq_right t] at h
    linarith
  · rw [max_eq_left t] at h
    exact h

theorem two_entrances {P R s r : ℝ} (hs : R < 2*s) (hn : 0 ≤ r)
    (hp : R+s+r ≤ P) (hu : P ≤ R+(R+r)/2) : False := by linarith

theorem single_entrance {P R s r : ℝ} (hs : 0 < s)
    (hp : R+s+r ≤ P) (hu : P ≤ R+r) : False := by linarith

theorem repeat_bound {s R r x : ℝ} (hs : 2 ≤ s) (hn : 0 ≤ r)
    (hr : s+r ≤ R) (hu : x ≤ 1+r) (hx : 2*R ≤ x) : False := by linarith

#print axioms disk_five
#print axioms disk_seven
#print axioms disk_seven_two
#print axioms disk_eleven
#print axioms disk_eleven_three
#print axioms square_charge
#print axioms degree_margin
#print axioms high_bound
#print axioms two_entrances
#print axioms single_entrance
#print axioms repeat_bound
end OddPerfect.MainUnits
