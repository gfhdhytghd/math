import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Local and aggregate inequalities from eleven-clusters.md.
The existence of the common curve and the polynomial divisibilities are inputs. -/

namespace OddPerfect.Eleven

theorem derivative {R P a n k L : ℝ} (hp : R + 2 < 4 * P / 5)
    (hl : 0 ≤ L) (hr : 10 * k * a ≤ n * P) (hn : 0 < n)
    (hs : 9 * P / 10 - k * a / n ≤ R + 2 - L) : False := by
  have h : k * a / n ≤ P / 10 := (div_le_iff₀ hn).mpr (by linarith)
  linarith

theorem local_p {s r l : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (h : 11 ≤ 2*s+r ∨ 2*s+r ≤ l) :
    22 - 4*s - 2*r ≤ 9*l := by
  rcases h with ha | ha <;> linarith

theorem local_w {b r c : ℝ} (hb : 1 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (h : b ≤ r ∨ 11 ≤ b+c-r) :
    (11-b-c)/10 ≤ min r b := by
  apply le_min
  · rcases h with ha | ha <;> linarith
  · linarith

theorem orders {r s l : ℕ} (hr : s ≤ r+1)
    (h : l % 11 = (r+2*s) % 11) :
    6*s ≤ 3*l + 7*r + r % 11 := by
  omega

theorem first_bound {P R ρ Δ : ℝ} (hd : 9*Δ ≥ 22*ρ-2*P/5-2)
    (hr : R/11 ≥ P/11-ρ) : 2*(4*P/5-R-1)/9 ≤ Δ := by
  linarith

theorem second_bound {P R ρ τ Δ : ℝ} (hr : ρ ≤ 4*R/121)
    (ht : P/10-ρ ≤ τ) (hd : (11*τ-1-R)/10 ≤ Δ) :
    11*P/100 - 3*R/22 - 1/10 ≤ Δ := by
  linarith

theorem example_three {P : ℝ}
    (h : min (2*(4*P/5-3-1)/9) (11*P/100-3*3/22-1/10) ≤ 6*3+1-2*P) :
    P ≤ 21460/2321 := by
  rcases min_le_iff.mp h with ha | ha <;> linarith

theorem separable {P R t r a l : ℝ} (hr : r ≤ t)
    (ha : 10*t + a ≤ R) (hl : P/5 - l ≤ 7*r/3 + a/3)
    (hd : 1-t+l ≤ 6*R+1-2*P) : 33*P ≤ 95*R := by
  linarith

#print axioms derivative
#print axioms local_p
#print axioms local_w
#print axioms orders
#print axioms first_bound
#print axioms second_bound
#print axioms example_three
#print axioms separable

end OddPerfect.Eleven
