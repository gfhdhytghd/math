import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The endpoint equality from integer abc

This file checks the integer obstruction in e6-abc `4. The two size
conditions follow from the abundance expansion and the exponents of
W, X, H. No estimate for a radical is implicit in either condition.
-/

namespace OddPerfect.Abundance

private theorem zero_of_small {r s : ℤ} (h : r ∣ s) (hsmall : |s| < |r|) : s = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hsmall

theorem obstruction (C D a d L S : ℤ)
    (hC : C ≠ 0) (hD : D ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (hS : S = D * L^2 - C * d^3)
    (hfirst : |D * (d*L - a^2)^2 - C*d^5 - D*a^4| < |d|)
    (hsecond : |4*D*a^4*S| < |d^2|) : False := by
  have hid : D * (d*L - a^2)^2 - C*d^5 - D*a^4 = d * (d*S - 2*D*a^2*L) := by
    rw [hS]
    ring
  rw [hid] at hfirst
  have hzero := zero_of_small (dvd_mul_right d (d*S - 2*D*a^2*L)) hfirst
  have h1 := (mul_eq_zero.mp hzero).resolve_left hd
  have hdiv : d^2 ∣ 4*D*a^4*S := by
    refine ⟨S^2 - 4*C*D*a^4*d, ?_⟩
    linear_combination 4*D*a^4*hS - (d*S + 2*D*a^2*L)*h1
  have h2 := zero_of_small hdiv hsecond
  have hs : S = 0 := (mul_eq_zero.mp h2).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide) hD) (pow_ne_zero _ ha))
  rw [hs, mul_zero, zero_sub, neg_eq_zero] at h1
  have hL := (mul_eq_zero.mp h1).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide) hD) (pow_ne_zero _ ha))
  rw [hs, hL, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub] at hS
  exact (mul_ne_zero hC (pow_ne_zero 3 hd)) (neg_eq_zero.mp hS.symm)

#print axioms obstruction

end OddPerfect.Abundance
