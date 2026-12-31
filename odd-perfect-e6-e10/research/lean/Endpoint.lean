import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The strict degree bound for the sextic 13 row

The inputs below are polynomial identities and divisibilities on a common
rational parameter. No passage from a sequence of integers to this parameter
is asserted here. In particular, none of the conjectural geometric inputs
are formalized. Natural degrees are unnormalized throughout.
-/

open Polynomial

namespace OddPerfect.Sextic

/-- Twice the expression `L` of the notes when `u = 2*p+1` and `d = 4*A+3`. -/
noncomputable def bracket (u d : ℝ[X]) : ℝ[X] :=
  d * derivative u + d * derivative u - u * derivative d

private lemma euler_degree (p : ℝ[X]) :
    (derivative p * X).natDegree ≤ p.natDegree := by
  by_cases h : derivative p = 0
  · simp [h]
  rw [natDegree_mul_X h]
  exact natDegree_derivative_lt (derivative_ne_zero.mp h)

private lemma euler_coeff (p : ℝ[X]) :
    (derivative p * X).coeff p.natDegree = p.leadingCoeff * (p.natDegree : ℝ) := by
  rw [← coeff_natDegree]
  generalize p.natDegree = n
  cases n with
  | zero => simp
  | succ n => rw [coeff_mul_X, coeff_derivative, Nat.cast_succ]

private lemma bracket_X (u d : ℝ[X]) :
    bracket u d * X =
    (derivative u * X) * d + (derivative u * X) * d - u * (derivative d * X) := by
  unfold bracket
  ring

/-- The coefficient of the candidate top degree remains nonzero even when
`d` is constant. This also proves that the bracket itself is nonzero. -/
lemma bracket_degree (u d : ℝ[X]) (hu : u ≠ 0) (hd : d ≠ 0)
    (hgap : d.natDegree < 2 * u.natDegree) :
    bracket u d ≠ 0 ∧ (bracket u d).natDegree + 1 = u.natDegree + d.natDegree := by
  have hc : (bracket u d * X).coeff (u.natDegree + d.natDegree) ≠ 0 := by
    rw [bracket_X, coeff_sub, coeff_add,
      coeff_mul_add_eq_of_natDegree_le (euler_degree u) le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree d),
      euler_coeff, euler_coeff, coeff_natDegree, coeff_natDegree]
    have h' : (d.natDegree : ℝ) < 2 * (u.natDegree : ℝ) := by exact_mod_cast hgap
    convert mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hu)
      (leadingCoeff_ne_zero.mpr hd)) (sub_ne_zero.mpr (ne_of_gt h')) using 1
    ring
  have hn : bracket u d ≠ 0 := by
    intro h
    simp [h] at hc
  refine ⟨hn, ?_⟩
  rw [← natDegree_mul_X hn]
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hc)
  rw [bracket_X]
  have h₁ := natDegree_mul_le_of_le (euler_degree u) (le_refl d.natDegree)
  have h₂ := natDegree_mul_le_of_le (le_refl u.natDegree) (euler_degree d)
  exact (natDegree_sub_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le h₁ h₁)) h₂)

/-- No coprimality is required, even when `W` and `H` share roots. -/
lemma bracket_dvd (u d W H : ℝ[X]) (hdvd : W^3 * H^2 ∣ u^2 + d) :
    W^2 * H ∣ bracket u d := by
  have heq : bracket u d = bracket u (u^2 + d) := by
    simp only [bracket, pow_two, derivative_add, derivative_mul]
    ring
  rw [heq]
  obtain ⟨b, hb⟩ := hdvd
  rw [hb]
  have h₁ : W^2 * H ∣ W^3 * H^2 * b := ⟨W * H * b, by ring⟩
  have h₂ : W^2 * H ∣ derivative (W^3 * H^2 * b) := by
    refine ⟨3 * derivative W * H * b + 2 * W * derivative H * b +
      W * H * derivative b, ?_⟩
    simp only [pow_succ, pow_zero, derivative_one, derivative_mul]
    ring
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₁ _))
    (dvd_mul_of_dvd_right h₂ _)

theorem strict_degree (u d W H : ℝ[X]) (hu : u ≠ 0) (hd : d ≠ 0)
    (hgap : d.natDegree < 2 * u.natDegree) (hdvd : W^3 * H^2 ∣ u^2 + d) :
    2 * W.natDegree + H.natDegree + 1 ≤ u.natDegree + d.natDegree := by
  obtain ⟨hn, hb⟩ := bracket_degree u d hu hd hgap
  have h := bracket_dvd u d W H hdvd
  have hw : W ≠ 0 := by
    intro hz
    simp [hz, hn] at h
  have hh : H ≠ 0 := by
    intro hz
    simp [hz, hn] at h
  have hl := natDegree_le_of_dvd h hn
  rw [natDegree_mul (pow_ne_zero _ hw) hh, natDegree_pow] at hl
  omega


private lemma cyclo3_degree (p : ℝ[X]) (hp : p.natDegree > 0) :
    (p^2 + p + 1).natDegree = 2 * p.natDegree := by
  rw [natDegree_add_one, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
  rw [natDegree_pow]
  omega

/-- The fixed polynomial part of the 13-row argument. The last inequality
does not use the lower bound `Q ≥ 2R+5`. -/
theorem degrees_13 (p q A Z W H : ℝ[X])
    (hW : W.natDegree > 0) (hH : H.natDegree > 0) (hp : p.natDegree > 0)
    (hq : q.natDegree > 0) (hA : A ≠ 0) (hd : 4*A + 3 ≠ 0)
    (hf : p^2 + p + 1 = A*q) (hSupply : Z * W^3 ∣ H^2 + H + 1)
    (hQQ : W^3 * H^2 ∣ q + 1) :
    W.natDegree * 3 + Z.natDegree ≤ H.natDegree * 2 ∧
    W.natDegree * 3 + H.natDegree * 2 ≤ q.natDegree ∧
    W.natDegree * 2 + H.natDegree + 1 + q.natDegree ≤ p.natDegree * 3 := by
  have hpq : 2 * p.natDegree = A.natDegree + q.natDegree := by
    rw [← cyclo3_degree p hp, hf, natDegree_mul hA (ne_zero_of_natDegree_gt hq)]
  have hh : H^2 + H + 1 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [cyclo3_degree H hH]
    omega)
  have hz : Z ≠ 0 := by
    intro hz
    simp [hz, hh] at hSupply
  have hq1 : q + 1 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [natDegree_add_one]
    exact hq)
  have hww := ne_zero_of_natDegree_gt hW
  have h1 := natDegree_le_of_dvd hSupply hh
  rw [cyclo3_degree H hH, natDegree_mul hz (pow_ne_zero _ hww), natDegree_pow] at h1
  have h2 := natDegree_le_of_dvd hQQ hq1
  rw [natDegree_add_one, natDegree_mul (pow_ne_zero _ hww)
    (pow_ne_zero _ (ne_zero_of_natDegree_gt hH)), natDegree_pow, natDegree_pow] at h2
  have hu : (2*p+1).natDegree = p.natDegree := by
    rw [natDegree_add_one]
    have h₂ : (2 : ℝ[X]) = C 2 := by rw [map_ofNat]
    rw [h₂, natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0)]
  have hdd : (4*A+3).natDegree = A.natDegree := by
    have h₃ : (3 : ℝ[X]) = C 3 := by rw [map_ofNat]
    have h₄ : (4 : ℝ[X]) = C 4 := by rw [map_ofNat]
    rw [h₃, h₄, natDegree_add_C, natDegree_C_mul (by norm_num : (4 : ℝ) ≠ 0)]
  have hU : 2*p+1 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [hu])
  have hdiv : W^3*H^2 ∣ (2*p+1)^2 + (4*A+3) := by
    rw [show (2*p+1)^2 + (4*A+3) = 4*A*(q+1) by
      calc
        _ = 4*(p^2+p+1) + 4*A := by ring
        _ = _ := by rw [hf]; ring]
    exact dvd_mul_of_dvd_right hQQ _
  have h3 := strict_degree (2*p+1) (4*A+3) W H hU hd (by rw [hu, hdd]; omega) hdiv
  rw [hu, hdd] at h3
  omega

/-- At `15*deg Z = 17*deg W` the first conclusion is `v < R`. The second
retains the degree correction `1/(3 deg W)` when the given upper-interval
input is used. This is the double-source case on a one-pole curve only. -/
theorem endpoint_13 (p q A Z W H : ℝ[X])
    (hW : W.natDegree > 0) (hH : H.natDegree > 0) (hp : p.natDegree > 0)
    (hq : q.natDegree > 0) (hA : A ≠ 0) (hd : 4*A + 3 ≠ 0)
    (hf : p^2 + p + 1 = A*q) (hSupply : Z * W^3 ∣ H^2 + H + 1)
    (hQQ : W^3 * H^2 ∣ q + 1) (hR : 15 * Z.natDegree = 17 * W.natDegree) :
    6 * W.natDegree < p.natDegree + 2 * Z.natDegree ∧
    (2 * Z.natDegree + 5 * W.natDegree ≤ q.natDegree →
      45 * (6 * W.natDegree) + 15 ≤
        45 * (p.natDegree + Z.natDegree) + 49 * W.natDegree) := by
  obtain ⟨h1, h2, h3⟩ := degrees_13 p q A Z W H hW hH hp hq hA hd hf hSupply hQQ
  omega


/-! ## Two poles, after clearing Laurent powers

Write `2p+1 = U/T^m` and `4A+3 = D/T^b`. Then `u = U` and `d = D`
below have degrees `2m` and `2b` respectively. The shift `k = 2m-b` is
positive. The factors `W,H` are likewise the polynomial numerators.
Since the real component is chosen to contain a positive sample point,
the signs at both ends are positive. They are explicit hypotheses.
-/

noncomputable def shifted (u d : ℝ[X]) (k : ℕ) : ℝ[X] :=
  bracket u d * X - C (k : ℝ) * (u * d)

private lemma shifted_dvd (u d W H : ℝ[X]) (k : ℕ)
    (h0 : (W^2*H).coeff 0 ≠ 0) (h : W^3 * H^2 ∣ u^2 + X^k * d) :
    W^2 * H ∣ shifted u d k := by
  have hcop : IsCoprime X (W^2 * H) := by
    rw [(irreducible_X : Irreducible (X : ℝ[X])).coprime_iff_not_dvd, X_dvd_iff]
    exact h0
  have hd : derivative (X^k : ℝ[X]) * X = C (k : ℝ) * X^k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_X_pow, Nat.succ_sub_one, mul_assoc, ← pow_succ]
  have heq : X^k * shifted u d k = bracket u (X^k * d) * X := by
    unfold shifted bracket
    rw [derivative_mul]
    linear_combination u * d * hd
  apply (hcop.symm.pow_right (n := k)).dvd_of_dvd_mul_left
  rw [heq]
  exact dvd_mul_of_dvd_left (bracket_dvd u (X^k * d) W H h) _

private lemma shifted_bound (u d : ℝ[X]) (k : ℕ) :
    (shifted u d k).natDegree ≤ u.natDegree + d.natDegree := by
  have h₁ := natDegree_mul_le_of_le (euler_degree u) (le_refl d.natDegree)
  have h₂ := natDegree_mul_le_of_le (le_refl u.natDegree) (euler_degree d)
  have h₃ : (C (k : ℝ) * (u * d)).natDegree ≤ u.natDegree + d.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact natDegree_mul_le
  rw [shifted, bracket_X]
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le h₁ h₁)) h₂)) h₃)

private lemma shifted_top (u d : ℝ[X]) (k : ℕ)
    (he : 2*k + d.natDegree = 2 * u.natDegree) :
    (shifted u d k).coeff (u.natDegree + d.natDegree) =
      (k : ℝ) * (u.leadingCoeff * d.leadingCoeff) := by
  rw [shifted, bracket_X, coeff_sub, coeff_sub, coeff_add, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le (euler_degree u) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree d),
    coeff_mul_degree_add_degree, euler_coeff, euler_coeff, coeff_natDegree, coeff_natDegree]
  have hr : 2*(k : ℝ) + (d.natDegree : ℝ) = 2*(u.natDegree : ℝ) := by
    exact_mod_cast he
  linear_combination -u.leadingCoeff * d.leadingCoeff * hr

private lemma strict_by_sign (F L : ℝ[X]) (h : F ∣ L)
    (hF : 0 < F.leadingCoeff) (h0 : 0 < F.coeff 0)
    (hL : 0 < L.leadingCoeff) (hl : L.coeff 0 < 0) :
    F.natDegree < L.natDegree := by
  have hf := leadingCoeff_ne_zero.mp (ne_of_gt hF)
  have hne := leadingCoeff_ne_zero.mp (ne_of_gt hL)
  obtain ⟨y, hy⟩ := h
  have hy0 : y ≠ 0 := by
    intro hzero
    rw [hy, hzero, mul_zero] at hne
    contradiction
  by_contra! hle
  rw [hy, natDegree_mul hf hy0] at hle
  have hc := eq_C_of_natDegree_eq_zero (p := y) (by omega)
  rw [hy, hc, leadingCoeff_mul, leadingCoeff_C] at hL
  rw [hy, hc, coeff_mul_C] at hl
  exact (not_lt_of_ge (mul_nonneg h0.le
    (nonneg_of_mul_nonneg_right hL.le hF))) hl

theorem strict_degree_two_poles (u d W H : ℝ[X]) (k : ℕ)
    (hk : 0 < k) (he : 2*k + d.natDegree = 2 * u.natDegree)
    (hu : 0 < u.leadingCoeff) (hd : 0 < d.leadingCoeff)
    (hu0 : 0 < u.coeff 0) (hd0 : 0 < d.coeff 0)
    (hf : 0 < (W^2*H).leadingCoeff) (hf0 : 0 < (W^2*H).coeff 0)
    (h : W^3 * H^2 ∣ u^2 + X^k * d) :
    2 * W.natDegree + H.natDegree + 1 ≤ u.natDegree + d.natDegree := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht := shifted_top u d k he
  have hp : 0 < (shifted u d k).coeff (u.natDegree + d.natDegree) := by
    rw [ht]
    exact mul_pos hk' (mul_pos hu hd)
  have hn := natDegree_eq_of_le_of_coeff_ne_zero (shifted_bound u d k) hp.ne'
  have hl : 0 < (shifted u d k).leadingCoeff := by
    rw [← coeff_natDegree, hn]
    exact hp
  have h0 : (shifted u d k).coeff 0 < 0 := by
    rw [shifted, coeff_sub, coeff_mul_X_zero, coeff_C_mul]
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero]
    exact sub_neg.mpr (mul_pos hk' (mul_pos hu0 hd0))
  have hi := strict_by_sign _ _ (shifted_dvd u d W H k hf0.ne' h) hf hf0 hl h0
  have hw : W ≠ 0 := by
    intro hw
    simp [hw] at hf0
  have hh : H ≠ 0 := by
    intro hh
    simp [hh] at hf0
  rw [hn, natDegree_mul (pow_ne_zero _ hw) hh, natDegree_pow] at hi
  exact hi

/-- In the two-pole model `2*k` is the total pole order of `q`.
The two supply inequalities are now hypotheses on total pole orders. -/
theorem endpoint_13_two_poles (u d W H Z : ℝ[X]) (k : ℕ)
    (hk : 0 < k) (he : 2*k + d.natDegree = 2 * u.natDegree)
    (hu : 0 < u.leadingCoeff) (hd : 0 < d.leadingCoeff)
    (hu0 : 0 < u.coeff 0) (hd0 : 0 < d.coeff 0)
    (hf : 0 < (W^2*H).leadingCoeff) (hf0 : 0 < (W^2*H).coeff 0)
    (h : W^3 * H^2 ∣ u^2 + X^k * d)
    (hQ : 3 * W.natDegree + 2 * H.natDegree ≤ 2 * k)
    (hH : Z.natDegree + 3 * W.natDegree ≤ 2 * H.natDegree)
    (hR : 15 * Z.natDegree = 17 * W.natDegree) :
    6 * W.natDegree < u.natDegree + 2 * Z.natDegree ∧
    (2 * Z.natDegree + 5 * W.natDegree ≤ 2 * k →
      45 * (6 * W.natDegree) + 15 ≤
        45 * (u.natDegree + Z.natDegree) + 49 * W.natDegree) := by
  have hi := strict_degree_two_poles u d W H k hk he hu hd hu0 hd0 hf hf0 h
  omega

end OddPerfect.Sextic

#print axioms OddPerfect.Sextic.endpoint_13
#print axioms OddPerfect.Sextic.endpoint_13_two_poles
