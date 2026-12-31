import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Two characteristic-two obstructions in the decic case

We work over *any* field of characteristic two. No assumption about
separability, or about the ramification of Z or J, is needed here.
The hypotheses are on the reduced polynomials on one disk. Obtaining
such a disk, and relating its degrees to the global heights, are separate
arguments in the notes.
-/

open Polynomial

namespace OddPerfect.Decic

variable {K : Type*} [Field K]

/-- Fifth cyclotomic polynomial evaluated at a polynomial. -/
noncomputable def f5 (Z : K[X]) : K[X] := Z^4 + Z^3 + Z^2 + Z + 1

lemma f5_identity (Z : K[X]) : (Z + 1) * (Z^3 + Z) + 1 = f5 Z := by
  unfold f5
  ring

lemma first_congruence (Z J B R : K[X]) (hJ : J ∣ f5 Z)
    (he : R * Z^2 = 1 + (Z + 1) * J + B * J^2) :
    J ∣ R^2 - Z := by
  have h5 : J ∣ Z^5 - 1 := by
    rw [show Z^5-1 = f5 Z * (Z-1) by unfold f5; ring]
    exact dvd_mul_of_dvd_left hJ _
  have h1 : J ∣ R * Z^2 - 1 := ⟨Z + 1 + B * J, by rw [he]; ring⟩
  rw [show R^2 - Z = (R * Z^2 - 1) * ((R * Z^2 + 1) * Z) - R^2 * (Z^5 - 1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h5 _)

lemma f5_degree (Z : K[X]) (hz : 0 < Z.natDegree) :
    (f5 Z).natDegree = 4 * Z.natDegree := by
  have ht : (Z^4 + Z^3).natDegree = 4 * Z.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
    rw [natDegree_pow, natDegree_pow]; omega
  have hs : (Z^4 + Z^3 + Z^2).natDegree = 4 * Z.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt, ht]
    rw [ht, natDegree_pow]; omega
  rw [f5, natDegree_add_one, natDegree_add_eq_left_of_natDegree_lt, hs]
  rw [hs]; omega

variable [CharP K 2]

/-- The second congruence is modulo J squared, including the full
multiplicity of every root. R is the polynomial called C in (9). -/
theorem second_congruence (Z J B R : K[X]) (hJ : J ∣ f5 Z)
    (he : R * Z^2 = 1 + (Z + 1) * J + B * J^2) :
    J^2 ∣ f5 R - (R+1)*J := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  obtain ⟨L, hL⟩ := first_congruence Z J B R hJ he
  have hc : IsCoprime J (R - 1) := by
    obtain ⟨p, hp⟩ := hJ
    refine ⟨p + (Z^3 + Z)*L, -(R+1)*(Z^3 + Z), ?_⟩
    unfold f5 at hp
    linear_combination -hp - (Z^3+Z)*hL + (Z^3+Z)*h2
  apply hc.pow_left.dvd_of_dvd_mul_left
  refine ⟨B + R * L^2 - L, ?_⟩
  unfold f5
  linear_combination he + (R * (R^2-Z+J*L) - J) * hL +
    (R*Z*(R^2-Z) + J) * h2

lemma derivative_sq (U : K[X]) : derivative (U ^ 2) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K 2, map_zero, zero_mul, zero_mul]

/-- In the putative equality/excess range the derivative of
Y³ − Y J must vanish. The fourth power drops out in characteristic two. -/
lemma all_derivatives_vanish (Y J T : K[X]) (hy : 0 < Y.natDegree)
    (h : Y^4 + 1 + (Y^3 - Y*J) = J^2*T)
    (hbad : 3 * Y.natDegree ≤ 2 * J.natDegree) :
    derivative Y = 0 ∧ derivative J = 0 ∧ derivative T = 0 := by
  have hder : derivative (Y^3 - Y*J) = J^2 * derivative T := by
    have hd := congrArg derivative h
    rw [show Y^4 = (Y^2)^2 by ring, derivative_add, derivative_add, derivative_sq,
      derivative_one, zero_add, zero_add, derivative_mul, derivative_sq, zero_mul,
      zero_add] at hd
    exact hd
  have hdeg : (Y^3 - Y*J).natDegree ≤ 2 * J.natDegree := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow]
    exact max_le hbad (natDegree_mul_le.trans (by omega))
  have hzero : derivative (Y^3 - Y*J) = 0 := by
    by_contra hn
    have hd := natDegree_le_of_dvd (show J^2 ∣ derivative (Y^3 - Y*J) from
      ⟨derivative T, hder⟩) hn
    rw [natDegree_pow] at hd
    have hh : (Y^3 - Y*J).natDegree ≠ 0 := by
      intro hh
      apply hn
      rw [eq_C_of_natDegree_eq_zero hh, derivative_C]
    exact (not_lt_of_ge (hdeg.trans hd)) (natDegree_derivative_lt hh)
  have hT := (mul_eq_zero.mp (hder.symm.trans hzero)).resolve_left
    (pow_ne_zero _ (ne_zero_of_natDegree_gt (p := J) (n := 0) (by omega)))
  have hcop : IsCoprime Y J := by
    refine ⟨J - Y^3 - Y^2, J*T, ?_⟩
    linear_combination -h
  rw [show Y^3 = Y^2 * Y by ring, map_sub, derivative_mul, derivative_sq,
    zero_mul, zero_add, derivative_mul] at hzero
  have hY : derivative Y = 0 := by
    have hd : Y ∣ derivative Y * J := by
      refine ⟨Y * derivative Y - derivative J, ?_⟩
      linear_combination -hzero
    by_contra hn
    exact (not_lt_of_ge (natDegree_le_of_dvd
      (hcop.dvd_of_dvd_mul_right hd) hn)) (natDegree_derivative_lt hy.ne')
  rw [hY, mul_zero, zero_mul, zero_add, sub_eq_zero] at hzero
  exact ⟨hY, (mul_eq_zero.mp hzero.symm).resolve_left (ne_zero_of_natDegree_gt hy), hT⟩

/-- Descent by writing every polynomial in X². This works even over
imperfect characteristic-two fields because we do not take roots of
the coefficients. -/
theorem descent (Y J T : K[X]) (hy : 0 < Y.natDegree)
    (h : Y^4 + 1 + (Y^3 - Y*J) = J^2*T) :
    2 * J.natDegree < 3 * Y.natDegree := by
  by_contra! hbad
  obtain ⟨dy, dj, dt⟩ := all_derivatives_vanish Y J T hy h hbad
  have ey := expand_contract 2 dy (by decide)
  have ej := expand_contract 2 dj (by decide)
  have et := expand_contract 2 dt (by decide)
  have ny := congrArg natDegree ey
  have nj := congrArg natDegree ej
  rw [natDegree_expand] at ny nj
  have he : (contract 2 Y)^4 + 1 + ((contract 2 Y)^3 - contract 2 Y * contract 2 J)
      = (contract 2 J)^2 * contract 2 T := by
    apply expand_injective (R := K) (n := 2) (by decide)
    rw [map_add, map_add, map_one, map_pow, map_sub, map_mul, map_pow, map_mul,
      map_pow, ey, ej, et]
    exact h
  have hd := descent (contract 2 Y) (contract 2 J) (contract 2 T) (by omega) he
  omega
termination_by Y.natDegree
decreasing_by
  simp only [natDegree_expand] at *
  omega

theorem strict_remainder_bound (Z J B R : K[X]) (hJ : J ∣ f5 Z)
    (he : R * Z^2 = 1 + (Z + 1) * J + B * J^2)
    (hp : 0 < R.natDegree) :
    2 * J.natDegree < 3 * R.natDegree := by
  obtain ⟨T, hT⟩ := second_congruence Z J B R hJ he
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have h : (R+1)^4 + 1 + ((R+1)^3 - (R+1)*J) = J^2*T := by
    unfold f5 at hT
    linear_combination hT + (2 * R^3 + 4 * R^2 + 3*R + 1) * h2
  have hl := descent (R+1) J T (by rwa [natDegree_add_one]) h
  rwa [natDegree_add_one] at hl

/-- Multiplication by J squared and reduction modulo Z squared. -/
lemma exists_remainder (Z p J B : K[X]) (hp : p * J = f5 Z)
    (hG : Z^2 ∣ p^2 + p + B) :
    ∃ R : K[X], R * Z^2 = 1 + (Z + 1) * J + B * J^2 := by
  obtain ⟨G, hg⟩ := hG
  have hs : (f5 Z)^2 = 1 + Z^2 * (Z^6 + Z^4 + Z^2 + 1) := by
    unfold f5
    simp only [add_pow_char _ _ 2]
    ring
  refine ⟨G * J^2 - (Z^6 + Z^4 + Z^2 + 1) - (Z^2 + Z + 1) * J, ?_⟩
  have h₁ : p * J = Z^2 * (Z^2 + Z + 1) + Z + 1 := by
    rw [hp, f5]
    ring
  have h₂ : (p * J)^2 = 1 + Z^2 * (Z^6 + Z^4 + Z^2 + 1) := by rwa [hp]
  linear_combination - J^2 * hg + h₂ + J * h₁

/-- Section 4. The same conclusion follows without the lower bound
5 deg Z < M and without explicitly assuming deg p < 7 deg Z / 2.
All quantities are local degrees, before normalization. -/
theorem unit_disk_bound (Z p J B : K[X]) (M : ℕ)
    (hp : p * J = f5 Z) (hG : Z^2 ∣ p^2 + p + B)
    (ha : B.natDegree + M = 2 * p.natDegree)
    (hb : 0 < B.natDegree) (hM : M < 6 * Z.natDegree) :
    3 * M < 10 * Z.natDegree + 2 * p.natDegree := by
  have hz : 0 < Z.natDegree := by omega
  have hF := f5_degree Z hz
  have hf : p * J ≠ 0 := by
    rw [hp]
    exact ne_zero_of_natDegree_gt (n := 0) (by rw [hF]; omega)
  have hn := (mul_ne_zero_iff.mp hf)
  have hj : p.natDegree + J.natDegree = 4 * Z.natDegree := by
    rw [← natDegree_mul hn.1 hn.2, hp, hF]
  obtain ⟨R, hR⟩ := exists_remainder Z p J B hp hG
  have hd : (R * Z^2).natDegree = B.natDegree + 2 * J.natDegree := by
    rw [hR, natDegree_add_eq_right_of_natDegree_lt, natDegree_mul
      (ne_zero_of_natDegree_gt hb) (pow_ne_zero _ hn.2), natDegree_pow]
    rw [add_comm 1, natDegree_add_one, natDegree_mul
      (ne_zero_of_natDegree_gt hb) (pow_ne_zero _ hn.2), natDegree_pow]
    have h := natDegree_mul_le (p := Z + 1) (q := J)
    rw [natDegree_add_one] at h
    omega
  have hr : R ≠ 0 := by
    intro hh
    rw [hh, zero_mul, natDegree_zero] at hd
    omega
  rw [natDegree_mul hr (pow_ne_zero _ (ne_zero_of_natDegree_gt hz)),
    natDegree_pow] at hd
  have hc := strict_remainder_bound Z J B R ⟨p, hp.symm.trans (mul_comm p J)⟩
    hR (by omega)
  omega

/-! ## Excluding the disks on which q has norm greater than one -/

omit [CharP K 2] in
private lemma derivative_small (f : K[X]) {n : ℕ} (hn : 0 < n)
    (hd : f.natDegree ≤ n) : (derivative f).natDegree < n := by
  by_cases hf : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hf, derivative_C, natDegree_zero]
    exact hn
  exact (natDegree_derivative_lt hf).trans_le hd

omit [CharP K 2] in
private lemma zero_of_dvd_small {f g : K[X]} (hd : f ∣ g)
    (hg : g.natDegree < f.natDegree) : g = 0 := by
  by_contra hn
  exact (not_lt_of_ge (natDegree_le_of_dvd hd hn)) hg

/-- If Z is nonconstant then Z' V has too low a degree to be
a nonzero multiple of Z². The identity below avoids choosing a
primitive cube root in an extension field. -/
private lemma jet_vanish (Z p Q L U V H : K[X])
    (hz : 0 < Z.natDegree)
    (hQ : p^2+p+1 = Z^2 * Q) (hL : Q = p*L+Z^3)
    (hU : U = p*V + Z^2*H) (hH : H = L*U + derivative Z)
    (hu : U.natDegree < Z.natDegree) (hv : V.natDegree < Z.natDegree) :
    U = 0 ∨ derivative Z = 0 := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have he : Q * V + H = derivative Z + Z^2 * (L * H + Z * V) := by
    linear_combination V*hL + hH + L*hU + (p*L*V)*h2
  let T := H^2 + (L * H + Z * V) * V
  have hi : U^2 + U*V + V^2 = Z^2 * (derivative Z * V + Z^2 * T) := by
    rw [hU, add_pow_char _ _ 2]
    unfold T
    linear_combination V^2 * hQ + (Z^2*V)*he
  have h0 : U^2 + U*V + V^2 = 0 := by
    apply zero_of_dvd_small (show Z^2 ∣ _ from ⟨_, hi⟩)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · rw [natDegree_pow, natDegree_pow]; omega
      · rw [natDegree_pow]; exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · rw [natDegree_pow, natDegree_pow]; omega
  have h1 := (mul_eq_zero.mp (hi.symm.trans h0)).resolve_left
    (pow_ne_zero _ (ne_zero_of_natDegree_gt hz))
  have hd : Z^2 ∣ derivative Z * V := by
    exact (dvd_add_left (dvd_mul_right _ _)).mp (h1 ▸ dvd_zero _)
  have h2' : derivative Z * V = 0 := by
    apply zero_of_dvd_small hd
    have hz' := natDegree_derivative_lt hz.ne'
    rw [natDegree_pow]; exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rcases mul_eq_zero.mp h2' with h | h
  · exact Or.inr h
  · simp only [h, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    left
    by_contra hn
    exact pow_ne_zero _ hn h0


/-- The only possible solutions to the two divisibilities would
have zero derivatives. In particular the argument never uses
separability of p, Z, or any of their factors. -/
private lemma large_q_derivatives (Z p J Q : K[X])
    (hz : 0 < Z.natDegree) (hp : 0 < p.natDegree)
    (hJ : p * J = f5 Z) (hQ : p^2+p+1 = Z^2*Q) :
    derivative p = 0 ∧ derivative Z = 0 ∧ derivative J = 0 ∧ derivative Q = 0 := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have hn := ne_zero_of_natDegree_gt hp
  have hnz := ne_zero_of_natDegree_gt hz
  have hcop : IsCoprime p Z := by
    refine ⟨J, -(Z^3 + Z^2 + Z + 1), ?_⟩
    unfold f5 at hJ
    linear_combination hJ
  have hmul : p * (p + 1 - (Z-1)*J) = Z^2*(Q-Z^3) := by
    unfold f5 at hJ
    linear_combination hQ - (Z-1)*hJ
  obtain ⟨L, hl⟩ := hcop.pow_right.dvd_of_dvd_mul_left
    (show p ∣ Z^2*(Q-Z^3) by rw [← hmul]; exact dvd_mul_right _ _)
  have hL : Q = p * L + Z^3 := sub_eq_iff_eq_add.mp hl
  have hzL : p + 1 - (Z-1)*J = Z^2 * L := by
    apply mul_left_cancel₀ hn
    linear_combination hmul + Z^2 * hl
  have h5 : p.natDegree + J.natDegree = 4 * Z.natDegree := by
    have hh := f5_degree Z hz
    rw [← hJ] at hh
    have hj : J ≠ 0 := by
      intro h
      rw [h, mul_zero, natDegree_zero] at hh; omega
    rwa [natDegree_mul hn hj] at hh
  have hmp : Z.natDegree ≤ p.natDegree := by
    have hf : (p^2+p+1).natDegree = 2*p.natDegree := by
      rw [natDegree_add_one, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
      rw [natDegree_pow]; omega
    have hd := natDegree_le_of_dvd (show Z^2 ∣ p^2+p+1 from ⟨Q,hQ⟩)
      (ne_zero_of_natDegree_gt (n := 0) (by rw [hf]; omega))
    rw [hf, natDegree_pow] at hd
    omega
  have hdq := congrArg derivative hQ
  rw [derivative_add, derivative_add, derivative_sq, derivative_one, zero_add,
    add_zero, derivative_mul, derivative_sq, zero_mul, zero_add] at hdq
  have hf5 : (Z-1)*(p*J) = Z^5-1 := by rw [hJ, f5]; ring
  have hd5 : derivative Z * (p*J) + (Z-1)*(derivative p * J + p*derivative J) =
      Z^4 * derivative Z := by
    have hd := congrArg derivative hf5
    rw [derivative_mul, map_sub, derivative_one, sub_zero, derivative_mul, map_sub,
      derivative_one, sub_zero, show Z^5 = (Z^2)^2*Z by ring,
      derivative_mul, derivative_sq, zero_mul, zero_add] at hd
    rw [hd]; ring
  have hp0 : derivative p = 0 := by
    by_contra hdp
    let U := derivative Q
    let V := derivative L
    let H := L*U + derivative Z
    have hu0 : U ≠ 0 := by
      intro h
      exact hdp (hdq.trans (show Z^2*U=0 by rw [h,mul_zero]))
    have hu' := natDegree_derivative_lt hp.ne'
    rw [hdq, natDegree_mul (pow_ne_zero _ hnz) hu0, natDegree_pow] at hu'
    change 2 * Z.natDegree + U.natDegree < p.natDegree at hu'
    have hU : U = p*V + Z^2*H := by
      change derivative Q = p * derivative L + Z^2 * (L * derivative Q + derivative Z)
      have he := congrArg derivative hL
      rw [derivative_add, derivative_mul, hdq, show Z^3 = Z^2*Z by ring,
        derivative_mul, derivative_sq, zero_mul, zero_add] at he
      exact he.trans (by ring)
    have hdm := congrArg derivative hzL
    conv_rhs at hdm => rw [derivative_mul, derivative_sq, zero_mul, zero_add]
    rw [map_sub, derivative_add, derivative_one, add_zero, hdq] at hdm
    have hUV : Z^2*(U-V) = derivative ((Z-1)*J) := by
      unfold U V
      linear_combination hdm
    have hd : Z.natDegree < J.natDegree := by
      by_contra! hle
      have hs : derivative ((Z-1)*J) = 0 := by
        apply zero_of_dvd_small (show Z^2 ∣ _ from ⟨_,hUV.symm⟩)
        apply derivative_small
        · rw [natDegree_pow]; omega
        have hsub := natDegree_sub_le Z (1 : K[X])
        rw [natDegree_one] at hsub
        rw [natDegree_pow]
        exact natDegree_mul_le.trans (by omega)
      have he := sub_eq_zero.mp ((mul_eq_zero.mp (hUV.trans hs)).resolve_left (pow_ne_zero _ hnz))
      have hc : IsCoprime (Z^2) (p+1) := by
        refine ⟨Q,-p,?_⟩
        linear_combination -hQ
      have hdiv : Z^2 ∣ (p+1)*U := by
        refine ⟨H, ?_⟩
        rw [← he] at hU
        linear_combination hU + p*U*h2
      have hdeg := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hdiv) hu0
      rw [natDegree_pow] at hdeg
      omega
    have hu : U.natDegree < Z.natDegree := by omega
    have hdiff : (U-V).natDegree < Z.natDegree := by
      by_cases he : U-V = 0
      · rw [he, natDegree_zero]; exact hz
      have hj : (derivative ((Z-1)*J)).natDegree < 3*Z.natDegree := by
        apply derivative_small _ (by omega)
        have hsub := natDegree_sub_le Z (1 : K[X])
        rw [natDegree_one] at hsub
        exact natDegree_mul_le.trans (by omega)
      rw [← hUV, natDegree_mul (pow_ne_zero _ hnz) he, natDegree_pow] at hj
      omega
    have hv : V.natDegree < Z.natDegree := by
      have h := natDegree_sub_le U (U-V)
      rw [sub_sub_cancel] at h
      omega
    have hz0 := (jet_vanish Z p Q L U V H hz hQ hL hU rfl hu hv).resolve_left hu0
    have hdj := congrArg derivative hJ
    rw [derivative_mul, f5, derivative_add, derivative_one, add_zero, derivative_add,
      derivative_add, derivative_add, derivative_pow, derivative_pow, derivative_sq,
      hz0, mul_zero, mul_zero, add_zero, add_zero, add_zero, hdq] at hdj
    have hdiv : p ∣ Z^2 * (U*J) := by
      refine ⟨-derivative J, ?_⟩
      unfold U
      linear_combination hdj
    have hj0 : J ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hd; omega
    have hdeg := natDegree_le_of_dvd (hcop.pow_right.dvd_of_dvd_mul_left hdiv)
      (mul_ne_zero hu0 hj0)
    rw [natDegree_mul hu0 hj0] at hdeg
    omega
  have hz0 : derivative Z = 0 := by
    have hdiv : p ∣ Z^4 * derivative Z := by
      rw [← hd5, hp0, zero_mul, zero_add]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    exact zero_of_dvd_small (hcop.pow_right.dvd_of_dvd_mul_left hdiv)
      ((natDegree_derivative_lt hz.ne').trans_le hmp)
  have hj0 : derivative J = 0 := by
    have hdj := congrArg derivative hJ
    rw [derivative_mul, hp0, zero_mul, zero_add, f5, derivative_add, derivative_one,
      add_zero, derivative_add, derivative_add, derivative_add, derivative_pow,
      derivative_pow, derivative_sq, hz0, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hdj
    exact (mul_eq_zero.mp hdj).resolve_left hn
  exact ⟨hp0,hz0,hj0,(mul_eq_zero.mp (hdq.symm.trans hp0)).resolve_left (pow_ne_zero _ hnz)⟩


private theorem large_q_descent (Z p J Q : K[X])
    (hz : 0 < Z.natDegree) (hp : 0 < p.natDegree)
    (hJ : p * J = f5 Z) (hQ : p^2+p+1 = Z^2*Q) : False := by
  obtain ⟨dp, dz, dj, dq⟩ := large_q_derivatives Z p J Q hz hp hJ hQ
  have ep := expand_contract 2 dp (by decide)
  have ez := expand_contract 2 dz (by decide)
  have ej := expand_contract 2 dj (by decide)
  have eq := expand_contract 2 dq (by decide)
  have np := congrArg natDegree ep
  have nz := congrArg natDegree ez
  rw [natDegree_expand] at np nz
  have hj : contract 2 p * contract 2 J = f5 (contract 2 Z) := by
    apply expand_injective (R := K) (n := 2) (by decide)
    unfold f5
    simp only [map_mul, map_add, map_pow, map_one, ep, ej, ez]
    exact hJ
  have hq : (contract 2 p)^2 + contract 2 p + 1 = (contract 2 Z)^2 * contract 2 Q := by
    apply expand_injective (R := K) (n := 2) (by decide)
    simp only [map_mul, map_add, map_pow, map_one, ep, eq, ez]
    exact hQ
  exact large_q_descent _ _ _ _ (by omega) (by omega) hj hq
termination_by Z.natDegree
decreasing_by
  simp only [natDegree_expand] at *
  omega

/-- The large-q disk is impossible over any field of characteristic two. -/
theorem no_large_q (Z p : K[X]) (hz : 0 < Z.natDegree) (hp : 0 < p.natDegree)
    (hJ : p ∣ f5 Z) (hQ : Z^2 ∣ p^2+p+1) : False := by
  obtain ⟨J,hJ⟩ := hJ
  obtain ⟨Q,hQ⟩ := hQ
  exact large_q_descent Z p J Q hz hp hJ.symm hQ

end OddPerfect.Decic

#print axioms OddPerfect.Decic.unit_disk_bound
#print axioms OddPerfect.Decic.no_large_q
