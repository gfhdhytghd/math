import Binary
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The large-p disk in characteristic two

This file treats the local polynomial problem of e10-caps, section 3.
Only the characteristic, divisibilities and degree inequalities matter.
The selection of disks and the argument transferring degrees to the global
curve are separate. All derivatives are formal polynomial derivatives.
-/

open Polynomial

namespace OddPerfect.LargeP

open OddPerfect.Decic (f5 f5_degree)

variable {K : Type*} [Field K]

noncomputable def f (p : K[X]) : K[X] := p^2 + p + 1
noncomputable def U (z : K[X]) : K[X] := z^4 + z^3 + z^2 + 1

private lemma small {p q : K[X]} (h : p ∣ q)
    (hs : q.natDegree < p.natDegree) : q = 0 := by
  by_contra hn
  exact (not_lt_of_ge (natDegree_le_of_dvd h hn)) hs

lemma short_deriv {p q : K[X]} (h : p ∣ derivative q)
    (hq : q.natDegree ≤ p.natDegree) : derivative q = 0 := by
  by_cases he : q.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero he, derivative_C]
  exact small h ((natDegree_derivative_lt he).trans_le hq)

private lemma Udeg (z : K[X]) (hz : 0 < z.natDegree) :
    (U z).natDegree = 4*z.natDegree := by
  have ht : (z^4+z^3).natDegree = 4*z.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
    rw [natDegree_pow, natDegree_pow]; omega
  rw [U, natDegree_add_one, natDegree_add_eq_left_of_natDegree_lt, ht]
  rw [ht, natDegree_pow]; omega

private lemma Ucop (z : K[X]) : IsCoprime z (U z) := by
  refine ⟨-(z^3+z^2+z),1,?_⟩
  unfold U
  ring

private lemma fdeg_le (h : K[X]) : (f h).natDegree ≤ 2*h.natDegree := by
  rw [f, natDegree_add_one]
  refine (natDegree_add_le _ _).trans ?_
  rw [natDegree_pow]; omega

private lemma sumdeg {a b : K[X]} (h : a*b ≠ 0) :
    a.natDegree + b.natDegree = (a*b).natDegree :=
  (natDegree_mul (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2).symm

variable [CharP K 2]

private lemma dU (z : K[X]) : derivative (U z) = z^2 * derivative z := by
  rw [U, show z^4 = (z^2)^2 by ring, show z^3 = z^2*z by ring,
    derivative_add, derivative_one, derivative_add, derivative_add, derivative_mul,
    Decic.derivative_sq, Decic.derivative_sq, zero_mul, zero_add, zero_add, add_zero, add_zero]

lemma dsquare_root [PerfectRing K 2] {z : K[X]} (hd : derivative z = 0) :
    ∃ t : K[X], z = t^2 := by
  have h := (expand_contract 2 hd (by decide)).symm
  rw [polynomial_expand_eq] at h
  exact ⟨_,h⟩

omit [CharP K 2] in
lemma sqcancel {p q : K[X]} (h : p^2 ∣ q^2) : p ∣ q :=
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h

private lemma f_sq (p : K[X]) : f (p^2) = (f p)^2 := by
  rw [f, f, add_pow_char _ _ 2, add_pow_char _ _ 2, one_pow]

/-- A small complementary factor L would satisfy a congruence of
degree strictly less than the modulus. Its leading term is z² L. -/
private lemma cofactor_bound (z h L : K[X]) (hz : 0 < z.natDegree)
    (hm : h*L = U z) (hd : z^3 ∣ f h) :
    z.natDegree ≤ L.natDegree := by
  have hn : h*L ≠ 0 := by
    rw [hm]; exact ne_zero_of_natDegree_gt (n := 0) (by rw [Udeg z hz]; omega)
  have hl := (mul_ne_zero_iff.mp hn).2
  have he : z^3 ∣ f L + z^2 * L := by
    have hh := dvd_mul_of_dvd_left hd (L^2)
    rw [show f h * L^2 = (h*L)^2 + h*L*L + L^2 by unfold f; ring,hm,U,
      add_pow_char _ _ 2, add_pow_char _ _ 2, add_pow_char _ _ 2] at hh
    obtain ⟨T,hT⟩ := hh
    refine ⟨T-z^5-z^3-z-(z+1)*L,?_⟩
    unfold f
    linear_combination hT
  by_contra! hlt
  have hb : (f L+z^2*L).natDegree = 2*z.natDegree+L.natDegree := by
    have hx : (z^2*L).natDegree = 2*z.natDegree+L.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt hz)) hl,natDegree_pow]
    rw [natDegree_add_eq_right_of_natDegree_lt,hx]
    rw [hx]
    exact lt_of_le_of_lt (fdeg_le L) (by omega)
  have hbad := natDegree_le_of_dvd he (ne_zero_of_natDegree_gt (n := 0) (by rw [hb]; omega))
  rw [hb,natDegree_pow] at hbad
  omega

/-- Lifting at the full modulus z³. If z' were nonzero, the factor
with zero derivative would divide z', but both factors have degree
at least that of z. -/
private lemma vanish (z h L : K[X]) (hz : 0 < z.natDegree)
    (hm : h*L = U z) (hd : z^3 ∣ f h) (hfh : f h ≠ 0) :
    derivative z = 0 ∧ derivative h = 0 ∧ derivative L = 0 := by
  have hn : h*L ≠ 0 := by
    rw [hm]; exact ne_zero_of_natDegree_gt (n := 0) (by rw [Udeg z hz]; omega)
  obtain ⟨hh,hl⟩ := mul_ne_zero_iff.mp hn
  have hp := sumdeg hn
  rw [hm, Udeg z hz] at hp
  have hhc := (Ucop z).of_isCoprime_of_dvd_right (show h ∣ U z by rw [← hm]; exact dvd_mul_right _ _)
  have hlc := (Ucop z).of_isCoprime_of_dvd_right (show L ∣ U z by rw [← hm]; exact dvd_mul_left _ _)
  have hder := congrArg derivative hm
  rw [derivative_mul, dU] at hder
  have hv : z^2 ∣ derivative h := by
    obtain ⟨T,hT⟩ := hd
    have ht := congrArg derivative hT
    rw [f, derivative_add, derivative_one, derivative_add, Decic.derivative_sq, zero_add, add_zero,
      show z^3 = z^2*z by ring, derivative_mul, derivative_mul, Decic.derivative_sq,zero_mul,zero_add] at ht
    exact ⟨derivative z*T + z*derivative T, ht.trans (by ring)⟩
  have hw : z^2 ∣ derivative L := by
    apply hhc.pow_left.dvd_of_dvd_mul_left
    apply (dvd_add_right (dvd_mul_of_dvd_left hv L)).mp
    exact ⟨_,hder⟩
  have hd0 : derivative h = 0 ∨ derivative L = 0 := by
    by_cases he : h.natDegree ≤ 2*z.natDegree
    · exact Or.inl (short_deriv hv (by rw [natDegree_pow]; omega))
    · exact Or.inr (short_deriv hw (by rw [natDegree_pow]; omega))
  have hz0 : derivative z = 0 := by
    rcases hd0 with ha|hb
    · rw [ha,zero_mul,zero_add] at hder
      have hdv := hhc.symm.pow_right.dvd_of_dvd_mul_left
        (show h ∣ z^2 * derivative z from ⟨_,hder.symm⟩)
      apply short_deriv hdv
      have hbd := natDegree_le_of_dvd hd hfh
      rw [natDegree_pow] at hbd
      have hfb := fdeg_le h
      omega
    · rw [hb,mul_zero,add_zero,mul_comm] at hder
      have hdv := hlc.symm.pow_right.dvd_of_dvd_mul_left
        (show L ∣ z^2 * derivative z from ⟨_,hder.symm⟩)
      exact short_deriv hdv (cofactor_bound z h L hz hm hd)
  rw [hz0,mul_zero] at hder
  rcases hd0 with ha | hb
  · rw [ha,zero_mul,zero_add] at hder
    exact ⟨hz0,ha,(mul_eq_zero.mp hder).resolve_left hh⟩
  · rw [hb,mul_zero,add_zero] at hder
    exact ⟨hz0,(mul_eq_zero.mp hder).resolve_right hl,hb⟩

private lemma U_sq (z : K[X]) : U (z^2) = (U z)^2 := by
  rw [U,U,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring

private theorem no_factor [PerfectRing K 2] (z h L : K[X])
    (hz : 0 < z.natDegree) (hh : 0 < h.natDegree)
    (hm : h*L = U z) (hd : z^3 ∣ f h) : False := by
  have hfh : f h ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [f,natDegree_add_one,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
    · omega
    · rw [natDegree_pow]; omega
  obtain ⟨dz,dh,dl⟩ := vanish z h L hz hm hd hfh
  obtain ⟨x,hx⟩ := dsquare_root dz
  obtain ⟨a,ha⟩ := dsquare_root dh
  obtain ⟨b,hb⟩ := dsquare_root dl
  have nz := congrArg natDegree hx
  have na := congrArg natDegree ha
  rw [natDegree_pow] at nz na
  have hprod : a*b = U x := by
    rw [ha,hb,hx,U_sq,← mul_pow] at hm
    exact frobenius_inj K[X] 2 hm
  rw [hx,ha,f_sq,show (x^2)^3 = (x^3)^2 by ring] at hd
  exact no_factor x a b (by omega) (by omega) hprod (sqcancel hd)
termination_by z.natDegree
decreasing_by
  simp only [natDegree_pow] at *
  omega

/-- The two divisibilities remaining after the fifth-root substitution.
H is required to have positive degree. A constant primitive cube root
would make f(H) zero and defeat the degree argument. -/
theorem no_exceptional_H [PerfectRing K 2] (z H : K[X])
    (hz : 0 < z.natDegree) (hH : 0 < H.natDegree)
    (hm : H ∣ U z ^ 2) (hd : z^6 ∣ f H) : False := by
  obtain ⟨L,hl⟩ := hm
  have hn : H*L ≠ 0 := by
    rw [← hl]
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [Udeg z hz]; omega))
  have np := sumdeg hn
  rw [← hl,natDegree_pow,Udeg z hz] at np
  have hcop : IsCoprime z H :=
    (Ucop z).pow_right.of_isCoprime_of_dvd_right ⟨L,hl⟩
  have hdprod := congrArg derivative hl
  rw [Decic.derivative_sq,derivative_mul] at hdprod
  have hdiv : z^6 ∣ derivative H := by
    obtain ⟨T,hT⟩ := hd
    have ht := congrArg derivative hT
    rw [f, derivative_add, derivative_one, derivative_add, Decic.derivative_sq, zero_add, add_zero,
      show z^6 = (z^3)^2 by ring, derivative_mul, Decic.derivative_sq,zero_mul,zero_add] at ht
    rw [show z^6 = (z^3)^2 by ring]
    exact ⟨_, ht⟩
  have hdL : z^6 ∣ derivative L := by
    apply hcop.pow_left.dvd_of_dvd_mul_left
    apply (dvd_add_right (dvd_mul_of_dvd_left hdiv L)).mp
    rw [← hdprod]
    exact dvd_zero _
  have dh : derivative H = 0 := by
    by_cases hh : H.natDegree ≤ 6*z.natDegree
    · exact short_deriv hdiv (by rw [natDegree_pow]; omega)
    have h0 := short_deriv hdL (by rw [natDegree_pow]; omega)
    rw [h0,mul_zero,add_zero] at hdprod
    exact (mul_eq_zero.mp hdprod.symm).resolve_right (mul_ne_zero_iff.mp hn).2
  obtain ⟨h,he⟩ := dsquare_root dh
  rw [he,natDegree_pow] at hH
  rw [he,f_sq,show z^6 = (z^3)^2 by ring] at hd
  have hdivU := sqcancel (show h^2 ∣ U z ^ 2 by rw [hl,he]; exact dvd_mul_right _ _)
  obtain ⟨T,ht⟩ := hdivU
  exact no_factor z h T hz (by omega) ht.symm (sqcancel hd)


/-- With degree of Y strictly between 5S/2 and 3S, the quotient
f5(Z)/Y is forced to equal f5(T), where T = (f5(Z)/Y − 1)/Z. -/
private lemma fifth_substitution (Z Y J : K[X]) (hz : 0 < Z.natDegree)
    (hJ : Y*J = f5 Z) (hd : Z ∣ Y+1)
    (hlo : 5 * Z.natDegree < 2 * Y.natDegree)
    (hhi : Y.natDegree < 3 * Z.natDegree) :
    ∃ x : K[X], 0 < x.natDegree ∧ Z = x^3 ∧ Y+1 = Z*x*U x := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have hn : Y*J ≠ 0 := by
    rw [hJ]; exact ne_zero_of_natDegree_gt (n := 0) (by rw [f5_degree Z hz]; omega)
  have hh := sumdeg hn
  rw [hJ,f5_degree Z hz] at hh
  have hj0 := (mul_ne_zero_iff.mp hn).2
  have hdiv : Z ∣ J-1 := by
    obtain ⟨B,hB⟩ := hd
    refine ⟨B*J-(Z^3+Z^2+Z+1),?_⟩
    unfold f5 at hJ
    linear_combination J*hB - hJ - h2
  obtain ⟨T,hT⟩ := hdiv
  have hj : J = Z*T+1 := sub_eq_iff_eq_add.mp hT
  have ht0 : T ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at hj
    rw [hj,natDegree_one] at hh
    omega
  have hdeg : J.natDegree = Z.natDegree+T.natDegree := by
    rw [hj,natDegree_add_one,natDegree_mul (ne_zero_of_natDegree_gt hz) ht0]
  have ht : 0 < T.natDegree := by omega
  have hdf : J ∣ f5 T := by
    let A := T^3 + T^2*(1+Z*T) + T*(1+Z*T+(Z*T)^2) + (1+Z*T+(Z*T)^2+(Z*T)^3)
    have hrec : f5 T = T^4 * f5 Z + (1-Z*T)*A := by unfold A f5; ring
    refine ⟨T^4 * Y - A,?_⟩
    linear_combination hrec - T^4*hJ + A*hj + A*h2
  obtain ⟨C,hC⟩ := hdf
  have hc0 : J*C ≠ 0 := by
    rw [← hC]
    exact ne_zero_of_natDegree_gt (n := 0) (by rw [f5_degree T ht]; omega)
  have hc := sumdeg hc0
  rw [← hC,f5_degree T ht] at hc
  have hnear : T ∣ C-1 := by
    refine ⟨T^3+T^2+T+1-Z*C,?_⟩
    unfold f5 at hC
    linear_combination -hC - C*hj
  have hc1 : C = 1 := by
    apply sub_eq_zero.mp
    apply small hnear
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_one]; omega
  rw [hc1,mul_one] at hC
  have hx : Z = (T+1)^3 := by
    apply mul_right_cancel₀ ht0
    unfold f5 at hC
    linear_combination -hC - hj - (T^3+T^2)*h2
  let x := T+1
  change Z = x^3 at hx
  refine ⟨x,by rw [show x=T+1 from rfl,natDegree_add_one]; exact ht,hx,?_⟩
  have hje : J = x^4 - x^3 + 1 := by
    rw [hj,hx]
    change (T+1)^3*T+1 = (T+1)^4-(T+1)^3+1
    ring
  have hcheck : (Z*x*U x+1)*J = f5 Z := by
    rw [hje,hx]
    unfold f5 U
    linear_combination (-x^9+x^8+x^4-x^3)*h2
  have hye : Y = Z*x*U x+1 := mul_right_cancel₀ hj0 (hJ.trans hcheck.symm)
  linear_combination hye + h2


/-- Either H has large norm and provides the third power of Z,
or its reduction still satisfies Z² ∣ f(H). -/
private lemma impossible_quotient [PerfectRing K 2] (Z x q H : K[X])
    (hx : 0 < x.natDegree) (hz : Z = x^3) (hq : q+1 = (Z*x*U x)^2)
    (hH : Z^3 ∣ q+1 ∨ (0 < H.natDegree ∧ Z^2*H ∣ q+1 ∧ Z^2 ∣ f H)) : False := by
  have hn := ne_zero_of_natDegree_gt hx
  have hnz : Z ≠ 0 := by rw [hz]; exact pow_ne_zero _ hn
  rw [hq] at hH
  rcases hH with h | ⟨hh,hhq,hf⟩
  · rw [show (Z*x*U x)^2 = Z^2*(x^2*U x^2) by ring,
      pow_succ Z 2,mul_dvd_mul_iff_left (pow_ne_zero _ hnz)] at h
    rw [hz,pow_succ x 2,mul_dvd_mul_iff_left (pow_ne_zero _ hn)] at h
    have bad := (Ucop x).pow_right.dvd_of_dvd_mul_left
      (show x ∣ U x ^ 2 * 1 by rwa [mul_one])
    exact one_ne_zero (small bad (by rw [natDegree_one]; exact hx))
  · rw [show (Z*x*U x)^2 = Z^2*(x^2*U x^2) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero _ hnz)] at hhq
    have hc : IsCoprime H x := by
      obtain ⟨T,hT⟩ := hf
      rw [hz,f] at hT
      refine ⟨-(H+1),x^5*T,?_⟩
      linear_combination -hT
    rw [hz, ← pow_mul] at hf
    exact no_exceptional_H x H hx hh (hc.pow_right.dvd_of_dvd_mul_left hhq) hf

/-- The same calculation applies to a disk maximizing the norm of p
in the QQ problem. It only requires a bound on the local degree of A. -/
theorem no_high_ratio [PerfectRing K 2] (Z p q A H : K[X])
    (hz : 0 < Z.natDegree) (hp : 0 < p.natDegree)
    (hpF : p ∣ f5 Z) (haq : A*q = p^2) (hZq : Z^2 ∣ q+1)
    (hm : q.natDegree < 6 * Z.natDegree)
    (hA : A.natDegree ≤ 2*Z.natDegree) (h5 : 5*Z.natDegree < q.natDegree)
    (hH : Z^3 ∣ q+1 ∨ (0 < H.natDegree ∧ Z^2*H ∣ q+1 ∧ Z^2 ∣ f H)) : False := by
  have hn : A*q ≠ 0 := by rw [haq]; exact pow_ne_zero _ (ne_zero_of_natDegree_gt hp)
  have hdq : Z^2 ∣ derivative q := by
    obtain ⟨T,hT⟩ := hZq
    have hd := congrArg derivative hT
    rw [derivative_add,derivative_one,add_zero,derivative_mul,Decic.derivative_sq,zero_mul,zero_add] at hd
    exact ⟨_,hd⟩
  have hd := congrArg derivative haq
  rw [derivative_mul,Decic.derivative_sq] at hd
  have hc : IsCoprime (Z^2) q := by
    obtain ⟨T,hT⟩ := hZq
    refine ⟨T,-1,?_⟩
    linear_combination -hT
  have da : derivative A = 0 := by
    apply short_deriv (p := Z^2) _ (by rw [natDegree_pow]; exact hA)
    apply hc.dvd_of_dvd_mul_right
    apply (dvd_add_left (dvd_mul_of_dvd_right hdq A)).mp
    rw [hd]
    exact dvd_zero _
  rw [da,zero_mul,zero_add] at hd
  have dq := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero_iff.mp hn).1
  obtain ⟨Y,hY⟩ := dsquare_root dq
  have ny := congrArg natDegree hY
  rw [natDegree_pow] at ny
  have hyd : Y ∣ p := by
    apply sqcancel
    rw [← hY,← haq]
    exact dvd_mul_left _ _
  have hyz : Z ∣ Y+1 := by
    apply sqcancel
    rw [add_pow_char _ _ 2, one_pow, ← hY]
    exact hZq
  obtain ⟨J,hJ⟩ := dvd_trans hyd hpF
  obtain ⟨x,hx,hxz,he⟩ := fifth_substitution Z Y J hz hJ.symm hyz (by omega) (by omega)
  have hfin : q+1 = (Z*x*U x)^2 := by
    rw [← he,add_pow_char _ _ 2,one_pow,hY]
  exact impossible_quotient Z x q H hx hxz hfin hH

/-- Principal large-p inequality. In the possible equality case
2 deg p = deg q = 5 deg Z, so A is constant on this disk. -/
theorem large_p_disk_bound [PerfectRing K 2] (Z p q A H : K[X])
    (hz : 0 < Z.natDegree) (hp : 0 < p.natDegree)
    (hpF : p ∣ f5 Z) (haq : A*q = p^2) (hZq : Z^2 ∣ q+1)
    (hm : q.natDegree < 6 * Z.natDegree)
    (hH : Z^3 ∣ q+1 ∨ (0 < H.natDegree ∧ Z^2*H ∣ q+1 ∧ Z^2 ∣ f H)) :
    3 * q.natDegree < 10 * Z.natDegree + 2 * p.natDegree ∨
    (q.natDegree = 5 * Z.natDegree ∧ 2 * p.natDegree = q.natDegree) := by
  have hn : A*q ≠ 0 := by rw [haq]; exact pow_ne_zero _ (ne_zero_of_natDegree_gt hp)
  have hg := sumdeg hn
  rw [haq,natDegree_pow] at hg
  by_contra! hh
  have h5 : 5 * Z.natDegree < q.natDegree := by omega
  have hA : A.natDegree < 2*Z.natDegree := by omega
  exact no_high_ratio Z p q A H hz hp hpF haq hZq hm hA.le h5 hH

end OddPerfect.LargeP

#print axioms OddPerfect.LargeP.large_p_disk_bound
