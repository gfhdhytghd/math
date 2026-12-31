import Double

/-!
# The sextic 13 row on the disk where W has large norm and B reduces to zero

The two cases concern receiving two shares from q+1, or just one when
the local quotient J equals one. No assumption on simple roots is made.
All polynomial degrees in this file are unnormalized.
-/

open Polynomial

namespace OddPerfect.Thirteen

open OddPerfect.Decic (f5 f5_degree)
open OddPerfect.LargeP (sqcancel dsquare_root)

variable {K : Type*} [Field K]

private lemma f_cop (X : K[X]) : IsCoprime X (X^2+X+1) := by
  exact ⟨-(X+1),1,by ring⟩

private lemma f5_cop (Z : K[X]) : IsCoprime Z (f5 Z) := by
  exact ⟨-(Z^3+Z^2+Z+1),1,by unfold f5; ring⟩

private lemma vanishes {A B : K[X]} (h : A ∣ B)
    (hs : B.natDegree < A.natDegree) : B = 0 := by
  by_contra hn
  exact (not_lt_of_ge (natDegree_le_of_dvd h hn)) hs

variable [CharP K 2]

private lemma twice (H : K[X]) : derivative (derivative H) = 0 := by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,mul_assoc,Nat.cast_add,Nat.cast_one]
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · have hn : (n : K) = 0 := by
      rw [h,Nat.cast_add,← two_mul,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,zero_mul]
    rw [hn,zero_add,one_add_one_eq_two,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,
      zero_mul,mul_zero]
  · have hn : (n : K) = 1 := by
      rw [h,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
        show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,zero_mul,zero_add]
    rw [hn,one_add_one_eq_two,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,
      mul_zero,mul_zero]

/-- A divisor of f(H)^2 divides f(H) times its own derivative. -/
private lemma keep_multiplicity (A B : K[X]) (h : A ∣ B^2) :
    A ∣ B*derivative A := by
  obtain ⟨V,hV⟩ := h
  have hd := congrArg derivative hV
  rw [Decic.derivative_sq,derivative_mul] at hd
  apply sqcancel
  refine ⟨-derivative V * derivative A,?_⟩
  rw [mul_pow,hV]
  linear_combination -(A*derivative A)*hd

/-- Once Z' vanishes, a second differentiation avoids any root-counting.
The product H'D' would be divisible by Z²(Z+1). -/
private lemma pair_derivatives (Z H D : K[X]) (hz : 0 < Z.natDegree)
    (he : H*D = (Z+1)^3) (hf : Z ∣ H^2+H+1) (dz : derivative Z = 0) :
    derivative H = 0 ∧ derivative D = 0 := by
  have hn : H*D ≠ 0 := by
    rw [he]; exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_add_one]))
  obtain ⟨hh,hD⟩ := mul_ne_zero_iff.mp hn
  have ht := congrArg natDegree he
  rw [natDegree_mul hh hD,natDegree_pow,natDegree_add_one] at ht
  have hd := congrArg derivative he
  rw [derivative_mul,derivative_pow,derivative_add,derivative_one,dz,zero_add,mul_zero] at hd
  have hzh : Z ∣ derivative H := by
    obtain ⟨U,hU⟩ := hf
    have h := congrArg derivative hU
    rw [derivative_add,derivative_add,Decic.derivative_sq,zero_add,derivative_one,
      add_zero,derivative_mul,dz,zero_mul,zero_add] at h
    exact ⟨_,h⟩
  have hzc := (f_cop H).of_isCoprime_of_dvd_right hf
  have hzd : Z ∣ derivative D := by
    apply hzc.symm.dvd_of_dvd_mul_left
    apply (dvd_add_right (dvd_mul_of_dvd_left hzh D)).mp
    rw [hd]; exact dvd_zero _
  have hsv : Z+1 ∣ derivative H*D := by
    apply sqcancel
    refine ⟨-(Z+1)*derivative H*derivative D,?_⟩
    linear_combination (derivative H*D)*hd - (derivative H*derivative D)*he
  have hv : Z+1 ∣ derivative H*derivative D := by
    obtain ⟨U,hU⟩ := hsv
    have h := congrArg derivative hU
    rw [derivative_mul,twice,zero_mul,zero_add,derivative_mul,derivative_add,
      dz,derivative_one,zero_add,zero_mul,zero_add] at h
    exact ⟨_,h⟩
  have hc : IsCoprime Z (Z+1) := ⟨-1,1,by ring⟩
  have hzero : derivative H*derivative D = 0 := by
    by_cases hz' : derivative H = 0
    · rw [hz',zero_mul]
    have hpow : Z^2 ∣ derivative H*derivative D := by rw [sq]; exact mul_dvd_mul hzh hzd
    apply vanishes (hc.pow_left.mul_dvd hpow hv)
    rw [natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt hz))
      (ne_zero_of_natDegree_gt (n := 0) (p := Z+1) (by rwa [natDegree_add_one])),
      natDegree_pow,natDegree_add_one]
    have hh' := natDegree_derivative_lt (p := H) (by
      intro h; rw [eq_C_of_natDegree_eq_zero h,derivative_C] at hz'; contradiction)
    by_cases hd' : derivative D = 0
    · rw [hd',mul_zero,natDegree_zero]; omega
    have hu := natDegree_derivative_lt (p := D) (by
      intro h; rw [eq_C_of_natDegree_eq_zero h,derivative_C] at hd'; contradiction)
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rcases mul_eq_zero.mp hzero with h|h
  · rw [h,zero_mul,zero_add] at hd
    exact ⟨h,(mul_eq_zero.mp hd).resolve_left hh⟩
  · rw [h,mul_zero,add_zero] at hd
    exact ⟨(mul_eq_zero.mp hd).resolve_right hD,h⟩

private lemma eliminate (Z H D : K[X]) (hz : 0 < Z.natDegree)
    (hh : 0 < H.natDegree) (he : H*D = (Z+1)^3)
    (hf : Z ∣ H^2+H+1) (hp : f5 Z ∣ (H^2+H+1)^2) :
    derivative Z = 0 := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have hn := ne_zero_of_natDegree_gt hz
  have hfd := f5_degree Z hz
  have h1 := keep_multiplicity _ _ hp
  have hd : derivative (f5 Z) = (Z+1)^2*derivative Z := by
    rw [f5, show Z^4=(Z^2)^2 by ring,show Z^3=Z^2*Z by ring,
      derivative_add,derivative_one,add_zero,derivative_add,derivative_add,derivative_add,
      Decic.derivative_sq,derivative_mul,Decic.derivative_sq,zero_mul,zero_add,
      add_pow_char _ _ 2,one_pow]; ring
  have hcop : IsCoprime (f5 Z) (Z+1) :=
    ⟨1,-(Z^3+Z),by unfold f5; ring⟩
  rw [hd,mul_left_comm] at h1
  have h := hcop.pow_right.dvd_of_dvd_mul_left h1
  by_contra hdz
  have hb := (f5_cop Z).mul_dvd (dvd_mul_of_dvd_left hf (derivative Z)) h
  have hdeg := natDegree_le_of_dvd hb (mul_ne_zero
    (ne_zero_of_natDegree_gt (n := 0) (by rw [Double.fdeg hh]; omega)) hdz)
  rw [natDegree_mul hn (ne_zero_of_natDegree_gt (n := 0) (by rw [hfd]; omega)),
    hfd,natDegree_mul (ne_zero_of_natDegree_gt (n := 0)
    (by rw [Double.fdeg hh]; omega)) hdz,Double.fdeg hh] at hdeg
  have hd' := natDegree_derivative_lt hz.ne'
  have hD : D ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at he
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_add_one])) he.symm
  have ht := congrArg natDegree he
  rw [natDegree_mul (ne_zero_of_natDegree_gt hh) hD,natDegree_pow,natDegree_add_one] at ht
  have h9 : f5 Z ∣ (Z+1)^9-Z^2 := by
    refine ⟨Z^5+Z^3+1,?_⟩
    unfold f5
    linear_combination (4*Z^8+17*Z^7+41*Z^6+62*Z^5+62*Z^4+41*Z^3+17*Z^2+4*Z)*h2
  have hdd : f5 Z ∣ (D^3-Z^2)*derivative Z := by
    have heq : D^3-Z^2 = ((Z+1)^9-Z^2)-(H-1)*D^3*(H^2+H+1) := by
      rw [show (Z+1)^9 = ((Z+1)^3)^3 by ring,← he]
      ring
    rw [heq,sub_mul,mul_assoc ((H-1)*D^3)]
    exact dvd_sub (dvd_mul_of_dvd_left h9 _) (dvd_mul_of_dvd_right h _)
  have hzero : (D^3-Z^2)*derivative Z = 0 := by
    apply vanishes hdd
    have hs := natDegree_sub_le (D^3) (Z^2)
    rw [natDegree_pow,natDegree_pow] at hs
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hdz' := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hdz)
  have hc : IsCoprime Z (Z+1) := ⟨-1,1,by ring⟩
  have hcd := hc.pow_right.of_isCoprime_of_dvd_right
    (show D ∣ (Z+1)^3 from ⟨H,he.symm.trans (mul_comm _ _)⟩)
  have bad := hcd.pow_right.dvd_of_dvd_mul_left (show Z ∣ D^3*1 by
    rw [mul_one,hdz',sq]; exact dvd_mul_right _ _)
  exact one_ne_zero (vanishes bad (by rw [natDegree_one]; exact hz))

/-- The single input obstruction. Replacing F₅(Z) ∣ f(H)^6 by
F₅(Z) ∣ f(H)² permits a direct degree proof. -/
theorem one_share [PerfectRing K 2] (Z H : K[X]) (hz : 0 < Z.natDegree)
    (hh : 0 < H.natDegree) (he : H ∣ (Z+1)^3)
    (hf : Z ∣ H^2+H+1) (hp : f5 Z ∣ (H^2+H+1)^2) : False := by
  obtain ⟨D,hD⟩ := he
  have dz := eliminate Z H D hz hh hD.symm hf hp
  obtain ⟨dh,dd⟩ := pair_derivatives Z H D hz hD.symm hf dz
  obtain ⟨z,ez⟩ := dsquare_root dz
  obtain ⟨h,eh⟩ := dsquare_root dh
  obtain ⟨d,ed⟩ := dsquare_root dd
  have nz := congrArg natDegree ez
  have nh := congrArg natDegree eh
  rw [natDegree_pow] at nz nh
  rw [ez,eh,ed,← mul_pow,show z^2+1=(z+1)^2 by rw [add_pow_char _ _ 2,one_pow],
    show ((z+1)^2)^3=((z+1)^3)^2 by ring] at hD
  have hhd : (z+1)^3=h*d := frobenius_inj K[X] 2 hD
  rw [ez,eh,Double.f_sq] at hf
  rw [ez,eh,Double.f_sq,Double.f5_sq] at hp
  exact one_share z h (by omega) (by omega) ⟨d,hhd⟩ (sqcancel hf) (sqcancel hp)
termination_by Z.natDegree
decreasing_by
  simp only [natDegree_pow] at *
  omega

/-- The two-share obstruction. For U = (p+1)/H² one has p ∣ f(U)
without any square-root extraction, even if p is inseparable. -/
theorem two_shares (p Z H : K[X]) (hz : 0 < Z.natDegree)
    (hp : 0 < p.natDegree)
    (hf : Z ∣ H^2+H+1) (hg : p ∣ (H^2+H+1)^2)
    (hu : H^2 ∣ p+1) (hZ : Z ∣ (p+1)^2)
    (hsize : p.natDegree < 4*H.natDegree) : False := by
  obtain ⟨U,hU⟩ := hu
  have hn : H^2*U ≠ 0 := by
    rw [← hU]; exact ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_add_one])
  obtain ⟨hh,hu0⟩ := mul_ne_zero_iff.mp hn
  have hs := congrArg natDegree hU
  rw [natDegree_add_one,natDegree_mul hh hu0,natDegree_pow] at hs
  have hch := ((f_cop H).of_isCoprime_of_dvd_right hf).symm
  rw [hU,mul_pow] at hZ
  have hzu := hch.pow_right.pow_right.dvd_of_dvd_mul_left hZ
  have hdeg := natDegree_le_of_dvd hzu (pow_ne_zero _ hu0)
  rw [natDegree_pow] at hdeg
  have hc : IsCoprime p (H^2) := by
    refine ⟨-1,U,?_⟩
    linear_combination -hU
  have hd : p ∣ U^2+U+1 := by
    apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2,one_pow] at hg
    have he : (H^2)^2*(U^2+U+1) =
        (H^2)^2+H^2+1+p*(p+2+H^2) := by
      linear_combination -(H^2*U+p+1+H^2)*hU
    rw [he]
    exact dvd_add hg (dvd_mul_right _ _)
  have hUpos : 0 < U.natDegree := by omega
  have hd' := natDegree_le_of_dvd hd (ne_zero_of_natDegree_gt (n := 0)
    (by rw [Double.fdeg hUpos]; omega))
  rw [Double.fdeg hUpos] at hd'
  omega

/-- If H reduces with large norm and receives twice, the extra W³
saves a full second copy of Z in p+1. -/
private lemma large_double (W Z H p J : K[X]) (hz : 0 < Z.natDegree)
    (hc : IsCoprime Z p) (hf : p*J = f5 Z) (hd : Z ∣ W^6)
    (hs : 2*Z.natDegree < p.natDegree)
    (h : W^3*H^2 ∣ p*(p+1)) (hg : Z*W^3 ∣ H^2) : False := by
  have hz2 : Z^2 ∣ p+1 := by
    apply hc.pow_left.dvd_of_dvd_mul_left
    apply dvd_trans _ (dvd_trans (mul_dvd_mul (dvd_refl (W^3)) hg) h)
    rw [show W^3*(Z*W^3)=Z*W^6 by ring,sq]
    exact mul_dvd_mul (dvd_refl _) hd
  have ht : J ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hf
    exact ne_zero_of_natDegree_gt (n := 0) (by rw [f5_degree Z hz]; omega) hf.symm
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have he := congrArg natDegree hf
  rw [natDegree_mul hp ht, f5_degree Z hz] at he
  have hd2 : Z^2 ∣ Z+1-J := by
    have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
    have hh : Z+1-J = (p+1)*J-Z^2*(Z^2+Z+1) := by
      unfold f5 at hf
      linear_combination -hf - J*h2
    rw [hh]
    exact dvd_sub (dvd_mul_of_dvd_left hz2 J) (dvd_mul_right _ _)
  have hzero : Z+1-J = 0 := by
    apply vanishes hd2
    have hle := natDegree_sub_le (Z+1) J
    rw [natDegree_add_one] at hle
    rw [natDegree_pow]; omega
  have hco : IsCoprime (Z+1) (f5 Z) :=
    ⟨-(Z^3+Z),1,by unfold f5; ring⟩
  have bad : Z+1 ∣ 1 := by
    apply hco.dvd_of_dvd_mul_left
    rw [mul_one,← hf,sub_eq_zero.mp hzero]
    exact dvd_mul_left _ _
  exact one_ne_zero (vanishes bad (by rw [natDegree_one,natDegree_add_one]; exact hz))

private lemma p_inc (Z : K[X]) : f5 Z + 1 = Z*(Z+1)^3 := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  unfold f5
  linear_combination (1-Z^3-Z^2)*h2

private lemma large_single (W Z H : K[X]) (hz : 0 < Z.natDegree)
    (hd : Z ∣ W^6) (h : W^3*H ∣ f5 Z*(f5 Z+1))
    (hg : Z*W^3 ∣ H^2) : False := by
  rw [p_inc] at h
  have hu : Z*W^9 ∣ (f5 Z*(Z*(Z+1)^3))^2 := by
    rw [show Z*W^9 = (W^3)^2*(Z*W^3) by ring]
    apply dvd_trans (mul_dvd_mul (dvd_refl _) hg)
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd h 2
  rw [show (f5 Z*(Z*(Z+1)^3))^2=Z*(Z*((f5 Z)^2*(Z+1)^6)) by ring,
    mul_dvd_mul_iff_left (ne_zero_of_natDegree_gt hz)] at hu
  have hx : Z ∣ ((f5 Z)^2*(Z+1)^6)^2 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (ne_zero_of_natDegree_gt hz))).mp
    rw [← pow_succ,← mul_pow]
    apply dvd_trans (pow_dvd_pow_of_dvd hd 3)
    rw [show (W^6)^3=(W^9)^2 by ring]
    exact pow_dvd_pow_of_dvd hu 2

  have hcop : IsCoprime Z (Z+1) := ⟨-1,1,by ring⟩
  have hc := ((f5_cop Z).pow_right (n := 2)).mul_right (hcop.pow_right (n := 6))
  have bad : Z ∣ 1 := hc.pow_right.dvd_of_dvd_mul_left (by
    rw [mul_one]; exact hx)
  exact one_ne_zero (vanishes bad (by rw [natDegree_one]; exact hz))

/-- A 13 row that receives at least once from q+1 cannot survive on
the selected disk. The two alternatives in hrow distinguish large and
unit H. In the first alternative of hs only deg p > 2 deg Z is needed. -/
theorem no_13_disk [PerfectRing K 2] (W Z H p J : K[X])
    (hz : 0 < Z.natDegree) (hh : 0 < H.natDegree)
    (hf : p*J = f5 Z) (hpz : p*Z ∣ W^6)
    (hs : (2*Z.natDegree < p.natDegree ∧ W^3*H^2 ∣ p*(p+1)) ∨
          (J = 1 ∧ W^3*H ∣ p*(p+1)))
    (hrow : Z*W^3 ∣ H^2 ∨ Z*W^3 ∣ H^2+H+1) : False := by
  have hzp := (f5_cop Z).of_isCoprime_of_dvd_right
    (show p ∣ f5 Z by rw [← hf]; exact dvd_mul_right _ _)
  have hzw := dvd_trans (dvd_mul_left Z p) hpz
  rcases hrow with hrow|hrow
  · rcases hs with ⟨ht,h⟩|⟨rfl,h⟩
    · exact large_double W Z H p J hz hzp hf hzw ht h hrow
    · rw [mul_one] at hf
      rw [hf] at h
      exact large_single W Z H hz hzw h hrow
  have hzh := dvd_trans (dvd_mul_right Z (W^3)) hrow
  have hwh := dvd_trans (dvd_mul_left (W^3) Z) hrow
  have hph : p ∣ (H^2+H+1)^2 := by
    apply dvd_trans (dvd_trans (dvd_mul_right p Z) hpz)
    rw [show W^6=(W^3)^2 by ring]
    exact pow_dvd_pow_of_dvd hwh 2
  have hhp := (f_cop H).pow_right.of_isCoprime_of_dvd_right hph
  rcases hs with ⟨ht,h⟩|⟨rfl,h⟩
  · have hp : 0 < p.natDegree := by omega
    have hv := hhp.pow_left.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left (H^2) (W^3)) h)
    have hu : Z ∣ (p+1)^2 := by
      apply (hzp.pow_right (n := 2)).dvd_of_dvd_mul_left
      rw [← mul_pow]
      apply dvd_trans hzw
      rw [show W^6=(W^3)^2 by ring]
      exact pow_dvd_pow_of_dvd (dvd_trans (dvd_mul_right _ _) h) 2
    apply two_shares p Z H hz hp hzh hph hv hu
    have hnon : H^2+H+1 ≠ 0 := ne_zero_of_natDegree_gt (n := 0)
      (by rw [Double.fdeg hh]; omega)
    have hw := (mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero hnon hrow)).2
    have hdeg := natDegree_le_of_dvd hrow hnon
    rw [natDegree_mul (ne_zero_of_natDegree_gt hz) hw,natDegree_pow,Double.fdeg hh] at hdeg
    have hl := natDegree_le_of_dvd hpz (show W^6 ≠ 0 by
      rw [show W^6=(W^3)^2 by ring]; exact pow_ne_zero _ hw)
    rw [natDegree_mul (ne_zero_of_natDegree_gt hp) (ne_zero_of_natDegree_gt hz),
      natDegree_pow] at hl
    omega
  · have hd := hhp.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left H (W^3)) h)
    rw [mul_one] at hf
    rw [hf,p_inc] at hd
    rw [hf] at hph
    have hhz := (f_cop H).of_isCoprime_of_dvd_right hzh
    exact one_share Z H hz hh (hhz.dvd_of_dvd_mul_left hd) hzh hph

end OddPerfect.Thirteen

#print axioms OddPerfect.Thirteen.one_share
#print axioms OddPerfect.Thirteen.no_13_disk
