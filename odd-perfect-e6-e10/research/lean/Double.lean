import LargeP

/-!
# The QQ improvement on a unit disk

The input for this part of the argument is purely local. In particular
the construction of the disk and the bound on its ratio m/S are separate.
All polynomials are over a field of characteristic two. Perfectness is
only needed for the last descent, not for the differential obstruction.
-/

open Polynomial

namespace OddPerfect.Double

open OddPerfect.LargeP (short_deriv dsquare_root sqcancel)

open OddPerfect.Decic (f5 f5_degree)

variable {K : Type*} [Field K]

lemma fdeg {p : K[X]} (hp : 0 < p.natDegree) :
    (p^2+p+1).natDegree = 2*p.natDegree := by
  rw [natDegree_add_one,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
  rw [natDegree_pow]; omega

lemma deriv_lt {p : K[X]} {n : ℕ} (hn : 0 < n)
    (hp : p.natDegree ≤ n) : (derivative p).natDegree < n := by
  by_cases he : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero he, derivative_C, natDegree_zero]
    exact hn
  exact (natDegree_derivative_lt he).trans_le hp

variable [CharP K 2]

lemma f_sq (z : K[X]) : (z^2)^2+z^2+1 = (z^2+z+1)^2 := by
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2, one_pow]

lemma f5_sq (z : K[X]) : f5 (z^2) = (f5 z)^2 := by
  rw [f5,f5,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring

/-- c < S and c ≤ 2j suffice. The two potential top terms on the
right of R' = J² L' + (Z+R+1)² J' would have to cancel. Their
equal degrees would then force deg Z' ≥ max(j,2S-j) ≥ S. -/
lemma collapse (Z J R L : K[X])
    (hj : 0 < J.natDegree) (hc : R.natDegree < Z.natDegree)
    (h2j : R.natDegree ≤ 2*J.natDegree)
    (he : R^2-Z = J*L)
    (hd : derivative R = J*derivative Z + (Z^2+Z+1)*derivative J) :
    derivative Z = 0 ∧ derivative J = 0 := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have hz : 0 < Z.natDegree := by omega
  have hn := ne_zero_of_natDegree_gt hj
  have hdz : derivative Z = derivative J*L + J*derivative L := by
    have h := congrArg derivative he
    rw [map_sub,Decic.derivative_sq,derivative_mul] at h
    linear_combination -h - (derivative J*L + J*derivative L)*h2
  have hdc : derivative R = J^2 * derivative L + (Z+R+1)^2 * derivative J := by
    rw [add_pow_char _ _ 2, add_pow_char _ _ 2, one_pow]
    linear_combination hd + J*hdz - derivative J*he
  have hzr : ((Z+R+1)^2).natDegree = 2*Z.natDegree := by
    rw [natDegree_pow,natDegree_add_one,natDegree_add_eq_left_of_natDegree_lt hc]
  have hzs := ne_zero_of_natDegree_gt (p := (Z+R+1)^2) (n := 0) (by rw [hzr]; omega)
  have hdzs := natDegree_derivative_lt hz.ne'
  have hdl : derivative L = 0 := by
    by_contra hnl
    have hdj : derivative J ≠ 0 := by
      intro hdj
      rw [hdj,mul_zero,add_zero] at hdc
      have hr := short_deriv (p := J^2) ⟨_,hdc⟩ (by rw [natDegree_pow]; omega)
      exact mul_ne_zero (pow_ne_zero _ hn) hnl (hdc.symm.trans hr)
    have hl0 : L ≠ 0 := by intro hh; rw [hh,derivative_zero] at hnl; contradiction
    have hl := natDegree_sub_le (R^2) Z
    rw [he,natDegree_mul hn hl0,natDegree_pow] at hl
    have hl1 := natDegree_mul (pow_ne_zero (n := 2) hn) hnl
    rw [natDegree_pow] at hl1
    have hl2 := natDegree_mul hzs hdj
    rw [hzr] at hl2
    have hcl : (derivative R).natDegree < 2*J.natDegree := deriv_lt (by omega) h2j
    have hcr : (derivative R).natDegree < Z.natDegree := deriv_lt hz hc.le
    have heq : 2*J.natDegree + (derivative L).natDegree =
        2*Z.natDegree + (derivative J).natDegree := by
      rcases lt_trichotomy (J^2 * derivative L).natDegree
        ((Z+R+1)^2 * derivative J).natDegree with h|h|h
      · rw [hdc,natDegree_add_eq_right_of_natDegree_lt h] at hcr; omega
      · omega
      · rw [hdc,natDegree_add_eq_left_of_natDegree_lt h] at hcl; omega
    have hcomp : (derivative J*L).natDegree < (J*derivative L).natDegree := by
      rw [natDegree_mul hdj hl0,natDegree_mul hn hnl]; omega
    rw [hdz,natDegree_add_eq_right_of_natDegree_lt hcomp,natDegree_mul hn hnl] at hdzs
    omega
  rw [hdl,mul_zero,zero_add] at hdc
  have hr := short_deriv (p := (Z+R+1)^2) ⟨_,hdc⟩ (by rw [hzr]; omega)
  have hdj := (mul_eq_zero.mp (hdc.symm.trans hr)).resolve_left hzs
  exact ⟨by rw [hdz,hdj,hdl,zero_mul,mul_zero,zero_add],hdj⟩

/-- Eliminate B' and p' between the two derivatives. -/
lemma derivative_identity (Z p J R B : K[X]) (hz : 0 < Z.natDegree)
    (hf : p*J = f5 Z)
    (hr : R*Z^2 = 1 + (Z+1)*J + B*J^2)
    (hg : derivative (p^2+p+B) = 0) :
    derivative R = J*derivative Z + (Z^2+Z+1)*derivative J := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  rw [derivative_add,derivative_add,Decic.derivative_sq,zero_add] at hg
  have h0 := congrArg derivative hf
  rw [f5, show Z^4 = (Z^2)^2 by ring,show Z^3 = Z^2*Z by ring,derivative_mul,
    derivative_add,derivative_one,add_zero,derivative_add,derivative_add,derivative_add,
    derivative_mul,Decic.derivative_sq,Decic.derivative_sq,zero_mul,zero_add,zero_add,add_zero] at h0
  have h1 := congrArg derivative hr
  rw [derivative_mul,Decic.derivative_sq,mul_zero,add_zero,derivative_add,derivative_add,
    derivative_one,zero_add,derivative_mul,derivative_add,derivative_one,add_zero,
    derivative_mul,Decic.derivative_sq,mul_zero,add_zero] at h1
  apply mul_right_cancel₀ (pow_ne_zero 2 (ne_zero_of_natDegree_gt hz))
  unfold f5 at hf
  linear_combination h1 + J^2*hg - J*h0 + derivative J*hf +
    ((Z+1)*derivative J - Z^2*J*derivative Z) * h2

/-- The strict degree range in which a zero derivative of G forces
all four derivatives to vanish. A constant B is harmless here. -/
lemma unit_derivatives (Z p J B : K[X]) (hz : 0 < Z.natDegree)
    (hf : p*J = f5 Z) (hZ : Z^2 ∣ p^2+p+B)
    (hg : derivative (p^2+p+B) = 0)
    (hlo : 5*Z.natDegree+B.natDegree < 2*p.natDegree)
    (hhi : 2*p.natDegree ≤ 7*Z.natDegree) :
    derivative Z = 0 ∧ derivative p = 0 ∧ derivative B = 0 := by
  have hz0 := ne_zero_of_natDegree_gt hz
  have hfd := f5_degree Z hz
  have hn : p*J ≠ 0 := by
    rw [hf]; exact ne_zero_of_natDegree_gt (n := 0) (by rw [hfd]; omega)
  obtain ⟨hp,hj⟩ := mul_ne_zero_iff.mp hn
  have hsize := congrArg natDegree hf
  rw [natDegree_mul hp hj,hfd] at hsize
  obtain ⟨R,hr⟩ := Decic.exists_remainder Z p J B hf hZ
  have hc : R.natDegree < Z.natDegree := by
    by_cases hR0 : R = 0
    · rw [hR0,natDegree_zero]; exact hz
    have h := natDegree_add_le (1+(Z+1)*J) (B*J^2)
    rw [← hr,natDegree_mul hR0 (pow_ne_zero _ hz0),natDegree_pow,add_comm 1,natDegree_add_one] at h
    have h1 := natDegree_mul_le (p := Z+1) (q := J)
    rw [natDegree_add_one] at h1
    have h2 := natDegree_mul_le (p := B) (q := J^2)
    rw [natDegree_pow] at h2
    omega
  obtain ⟨L,hL⟩ := Decic.first_congruence Z J B R ⟨p,hf.symm.trans (mul_comm _ _)⟩ hr
  obtain ⟨dz,dj⟩ := collapse Z J R L (by omega) hc (by omega) hL
    (derivative_identity Z p J R B hz hf hr hg)
  have h := congrArg derivative hf
  rw [derivative_mul,dj,mul_zero,add_zero,f5,derivative_add,derivative_one,add_zero,
    derivative_add,derivative_add,derivative_add,derivative_pow,derivative_pow,
    Decic.derivative_sq,dz,mul_zero,mul_zero,zero_add,zero_add,zero_add] at h
  have dp := (mul_eq_zero.mp h).resolve_right hj
  rw [derivative_add,derivative_add,Decic.derivative_sq,dp,zero_add,zero_add] at hg
  exact ⟨dz,dp,hg⟩

lemma dvd_derivative {U V : K[X]} (h : U^2 ∣ V) : U^2 ∣ derivative V := by
  obtain ⟨T,hT⟩ := h
  rw [hT,derivative_mul,Decic.derivative_sq,zero_mul,zero_add]
  exact dvd_mul_right _ _

lemma H_square {Z H : K[X]} (h : Z^2 ∣ H^2+H+1)
    (hd : H.natDegree ≤ 2*Z.natDegree) : derivative H = 0 := by
  have hv := dvd_derivative h
  rw [derivative_add,derivative_one,add_zero,derivative_add,Decic.derivative_sq,zero_add] at hv
  exact short_deriv hv (by rw [natDegree_pow]; exact hd)

/-- The strong local bound for QQ. The option H = Z represents a
large H disk, where the original divisibility gives Z⁴ ∣ G. -/
theorem unit_QQ [PerfectRing K 2] (Z p B H : K[X])
    (hz : 0 < Z.natDegree) (hf : p ∣ f5 Z) (hg : (Z*H)^2 ∣ p^2+p+B)
    (hh : H = Z ∨ Z^2 ∣ H^2+H+1)
    (hd : Z.natDegree ≤ H.natDegree) (hd' : H.natDegree ≤ 2*Z.natDegree)
    (hhi : 2*p.natDegree ≤ 7*Z.natDegree) :
    2*p.natDegree ≤ 5*Z.natDegree+B.natDegree := by
  by_contra! hlo
  have hZ := dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right Z H) 2) hg
  have hder := dvd_derivative hg
  have hdg : derivative (p^2+p+B) = 0 := by
    rw [add_assoc,derivative_add,Decic.derivative_sq,zero_add] at hder ⊢
    apply short_deriv hder
    rw [natDegree_pow,natDegree_mul (ne_zero_of_natDegree_gt hz)
      (ne_zero_of_natDegree_gt (hz.trans_le hd))]
    exact (natDegree_add_le p B).trans (by omega)
  obtain ⟨J,hJ⟩ := hf
  obtain ⟨dz,dp,db⟩ := unit_derivatives Z p J B hz hJ.symm hZ hdg hlo hhi
  have dh : derivative H = 0 := by
    rcases hh with he|he
    · rwa [he]
    · exact H_square he hd'
  obtain ⟨z,ez⟩ := dsquare_root dz
  obtain ⟨x,ex⟩ := dsquare_root dp
  obtain ⟨b,eb⟩ := dsquare_root db
  obtain ⟨h,eh⟩ := dsquare_root dh
  have nz := congrArg natDegree ez
  have nx := congrArg natDegree ex
  have nb := congrArg natDegree eb
  have nh := congrArg natDegree eh
  rw [natDegree_pow] at nz nx nb nh
  have hxf : x ∣ f5 z := by
    apply sqcancel
    rw [← ex,← f5_sq,← ez]
    exact ⟨_,hJ⟩
  have hxg : (z*h)^2 ∣ x^2+x+b := by
    apply sqcancel
    rw [add_pow_char _ _ 2, add_pow_char _ _ 2, mul_pow z,← ex,← eb,← ez,← eh]
    exact hg
  have hhh : h = z ∨ z^2 ∣ h^2+h+1 := by
    rw [ez,eh,f_sq] at hh
    rcases hh with he | he
    · exact Or.inl (frobenius_inj K[X] 2 he)
    · exact Or.inr (sqcancel he)
  have hsmall := unit_QQ z x b h (by omega) hxf hxg hhh (by omega) (by omega) (by omega)
  omega
termination_by Z.natDegree
decreasing_by
  simp only [natDegree_pow] at *
  omega

end OddPerfect.Double
