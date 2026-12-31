import Double
import Mathlib.Basic.Real.Basic

/-!
# Characteristic-zero degree estimates for the decic problem

These are polynomial statements on a common parameter with one pole.
The construction of the parameter and the proof that A is nonconstant
are separate from the estimates proved here. The integer-valued points
are not needed: the constant remainder is ruled out over the reals.
-/

open Polynomial

namespace OddPerfect.Entry

open OddPerfect.Decic (f5 f5_degree)

lemma pred_deg (Z : ℝ[X]) : (Z-1).natDegree = Z.natDegree := by
  rw [← map_one (C : ℝ →+* ℝ[X]),natDegree_sub_C]

lemma pred_ne {Z : ℝ[X]} (hz : 0 < Z.natDegree) : Z-1 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rwa [pred_deg])

lemma eleven (W p V : ℝ[X]) (hv : (W-1)*p*V = W^11-1) :
    W*(W-1)*derivative p*V - 11*derivative W =
      p*((10*W-11)*derivative W*V-W*(W-1)*derivative V) := by
  have dW := congrArg derivative hv
  simp only [derivative_mul,map_sub,derivative_one,sub_zero,derivative_pow,
    Nat.cast_ofNat,map_ofNat] at dW
  linear_combination W*dW - 11*derivative W*hv

/-- The two cyclotomic relations force an asymmetric degree inequality.
The strict hypothesis 5 deg Z > 11 deg W distinguishes the two terms. -/
theorem joint_degrees (Z W p J V : ℝ[X]) (hw : 0 < W.natDegree)
    (hl : 11*W.natDegree < 5*Z.natDegree)
    (hf : p*J = f5 Z) (hv : (W-1)*p*V = W^11-1) :
    2*p.natDegree < 6*Z.natDegree+W.natDegree ∧
    p.natDegree + V.natDegree = 10*W.natDegree ∧
    p.natDegree + J.natDegree = 4*Z.natDegree := by
  have hz : 0 < Z.natDegree := by omega
  have hnz := ne_zero_of_natDegree_gt hz
  have hnw := ne_zero_of_natDegree_gt hw
  have hn : p*J ≠ 0 := by
    rw [hf]; exact ne_zero_of_natDegree_gt (n := 0) (by rw [f5_degree Z hz]; omega)
  obtain ⟨hp,hj⟩ := mul_ne_zero_iff.mp hn
  have hv0 : (W-1)*p*V ≠ 0 := by
    rw [hv]; exact pred_ne (by rw [natDegree_pow]; omega)
  have hV := (mul_ne_zero_iff.mp hv0).2
  have h1 := congrArg natDegree hf
  rw [natDegree_mul hp hj,f5_degree Z hz] at h1
  have h2 := congrArg natDegree hv
  rw [natDegree_mul (mul_ne_zero (pred_ne hw) hp) hV,natDegree_mul (pred_ne hw) hp,
    pred_deg,pred_deg,natDegree_pow] at h2
  have hZ : (Z-1)*p*J = Z^5-1 := by rw [mul_assoc,hf,f5]; ring
  have dZ := congrArg derivative hZ
  simp only [derivative_mul,map_sub,derivative_one,sub_zero,derivative_pow,
    Nat.cast_ofNat,map_ofNat] at dZ
  have hZ' : Z*(Z-1)*derivative p*J - 5*derivative Z =
      p*((4*Z-5)*derivative Z*J-Z*(Z-1)*derivative J) := by
    linear_combination Z*dZ - 5*derivative Z*hZ
  have hW' := eleven W p V hv
  let U := 11*derivative W*J*Z*(Z-1)
  let T := 5*derivative Z*V*W*(W-1)
  have hd : p ∣ U-T := by
    refine ⟨((4*Z-5)*derivative Z*J-Z*(Z-1)*derivative J)*W*(W-1)*V -
      ((10*W-11)*derivative W*V-W*(W-1)*derivative V)*Z*(Z-1)*J,?_⟩
    unfold U T
    linear_combination W*(W-1)*V*hZ' - Z*(Z-1)*J*hW'
  have hw' := derivative_ne_zero.mpr hw.ne'
  have hz' := derivative_ne_zero.mpr hz.ne'
  have hU : U.natDegree = W.natDegree-1+J.natDegree+Z.natDegree+Z.natDegree := by
    have ht : (11 : ℝ[X]) ≠ 0 := by norm_num
    unfold U
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hw') hj) hnz) (pred_ne hz),
      natDegree_mul (mul_ne_zero (mul_ne_zero ht hw') hj) hnz,
      natDegree_mul (mul_ne_zero ht hw') hj,natDegree_mul ht hw',
      natDegree_ofNat,natDegree_derivative,pred_deg,zero_add]
  have hT : T.natDegree = Z.natDegree-1+V.natDegree+W.natDegree+W.natDegree := by
    have ht : (5 : ℝ[X]) ≠ 0 := by norm_num
    unfold T
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hz') hV) hnw) (pred_ne hw),
      natDegree_mul (mul_ne_zero (mul_ne_zero ht hz') hV) hnw,
      natDegree_mul (mul_ne_zero ht hz') hV,natDegree_mul ht hz',
      natDegree_ofNat,natDegree_derivative,pred_deg,zero_add]
  have ht : (U-T).natDegree = U.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have hpd := natDegree_le_of_dvd hd (ne_zero_of_natDegree_gt (n := 0) (by omega))
  omega

/-- Over the reals the resultant of Φ₅(Z) and c Z² - 2Z - 1 is strictly
positive for every constant c. This also permits a zero remainder. -/
theorem no_constant (Z J : ℝ[X]) (c : ℝ) (hj : 0 < J.natDegree)
    (hf : J ∣ f5 Z) (hc : J ∣ C c * Z^2 - 2*Z - 1) : False := by
  let y := C c
  let U := (y^4+3*y^3+8*y^2+8*y)*(1-Z)+y^2+12*y+16
  let V := (y^3+3*y^2+8*y+8)*Z^3+(2*y^2+5*y+4)*Z^2+
    (y^2+6*y+6)*Z+3*y+5
  let r := c^4+3*c^3+9*c^2+17*c+11
  have hr : 0 < r := by
    unfold r
    linarith only [sq_nonneg (2*c^2+3*c),sq_nonneg (27*c+34)]
  have he : C r = U*f5 Z + V*(C c * Z^2-2*Z-1) := by
    unfold r U V y f5
    simp only [map_add,map_pow,map_mul,map_ofNat]
    ring
  have hd : J ∣ C r := by
    rw [he]; exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hc _)
  have hn := natDegree_le_of_dvd hd (C_ne_zero.mpr hr.ne')
  rw [natDegree_C] at hn
  omega

lemma remainder (Z p B J : ℝ[X]) (hf : p*J = f5 Z) (hg : Z^2 ∣ p^2+p+B) :
    Z^2 ∣ 1+2*Z+(Z+1)*J+B*J^2 := by
  obtain ⟨G,hG⟩ := hg
  let T := Z^2+Z+1
  have h : p*J = 1+Z+Z^2*T := by rw [hf]; unfold f5 T; ring
  refine ⟨G*J^2-1-2*(1+Z)*T-Z^2*T^2-T*J,?_⟩
  linear_combination J^2*hG - (p*J+1+Z+Z^2*T+J)*h

/-- The strict bound on q follows with no condition on H. -/
theorem strict_six (Z W p q A J V : ℝ[X]) (hw : 0 < W.natDegree)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) (ha : A ≠ 0)
    (hl : 11*W.natDegree < 5*Z.natDegree)
    (hf : p*J = f5 Z) (hv : (W-1)*p*V = W^11-1)
    (he : p^2+p+1 = A*q) (hqq : Z^2 ∣ q+1) :
    q.natDegree < 6*Z.natDegree := by
  obtain ⟨h1,_,h2⟩ := joint_degrees Z W p J V hw hl hf hv
  have h3 := congrArg natDegree he
  rw [Double.fdeg hp,natDegree_mul ha (ne_zero_of_natDegree_gt hq)] at h3
  by_contra! h6
  have hj : 0 < J.natDegree := by omega
  have hg : Z^2 ∣ p^2+p+(A+1) := by
    rw [show p^2+p+(A+1) = (p^2+p+1)+A by ring,he,
      show A*q+A = A*(q+1) by ring]
    exact dvd_mul_of_dvd_right hqq _
  obtain ⟨U,hu⟩ := remainder Z p (A+1) J hf hg
  have hdeg : U.natDegree = 0 := by
    by_cases hn : U = 0
    · rw [hn,natDegree_zero]
    have h := natDegree_add_le (1+2*Z+(Z+1)*J) ((A+1)*J^2)
    rw [hu,natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0)
      (p := Z) (by omega))) hn, natDegree_pow] at h
    have ha1 := natDegree_add_le (1+2*Z) ((Z+1)*J)
    rw [add_comm 1,natDegree_add_one] at ha1
    rw [add_comm 1] at h
    have ha2 := natDegree_mul_le (p := (2 : ℝ[X])) (q := Z)
    rw [natDegree_ofNat] at ha2
    have ha3 := natDegree_mul_le (p := Z+1) (q := J)
    rw [natDegree_add_one] at ha3
    have ha4 := natDegree_mul_le (p := A+1) (q := J^2)
    rw [natDegree_add_one,natDegree_pow] at ha4
    omega
  apply no_constant Z J (U.coeff 0) hj ⟨p,hf.symm.trans (mul_comm _ _)⟩
  rw [← eq_C_of_natDegree_eq_zero hdeg]
  refine ⟨(Z+1)+(A+1)*J,?_⟩
  linear_combination -hu

/-- The one-pole input. The quotient V may be constant. The lower
bound on deg A is used to get Q < 2P, but not for Q < 6R. -/
structure Data (n : ℕ) (P Q R : ℝ) where
  W : ℝ[X]
  Z : ℝ[X]
  p : ℝ[X]
  q : ℝ[X]
  A : ℝ[X]
  J : ℝ[X]
  V : ℝ[X]
  hw : 0 < W.natDegree
  hp : 0 < p.natDegree
  hq : 0 < q.natDegree
  ha : 0 < A.natDegree
  hl : 11*W.natDegree < 5*Z.natDegree
  hf : p*J = f5 Z
  hv : (W-1)*p*V = W^11-1
  he : p^2+p+1 = A*q
  hqq : Z^2 ∣ q+1
  nW : W.natDegree = n
  nP : (p.natDegree : ℝ) = n*P
  nQ : (q.natDegree : ℝ) = n*Q
  nR : (Z.natDegree : ℝ) = n*R

variable {n : ℕ} {P Q R : ℝ}

theorem Data.bounds (F : Data n P Q R) :
    0 < Q ∧ Q < 2*P ∧ P ≤ 10 ∧ 2*P < 7*R ∧ Q < 6*R := by
  obtain ⟨h1,h2,_⟩ := joint_degrees _ _ _ _ _ F.hw F.hl F.hf F.hv
  have h6 := strict_six _ _ _ _ _ _ _ F.hw F.hp F.hq
    (ne_zero_of_natDegree_gt F.ha) F.hl F.hf F.hv F.he F.hqq
  have h3 := congrArg natDegree F.he
  rw [Double.fdeg F.hp,natDegree_mul (ne_zero_of_natDegree_gt F.ha)
    (ne_zero_of_natDegree_gt F.hq)] at h3
  have hl := F.hl
  have hn : 0 < (n : ℝ) := by exact_mod_cast F.nW ▸ F.hw
  have hp : 2*F.p.natDegree < 7*F.Z.natDegree := by omega
  have hq : F.q.natDegree < 2*F.p.natDegree := by have := F.ha; omega
  have ht : F.p.natDegree ≤ 10*n := by rw [F.nW] at h2; omega
  have hr1 : 0 < (F.q.natDegree : ℝ) := by exact_mod_cast F.hq
  have hr2 : (F.q.natDegree : ℝ) < 2*F.p.natDegree := by exact_mod_cast hq
  have hr3 : (F.p.natDegree : ℝ) ≤ 10*n := by exact_mod_cast ht
  have hr4 : 2*(F.p.natDegree : ℝ) < 7*F.Z.natDegree := by exact_mod_cast hp
  have hr5 : (F.q.natDegree : ℝ) < 6*F.Z.natDegree := by exact_mod_cast h6
  rw [F.nQ] at hr1 hr2 hr5
  rw [F.nP] at hr2 hr3 hr4
  rw [F.nR] at hr4 hr5
  refine ⟨pos_of_mul_pos_right hr1 hn.le,?_,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hr2]
  · apply le_of_mul_le_mul_left _ hn
    linarith only [hr3]
  · apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hr4]
  · apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hr5]

/-- The product survives the derivative with one copy removed from
each base, even if W and Z have common roots. -/
theorem row_derivative (Z W H : ℝ[X]) (k : ℕ)
    (h : Z^2 * W^k ∣ H^2+H+1) :
    Z*W^(k-1) ∣ derivative H := by
  have hc : IsCoprime (H^2+H+1) (2*H+1) := by
    have h3 : C (3 : ℝ) * C (1/3 : ℝ) = (1 : ℝ[X]) := by
      rw [← map_mul]; norm_num
    rw [map_ofNat] at h3
    refine ⟨4*C (1/3 : ℝ),-(2*H+1)*C (1/3 : ℝ),?_⟩
    linear_combination h3
  have hd : Z*W^(k-1) ∣ H^2+H+1 :=
    dvd_trans (mul_dvd_mul (dvd_pow_self Z (by decide : 2 ≠ 0))
      (pow_dvd_pow W (Nat.sub_le k 1))) h
  apply (hc.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left
  rw [show (2*H+1)*derivative H = derivative (H^2+H+1) by
    rw [sq,derivative_add,derivative_add,derivative_mul,derivative_one]; ring]
  obtain ⟨V,hV⟩ := h
  rw [hV]
  cases k with
  | zero =>
    refine ⟨2*derivative Z*V + Z*derivative V,?_⟩
    simp only [Nat.zero_sub,pow_zero,mul_one,sq,derivative_mul]
    ring
  | succ k =>
    refine ⟨2*derivative Z*W*V+Z*(C ((k+1 : ℕ) : ℝ)*derivative W*V+W*derivative V),?_⟩
    rw [derivative_mul,derivative_mul,derivative_pow,derivative_pow]
    simp only [Nat.add_sub_cancel, Nat.reduceSub,Nat.cast_ofNat,map_ofNat,pow_succ]
    ring

structure Supply (F : Data n P Q R) (s : ℝ) (k : ℕ) where
  H : ℝ[X]
  hH : 0 < H.natDegree
  hf : F.Z^2 * F.W^k ∣ H^2+H+1
  nH : (H.natDegree : ℝ) = n*s

theorem Supply.bounds {F : Data n P Q R} {s : ℝ} {k : ℕ} (T : Supply F s k) :
    R < s ∧ 2*R+k ≤ 2*s ∧ R+k-1 < s := by
  have hz : 0 < F.Z.natDegree := by have := F.hl; omega
  have hz0 := ne_zero_of_natDegree_gt hz
  have hw0 := ne_zero_of_natDegree_gt F.hw
  have hs := natDegree_le_of_dvd T.hf
    (ne_zero_of_natDegree_gt (n := 0) (by rw [Double.fdeg T.hH]; have := T.hH; omega))
  have hd := natDegree_le_of_dvd (row_derivative _ _ _ _ T.hf) (derivative_ne_zero.mpr T.hH.ne')
  rw [natDegree_mul (pow_ne_zero _ hz0) (pow_ne_zero _ hw0),natDegree_pow,
    natDegree_pow,Double.fdeg T.hH,F.nW] at hs
  rw [natDegree_mul hz0 (pow_ne_zero _ hw0),natDegree_pow,F.nW,natDegree_derivative] at hd
  have hn : 0 < (n : ℝ) := by exact_mod_cast F.nW ▸ F.hw
  have hs' : 2*(F.Z.natDegree : ℝ)+k*(n : ℝ) ≤ 2*T.H.natDegree := by exact_mod_cast hs
  have hd0 : F.Z.natDegree + (k-1)*n < T.H.natDegree := by omega
  have hd1 : (F.Z.natDegree : ℝ) + ((k-1 : ℕ) : ℝ)*n < T.H.natDegree := by exact_mod_cast hd0
  rw [F.nR,T.nH] at hd1 hs'
  have hkn : 0 ≤ ((k-1 : ℕ) : ℝ)*(n : ℝ) := by positivity
  have hk : (k : ℝ) - 1 ≤ ((k-1 : ℕ) : ℝ) := by
    cases k with
    | zero => norm_num
    | succ k => simp
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hkn,hd1]
  · apply le_of_mul_le_mul_left _ hn
    linarith only [hs']
  · apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hd1,mul_le_mul_of_nonneg_right hk hn.le]

end OddPerfect.Entry

#print axioms OddPerfect.Entry.Data.bounds
#print axioms OddPerfect.Entry.Supply.bounds
