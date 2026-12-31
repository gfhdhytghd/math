import Endpoint
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A differential obstruction at a triple fibre

F₅(T) = H D and W³ ∣ H²+H+1. The interpolation identity is valid
over an arbitrary commutative ring. There is no cancellation of D, D′,
or F₅′(T) in a residue ring. For the one-pole degree calculation we
work over ℝ. In that case all degrees are unnormalized.
-/

namespace OddPerfect.Triple

section Universal

variable {A : Type*} [CommRing A]

def F (x : A) := x^4+x^3+x^2+x+1

def G (x : A) := 4*x^3+3*x^2+2*x+1

def U (x s : A) := (27*s+15)*x^3 - 8*s*x^2 + (5*s+5)*x + s+5

def V (x s : A) :=
  -(221*s^2+150*s+25)*x^2 + (108*s^2+105*s+25)*x - 17*s^2-5*s

def L (x s : A) :=
  (452*s^3+360*s^2)*x - 309*s^3-450*s^2-450*s-125

def form (x s u v : A) := U x s * v^2 + V x s * u*v + L x s * u^2

/-- One certificate for all the coefficients of the differential form. -/
theorem interpolation (x h u : A) :
    form x (-(h+1)*F x) u (-(h+1)*G x*u) =
      25*(h^2+h+1)*((h+1)*(4*x+13)*F x-5)*u^2 := by
  unfold form U V L F G
  ring

lemma vanishing (x h s u v : A) (h3 : h^2+h+1 = 0)
    (h5 : F x = h*s) (hd : G x*u = h*v) :
    form x s u v = 0 := by
  have hs : s = -(h+1)*F x := by
    rw [h5]
    linear_combination s*h3
  have hv : v = -(h+1)*G x*u := by
    rw [mul_assoc,hd]
    linear_combination v*h3
  rw [hs,hv,interpolation,h3,mul_zero,zero_mul,zero_mul]

end Universal

open Polynomial

private lemma mod_dvd (W T H D u v : ℝ[X]) (h : W^2 ∣ H^2+H+1)
    (h5 : F T = H*D) (hd : W^2 ∣ G T*u-H*v) :
    W^2 ∣ form T D u v := by
  let I : Ideal (ℝ[X]) := Ideal.span {W^2}
  let π := Ideal.Quotient.mk I
  have hz (a : ℝ[X]) : π a = 0 ↔ W^2 ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have h3 := (hz _).mpr h
  have hf := congrArg π h5
  have hu := (hz _).mpr hd
  unfold F at hf
  unfold G at hu
  simp only [map_add,map_sub,map_one,map_mul,map_pow,map_ofNat] at h3 hf hu
  apply (hz _).mp
  unfold form U V L
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
  exact vanishing (π T) (π H) (π D) (π u) (π v) h3 hf (sub_eq_zero.mp hu)

/-- The double zero obtained at *every* root of W, with multiplicity. -/
theorem form_dvd (W T H D : ℝ[X]) (h : W^3 ∣ H^2+H+1)
    (h5 : F T = H*D) :
    W^2 ∣ form T D (derivative T) (derivative D) := by
  have h2 := dvd_trans (pow_dvd_pow W (by decide : 2 ≤ 3)) h
  apply mod_dvd _ _ _ _ _ _ h2 h5
  have dh : W^2 ∣ (2*H+1)*derivative H := by
    obtain ⟨Q,hq⟩ := h
    refine ⟨3*derivative W*Q+W*derivative Q,?_⟩
    have hh := congrArg derivative hq
    simp only [pow_succ,pow_zero,derivative_add,derivative_mul,derivative_one] at hh
    linear_combination hh
  have hd : W^2 ∣ derivative H := by
    obtain ⟨R,hr⟩ := h2
    obtain ⟨S,hs⟩ := dh
    refine ⟨C (1/3)*(4*R*derivative H-(2*H+1)*S),?_⟩
    have hc : (3 : ℝ[X])*C (1/3) = 1 := by
      rw [← C_ofNat,← map_mul]
      norm_num
    linear_combination (4*derivative H*C (1/3))*hr - (2*H+1)*C (1/3)*hs - derivative H*hc
  have he : G T*derivative T-H*derivative D = derivative H*D := by
    have ht := congrArg derivative h5
    unfold F at ht
    simp only [pow_succ,pow_zero,derivative_add,derivative_mul,derivative_one] at ht
    unfold G
    linear_combination ht
  rw [he]
  exact dvd_mul_of_dvd_left hd _

section Homogeneous

variable {A : Type*} [CommRing A]

def Fh (x a : A) := x^4 + x^3*a + x^2*a^2 + x*a^3 + a^4

def Gh (x a : A) := 4*x^3 + 3*x^2*a + 2*x*a^2 + a^3

def Uh (x s a b : A) :=
  (27*s+15*b)*x^3 - 8*s*x^2*a + (5*s+5*b)*x*a^2 + (s+5*b)*a^3

def Vh (x s a b : A) :=
  -(221*s^2+150*s*b+25*b^2)*x^2 + (108*s^2+105*s*b+25*b^2)*x*a -
    (17*s^2+5*s*b)*a^2

def Lh (x s a b : A) :=
  (452*s^3+360*s^2*b)*x - (309*s^3+450*s^2*b+450*s*b^2+125*b^3)*a

def homogeneous (x s u v a b : A) := Uh x s a b*v^2 + Vh x s a b*u*v + Lh x s a b*u^2

lemma cleared (x h s u v a b c : A) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (hab : a^4 = c*b) (h3 : h^2+h*c+c^2 = 0)
    (h5 : Fh x a = h*s) (hd : Gh x a*u = h*v) :
    homogeneous x s u v a b = 0 := by
  obtain ⟨X,rfl⟩ := (ha.dvd : a ∣ x)
  obtain ⟨S,rfl⟩ := (hb.dvd : b ∣ s)
  obtain ⟨H,rfl⟩ := (hc.dvd : c ∣ h)
  obtain ⟨U,rfl⟩ := (ha.dvd : a ∣ u)
  obtain ⟨V,rfl⟩ := (hb.dvd : b ∣ v)
  have h₃ : H^2+H+1=0 := by
    apply (hc.pow 2).mul_left_cancel
    linear_combination h3
  have h₅ : F X = H*S := by
    apply (ha.pow 4).mul_left_cancel
    unfold Fh at h5
    unfold F
    linear_combination h5 - H*S*hab
  have h₁ : G X*U = H*V := by
    apply (ha.pow 4).mul_left_cancel
    unfold Gh at hd
    unfold G
    linear_combination hd - H*V*hab
  have hz := vanishing X H S U V h₃ h₅ h₁
  unfold form OddPerfect.Triple.U OddPerfect.Triple.V L at hz
  unfold homogeneous Uh Vh Lh
  linear_combination (a^3*b^3)*hz

end Homogeneous

/-- On the cleared numerator P of P/X^m, the logarithmic derivative
in the parameter has numerator shift P m. -/
noncomputable def shift (P : ℝ[X]) (m : ℕ) := derivative P*X - (m : ℝ[X])*P

private lemma euler_X (m : ℕ) :
    derivative (X^m : ℝ[X])*X = (m : ℝ[X])*X^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_X_pow, Nat.add_sub_cancel, mul_assoc,← pow_succ]
    simp

private lemma diff_Fh (T : ℝ[X]) (m : ℕ) :
    shift (Fh T (X^m)) (4*m) = Gh T (X^m)*shift T m := by
  unfold shift Fh Gh
  simp only [derivative_add,derivative_mul,Nat.cast_mul,Nat.cast_ofNat,
    pow_succ,pow_zero,derivative_one]
  linear_combination (T^3+2*T^2*X^m+3*T*(X^m)^2+4*(X^m)^3)*euler_X m

private lemma diff_product (H D : ℝ[X]) (l d : ℕ) :
    shift (H*D) (l+d) = shift H l*D + H*shift D d := by
  unfold shift
  rw [derivative_mul,Nat.cast_add]
  ring

private lemma diff_f (H : ℝ[X]) (l : ℕ) :
    shift (H^2+H*X^l+(X^l)^2) (2*l) = (2*H+X^l)*shift H l := by
  unfold shift
  simp only [derivative_add,derivative_mul,Nat.cast_mul,Nat.cast_ofNat,
    pow_succ,pow_zero,derivative_one]
  linear_combination (H+2*X^l)*euler_X l

private lemma shift_dvd (W H : ℝ[X]) (l : ℕ)
    (hc : IsCoprime W (X^l)) (h : W^3 ∣ H^2+H*X^l+(X^l)^2) :
    W^2 ∣ shift H l := by
  have h2 := dvd_trans (pow_dvd_pow W (by decide : 2 ≤ 3)) h
  have dh : W^2 ∣ (2*H+X^l)*shift H l := by
    rw [← diff_f]
    obtain ⟨Q,hq⟩ := h
    rw [hq]
    unfold shift
    apply dvd_sub
    · refine ⟨(3*derivative W*Q+W*derivative Q)*X,?_⟩
      simp only [pow_succ,pow_zero,derivative_mul,derivative_one]
      ring
    · apply dvd_mul_of_dvd_right
      rw [← hq]
      exact h2
  apply (hc.pow_left.pow_right (n := 2)).dvd_of_dvd_mul_left
  obtain ⟨R,hr⟩ := h2
  obtain ⟨S,hs⟩ := dh
  refine ⟨C (1/3)*(4*R*shift H l-(2*H+X^l)*S),?_⟩
  have hc3 : (3 : ℝ[X])*C (1/3) = 1 := by
    rw [← C_ofNat,← map_mul]
    norm_num
  linear_combination (4*shift H l*C (1/3))*hr - (2*H+X^l)*C (1/3)*hs -
    (X^l)^2*shift H l*hc3

lemma homogeneous_dvd (W T H D : ℝ[X]) (m l d : ℕ) (hml : 4*m=l+d)
    (hc : IsCoprime W (X^l)) (ha : IsCoprime W (X^m)) (hb : IsCoprime W (X^d))
    (h : W^3 ∣ H^2+H*X^l+(X^l)^2) (hf : Fh T (X^m) = H*D) :
    W^2 ∣ homogeneous T D (shift T m) (shift D d) (X^m) (X^d) := by
  let I : Ideal (ℝ[X]) := Ideal.span {W^2}
  let π := Ideal.Quotient.mk I
  have hz (a : ℝ[X]) : π a = 0 ↔ W^2 ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have unit (a : ℝ[X]) (hu : IsCoprime W a) : IsUnit (π a) := by
    obtain ⟨r,s,hv⟩ := hu.pow_left (m := 2)
    have he := congrArg π hv
    rw [map_add,map_mul, (hz _).mpr (dvd_refl _),mul_zero,zero_add,map_mul,map_one] at he
    exact IsUnit.of_mul_eq_one (π s) ((mul_comm _ _).trans he)
  have h3 := (hz _).mpr (dvd_trans (pow_dvd_pow W (by decide : 2 ≤ 3)) h)
  have h5 := congrArg π hf
  have hd := (hz _).mpr (show W^2 ∣ Gh T (X^m)*shift T m - H*shift D d by
    rw [← diff_Fh,hf,hml,diff_product,add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (shift_dvd W H l hc h) _)
  have h4 : π (X^m)^4 = π (X^l)*π (X^d) := by
    rw [← map_pow,← map_mul,← pow_add,← pow_mul,mul_comm m,hml]
  unfold Fh at h5
  unfold Gh at hd
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at h3 h5 hd
  apply (hz _).mp
  unfold homogeneous Uh Vh Lh
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
  exact cleared (π T) (π H) (π D) (π (shift T m)) (π (shift D d)) _ _ _
    (unit _ ha) (unit _ hb) (unit _ hc) h4 h3 h5 (sub_eq_zero.mp hd)

private structure Top (P : ℝ[X]) (n : ℕ) (a : ℝ) : Prop where
  le : P.natDegree ≤ n
  eq : P.coeff n = a

namespace Top
variable {P Q : ℝ[X]} {a b : ℝ} {n m : ℕ}

private lemma usual (P : ℝ[X]) : Top P P.natDegree P.leadingCoeff :=
  ⟨le_rfl,coeff_natDegree⟩

private lemma low (hp : P.natDegree < n) : Top P n 0 :=
  ⟨hp.le,coeff_eq_zero_of_natDegree_lt hp⟩

private lemma mul (hp : Top P n a) (hq : Top Q m b) :
    Top (P*Q) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.le hq.le),by
    rw [coeff_mul_add_eq_of_natDegree_le hp.le hq.le,hp.eq,hq.eq]⟩

private lemma pow (hp : Top P n a) (k : ℕ) : Top (P^k) (k*n) (a^k) := by
  induction k with
  | zero => simp only [pow_zero,zero_mul]; exact ⟨by simp,by simp⟩
  | succ k h =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact mul h hp

private lemma add (hp : Top P n a) (hq : Top Q m b) (he : n = m := by omega) :
    Top (P+Q) n (a+b) := by
  subst m
  exact ⟨(natDegree_add_le _ _).trans (max_le hp.le hq.le),by rw [coeff_add,hp.eq,hq.eq]⟩

private lemma sub (hp : Top P n a) (hq : Top Q m b) (he : n = m := by omega) :
    Top (P-Q) n (a-b) := by
  subst m
  exact ⟨(natDegree_sub_le _ _).trans (max_le hp.le hq.le),by rw [coeff_sub,hp.eq,hq.eq]⟩

private lemma neg (hp : Top P n a) : Top (-P) n (-a) :=
  ⟨by rw [natDegree_neg]; exact hp.le,by rw [coeff_neg,hp.eq]⟩

private lemma scale (k : ℕ) (hp : Top P n a) :
    Top ((k:ℝ[X])*P) n ((k:ℝ)*a) := by
  have hk : Top (k:ℝ[X]) 0 (k:ℝ) := by
    refine ⟨by simp,?_⟩
    rw [← map_natCast (C : ℝ →+* ℝ[X]),coeff_C_zero]
  simpa only [zero_add] using hk.mul hp

private lemma weighted (P : ℝ[X]) (m : ℕ) :
    Top (shift P m) P.natDegree (((P.natDegree:ℝ)-m)*P.leadingCoeff) := by
  have hp : Top (derivative P*X) P.natDegree ((P.natDegree:ℝ)*P.leadingCoeff) := by
    constructor
    · by_cases he : derivative P = 0
      · simp [he]
      rw [natDegree_mul_X he]
      exact natDegree_derivative_lt (derivative_ne_zero.mp he)
    · rw [← coeff_natDegree]
      generalize P.natDegree=n
      cases n with
      | zero => simp
      | succ n => rw [coeff_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]
  rw [sub_mul]
  exact hp.sub ((usual P).scale m)

end Top

private lemma homogeneous_top {T D u v a b : ℝ[X]} {n k : ℕ} {x s U V A B : ℝ}
    (ht : Top T n x) (hd : Top D k s) (hu : Top u n U) (hv : Top v k V)
    (ha : Top a n A) (hb : Top b k B) :
    Top (homogeneous T D u v a b) (3*(n+k)) (homogeneous x s U V A B) := by
  have h1 : Top (Uh T D a b) (k+3*n) (Uh x s A B) :=
    ((((hd.scale 27).add (hb.scale 15)).mul (ht.pow 3)).sub
      (((hd.scale 8).mul (ht.pow 2)).mul ha) |>.add
      ((((hd.scale 5).add (hb.scale 5)).mul ht).mul (ha.pow 2))).add
      ((hd.add (hb.scale 5)).mul (ha.pow 3))
  have h2 : Top (Vh T D a b) (2*k+2*n) (Vh x s A B) :=
    ((((((hd.pow 2).scale 221).add (((hd.scale 150).mul hb))).add
      ((hb.pow 2).scale 25)).neg.mul (ht.pow 2)).add
       ((((((hd.pow 2).scale 108).add ((hd.scale 105).mul hb)).add
         ((hb.pow 2).scale 25)).mul ht).mul ha)).sub
       ((((hd.pow 2).scale 17).add ((hd.scale 5).mul hb)).mul (ha.pow 2))
  have h3 : Top (Lh T D a b) (3*k+n) (Lh x s A B) :=
    ((((hd.pow 3).scale 452).add (((hd.pow 2).scale 360).mul hb)).mul ht).sub
      ((((((hd.pow 3).scale 309).add (((hd.pow 2).scale 450).mul hb)).add
        ((hd.scale 450).mul (hb.pow 2))).add ((hb.pow 3).scale 125)).mul ha)
  rw [show 3*(n+k)=k+3*n+2*k by omega]
  exact ((h1.mul (hv.pow 2)).add ((h2.mul hu).mul hv)).add (h3.mul (hu.pow 2))

private lemma dominant (x s t d b : ℝ) (hx : x ≠ 0) (hs : 0 < s) (ht : 0 < t)
    (hd : d < 4*t) (hb : 0 ≤ b) (hz : b*d = 0) :
    homogeneous x s (t*x) (d*s) 0 b ≠ 0 := by
  have he : homogeneous x s (t*x) (d*s) 0 b =
      x^3*s*(s^2*(4*t-d)*(113*t-27*d)+360*b*s*t^2) := by
    unfold homogeneous Uh Vh Lh
    linear_combination x^3*s*(15*s*d-150*s*t-25*b*t)*hz
  rw [he]
  have pos : 0 < s^2*(4*t-d)*(113*t-27*d) := by
    exact mul_pos (mul_pos (pow_pos hs 2) (sub_pos.mpr hd)) (by linarith)
  have nonneg : 0 ≤ 360*b*s*t^2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) hs.le) (sq_nonneg _)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) hs.ne')
    (add_pos_of_pos_of_nonneg pos nonneg).ne'

private lemma homogeneous_degree (T D : ℝ[X]) (m d : ℕ)
    (ht : m < T.natDegree) (hd : d ≤ D.natDegree)
    (hs : 0 < D.leadingCoeff)
    (hsize : D.natDegree + 4*m < 4*T.natDegree + d) :
    let N := homogeneous T D (shift T m) (shift D d) (X^m) (X^d)
    N ≠ 0 ∧ N.natDegree = 3*(T.natDegree+D.natDegree) := by
  intro N
  obtain ⟨b,hb,hn,hbd⟩ : ∃ b : ℝ, Top (X^d) D.natDegree b ∧
      0 ≤ b ∧ b*((D.natDegree:ℝ)-d) = 0 := by
    rcases hd.eq_or_lt with he|he
    · refine ⟨1,?_,zero_le_one,?_⟩
      · rw [← he]; exact ⟨(natDegree_X_pow _).le,coeff_X_pow_self _⟩
      · rw [he,sub_self,mul_zero]
    · exact ⟨0,Top.low (by rwa [natDegree_X_pow]),le_rfl,zero_mul _⟩
  have ha : Top (X^m) T.natDegree 0 := Top.low (by rwa [natDegree_X_pow])
  have h := homogeneous_top (Top.usual T) (Top.usual D)
    (Top.weighted T m) (Top.weighted D d) ha hb
  have hx := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ht)
  have ht' : (m:ℝ) < T.natDegree := by exact_mod_cast ht
  have hv : (D.natDegree:ℝ)+4*m < 4*T.natDegree+d := by exact_mod_cast hsize
  have he : N.coeff (3*(T.natDegree+D.natDegree)) ≠ 0 :=
    h.eq ▸ dominant T.leadingCoeff D.leadingCoeff _ _ b hx hs (sub_pos.mpr ht')
      (by linarith) hn hbd
  exact ⟨by intro h0; rw [h0,coeff_zero] at he; contradiction,
    le_antisymm h.le (le_natDegree_of_ne_zero he)⟩

/-- A cleared Laurent numerator is measured by its full polynomial degree.
For one pole put m=l=d=0. For two poles these are the orders of T,H,D
at the origin before clearing. No derivative is assumed to be nonzero. -/
theorem triple_bound (W T H D : ℝ[X]) (m l d : ℕ) (hml : 4*m=l+d)
    (hc : IsCoprime W (X^l)) (ha : IsCoprime W (X^m)) (hb : IsCoprime W (X^d))
    (ht : m < T.natDegree) (hh : l < H.natDegree) (hd : d ≤ D.natDegree)
    (hs : 0 < D.leadingCoeff)
    (h : W^3 ∣ H^2+H*X^l+(X^l)^2) (hf : Fh T (X^m) = H*D) :
    2*W.natDegree + 3*H.natDegree ≤ 15*T.natDegree := by
  have ht4 : (Fh T (X^m)).natDegree = 4*T.natDegree := by
    have hx : Top (X^m) T.natDegree 0 := Top.low (by rwa [natDegree_X_pow])
    have ht0 := Top.usual T
    have hg : Top (Fh T (X^m)) (4*T.natDegree) (Fh T.leadingCoeff 0) :=
      ((((ht0.pow 4).add ((ht0.pow 3).mul hx)).add
        ((ht0.pow 2).mul (hx.pow 2))).add (ht0.mul (hx.pow 3))).add (hx.pow 4)
    refine le_antisymm hg.le (le_natDegree_of_ne_zero ?_)
    rw [hg.eq]
    simp [Fh,leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ht)]
  rw [hf,natDegree_mul (ne_zero_of_natDegree_gt hh) (leadingCoeff_ne_zero.mp hs.ne')] at ht4
  obtain ⟨hn,he⟩ := homogeneous_degree T D m d ht hd hs (by omega)
  have hle := natDegree_le_of_dvd (homogeneous_dvd W T H D m l d hml hc ha hb h hf) hn
  rw [he,natDegree_pow] at hle
  omega

end OddPerfect.Triple

#print axioms OddPerfect.Triple.interpolation
#print axioms OddPerfect.Triple.triple_bound
