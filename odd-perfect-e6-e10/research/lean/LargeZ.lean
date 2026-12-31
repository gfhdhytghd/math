import Double

/-!
# The QQ bound on a disk where Z has norm greater than one

Here B is the direct reduction of A+1 and p divides the fourth power
of the normalized reduction of Z. The proof works with multiplicity
throughout. There is no assumption on the squarefreeness of Z or H.
-/

open Polynomial

namespace OddPerfect.Double

open OddPerfect.LargeP (short_deriv dsquare_root sqcancel)

variable {K : Type*} [Field K]

lemma div_square {p Z B : K[X]} (hp : p ∣ Z^4) (hg : Z^2 ∣ p^2+p+B) : p ∣ B^2 := by
  have hsq : p ∣ (p^2+p+B)^2 := by
    apply dvd_trans hp
    rw [show Z^4=(Z^2)^2 by ring]
    exact pow_dvd_pow_of_dvd hg 2
  obtain ⟨T,hT⟩ := hsq
  refine ⟨T-(p+1)*(p^2+p+2*B),?_⟩
  linear_combination hT

variable [CharP K 2]

/-- If B²/p is constant then p' vanishes. The other two derivatives
vanish successively because the two divisibilities are in opposite
directions. No assertion about the value of the constant is needed. -/
private theorem constant_ratio [PerfectRing K 2] (p B H L : K[X])
    (hb : 0 < B.natDegree) (hl : L.natDegree = 0)
    (he : B^2 = p*L) (hf : B ∣ H^2+H+1) (hg : H^2 ∣ p^2+p+B)
    (hD : H.natDegree ≤ B.natDegree) (ha : B.natDegree ≤ 2*H.natDegree) :
    False := by
  have hl0 : L ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt hb) he
  have dl : derivative L = 0 := by rw [eq_C_of_natDegree_eq_zero hl,derivative_C]
  have dp : derivative p = 0 := by
    have h := congrArg derivative he
    rw [Decic.derivative_sq,derivative_mul,dl,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hl0
  have db : derivative B = 0 := by
    have h := dvd_derivative hg
    rw [derivative_add,derivative_add,Decic.derivative_sq,dp,zero_add,zero_add] at h
    exact short_deriv h (by rw [natDegree_pow]; exact ha)
  have dh : derivative H = 0 := by
    obtain ⟨T,hT⟩ := hf
    have h := congrArg derivative hT
    rw [derivative_add,derivative_add,Decic.derivative_sq,derivative_one,
      zero_add,add_zero,derivative_mul,db,zero_mul,zero_add] at h
    exact short_deriv (p := B) ⟨_,h⟩ hD
  obtain ⟨x,ex⟩ := dsquare_root dp
  obtain ⟨b,eb⟩ := dsquare_root db
  obtain ⟨h,eh⟩ := dsquare_root dh
  obtain ⟨l,el⟩ := dsquare_root dl
  have nb := congrArg natDegree eb
  have nh := congrArg natDegree eh
  have nl := congrArg natDegree el
  rw [natDegree_pow] at nb nh nl
  rw [ex,eb,el,← mul_pow] at he
  rw [eb,eh,f_sq] at hf
  rw [eh,ex,eb,← add_pow_char _ _ 2,← add_pow_char _ _ 2] at hg
  exact constant_ratio x b h l (by omega) (by omega) (frobenius_inj K[X] 2 he)
    (sqcancel hf) (sqcancel hg) (by omega) (by omega)
termination_by B.natDegree
decreasing_by
  simp only [natDegree_pow] at *
  omega

omit [CharP K 2] in
private lemma short_quotient (p B L : K[X]) (hp : 0 < p.natDegree)
    (hl : 0 < L.natDegree)
    (he : B^2 = p*L) (hf : B+1 ∣ p^2+p+1)
    (ha : 4*B.natDegree < 3*p.natDegree) :
    B = L*(L+1) := by
  obtain ⟨U,hU⟩ := hf
  have hd : B+1 ∣ L^2+L+1 := by
    refine ⟨L^2*U-(B-1)*(p*L+1+L),?_⟩
    linear_combination L^2*hU + (p*L+1+L)*he
  obtain ⟨V,hV⟩ := hd
  have hv0 : (B+1)*V ≠ 0 := by
    rw [← hV]
    exact ne_zero_of_natDegree_gt (n := 0) (by rw [fdeg hl]; omega)
  have he' := congrArg natDegree he
  rw [natDegree_pow,natDegree_mul (ne_zero_of_natDegree_gt hp)
    (ne_zero_of_natDegree_gt hl)] at he'
  have hv := congrArg natDegree hV
  rw [fdeg hl,natDegree_mul (mul_ne_zero_iff.mp hv0).1 (mul_ne_zero_iff.mp hv0).2,
    natDegree_add_one] at hv
  have hdv : L ∣ (V-1)^2 := by
    have heq : V-1 = L*(L+1)-B*V := by linear_combination -hV
    refine ⟨L*(L+1)^2-2*(L+1)*B*V+p*V^2,?_⟩
    rw [heq]
    linear_combination V^2*he
  have h1 : V-1 = 0 := by
    by_contra hn
    have hs := natDegree_le_of_dvd hdv (pow_ne_zero _ hn)
    have hc := natDegree_sub_le V (1 : K[X])
    rw [natDegree_one] at hc
    rw [natDegree_pow] at hs
    omega
  rw [sub_eq_zero.mp h1,mul_one] at hV
  linear_combination -hV

/-- If the ratio is nonconstant, the only possibility would be
p = L(L+1)² and q+1 = L³(L+1). But all zeros of H would then be zeros
of Z, contradicting Z² ∣ f(H). -/
private lemma variable_ratio (p B Z H L : K[X])
    (hp : 0 < p.natDegree) (hb : 0 < B.natDegree) (hh : 0 < H.natDegree)
    (hl : 0 < L.natDegree) (he : B^2 = p*L) (hpZ : p ∣ Z^4)
    (hf : B+1 ∣ p^2+p+1) (hH : H^2*(B+1) ∣ p^2+p+B)
    (hz : Z^2 ∣ H^2+H+1) (ha : 4*B.natDegree < 3*p.natDegree) : False := by
  have h2 : (2 : K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 2
  have hB := short_quotient p B L hp hl he hf ha
  have hP : p = L*(L+1)^2 := by
    apply mul_right_cancel₀ (ne_zero_of_natDegree_gt hl)
    rw [← he,hB]
    ring
  have hG : p^2+p+B = L^3*(L+1)*(B+1) := by
    rw [hP,hB]
    linear_combination (L^5+2*L^4+2*L^3+2*L^2+L)*h2
  rw [hG,mul_dvd_mul_iff_right (ne_zero_of_natDegree_gt
    (p := B+1) (n := 0) (by rw [natDegree_add_one]; exact hb))] at hH
  have hd : H ∣ p^3 := by
    apply dvd_trans (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hH)
    rw [hP]
    exact ⟨(L+1)^5,by ring⟩
  have hc : IsCoprime H (Z^2) := by
    obtain ⟨T,hT⟩ := hz
    refine ⟨-(H+1),T,?_⟩
    linear_combination -hT
  have hz' : H ∣ (Z^2)^6 := by
    rw [show (Z^2)^6 = (Z^4)^3 by ring]
    exact dvd_trans hd (pow_dvd_pow_of_dvd hpZ 3)
  have hh1 := hc.pow_right.dvd_of_dvd_mul_left (show H ∣ (Z^2)^6 * 1 by rwa [mul_one])
  have bad := natDegree_le_of_dvd hh1 one_ne_zero
  rw [natDegree_one] at bad
  omega

/-- For QQ with large Z there is no disk with M > 5S. The first
alternative in hH is what remains when H also has large norm. -/
theorem large_Z_QQ [PerfectRing K 2] (p B Z H : K[X]) (M : ℕ)
    (hp : 0 < p.natDegree) (hb : 0 < B.natDegree) (hz : 0 < Z.natDegree)
    (haM : B.natDegree + M = 2*p.natDegree)
    (hpZ : p ∣ Z^4) (hf : B+1 ∣ p^2+p+1)
    (hH : Z^4 ∣ p^2+p+B ∨ (0 < H.natDegree ∧ Z^2 ∣ H^2+H+1 ∧
      Z^2*(H^2*(B+1)) ∣ p^2+p+B)) : M ≤ 5*Z.natDegree := by
  by_contra! h5
  have hm := natDegree_le_of_dvd hpZ (pow_ne_zero _ (ne_zero_of_natDegree_gt hz))
  rw [natDegree_pow] at hm
  have ha : 4*B.natDegree < 3*p.natDegree := by omega
  rcases hH with h | ⟨hh,hzH,hg⟩
  · have hd := dvd_trans hpZ h
    have hB : p ∣ B := (dvd_add_right (show p ∣ p^2+p by
      rw [sq]; exact dvd_add (dvd_mul_right _ _) dvd_rfl)).mp hd
    have hb' := natDegree_le_of_dvd hB (ne_zero_of_natDegree_gt hb)
    omega
  have hD := dvd_trans (dvd_mul_left _ _) hg
  obtain ⟨L,hL⟩ := div_square hpZ (dvd_trans (dvd_mul_right _ _) hg)
  by_cases hl : L.natDegree = 0
  · have hl0 : L ≠ 0 := by
      intro h
      rw [h,mul_zero] at hL
      exact pow_ne_zero _ (ne_zero_of_natDegree_gt hb) hL
    have hl1 : L ∣ 1 := by
      rw [eq_C_of_natDegree_eq_zero hl] at hl0 ⊢
      have hc : L.coeff 0 ≠ 0 := by intro h; rw [h,map_zero] at hl0; contradiction
      exact ⟨C (L.coeff 0)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc,map_one]⟩
    have hB : B ∣ Z^2 := by
      apply sqcancel
      rw [hL,show (Z^2)^2 = Z^4 by ring]
      exact dvd_trans (mul_dvd_mul dvd_rfl hl1) (by rwa [mul_one])
    have hD0 := congrArg natDegree hL
    rw [natDegree_pow,natDegree_mul (ne_zero_of_natDegree_gt hp) hl0,hl] at hD0
    have hG : (p^2+p+B).natDegree = 2*p.natDegree := by
      have h' : (p^2+p).natDegree = 2*p.natDegree := by
        rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
        rw [natDegree_pow]; omega
      rw [natDegree_add_eq_left_of_natDegree_lt,h']
      rw [h']; omega
    have hds := natDegree_le_of_dvd hg
      (ne_zero_of_natDegree_gt (n := 0) (by rw [hG]; omega))
    have hb' : B+1 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_add_one]; omega)
    have hh' := pow_ne_zero (n := 2) (ne_zero_of_natDegree_gt hh)
    rw [hG,natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt hz)) (mul_ne_zero hh' hb'),
      natDegree_mul hh' hb',natDegree_pow,natDegree_pow,natDegree_add_one] at hds
    have hhh := natDegree_le_of_dvd hzH
      (ne_zero_of_natDegree_gt (n := 0) (by rw [fdeg hh]; omega))
    rw [natDegree_pow,fdeg hh] at hhh
    exact constant_ratio p B H L hb hl hL (dvd_trans hB hzH)
      (dvd_trans (dvd_mul_right _ _) hD) (by omega) (by omega)
  exact variable_ratio p B Z H L hp hb hh (Nat.pos_of_ne_zero hl) hL hpZ hf hD hzH ha

end OddPerfect.Double
