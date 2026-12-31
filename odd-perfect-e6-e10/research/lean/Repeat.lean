import Entry
import Endpoint

/-!
# The QQ repeated-root allowance

This file uses the characteristic-zero relations before any choice of
nonarchimedean disks. For a common divisor d of A and A', the differential
elimination counts the factor Z H d with all its multiplicities retained.
A lower bound on deg d from truncated Vojta remains an explicit input.
-/

open Polynomial

namespace OddPerfect.Entry

/-- C p' = D p + E, with a low-degree inhomogeneous term E. -/
lemma differential (W p V : ℝ[X]) (hw : 0 < W.natDegree)
    (hv : (W-1)*p*V = W^11-1) :
    ∃ C D E : ℝ[X], C*derivative p = D*p+E ∧
      C.natDegree = 2*W.natDegree+V.natDegree ∧ E.natDegree < C.natDegree := by
  let C := W*(W-1)*V
  let D := (10*W-11)*derivative W*V-W*(W-1)*derivative V
  let E := 11*derivative W
  have hV : V ≠ 0 := by
    intro h
    rw [h,mul_zero] at hv
    exact pred_ne (Z := W^11) (by rw [natDegree_pow]; omega) hv.symm
  have hC : C.natDegree = 2*W.natDegree+V.natDegree := by
    have hn := ne_zero_of_natDegree_gt hw
    unfold C
    rw [natDegree_mul (mul_ne_zero hn (pred_ne hw)) hV,
      natDegree_mul hn (pred_ne hw),pred_deg]; omega
  refine ⟨C,D,E,?_,hC,?_⟩
  · unfold C D E
    linear_combination eleven W p V hv
  · unfold E
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_ofNat,natDegree_derivative]
    omega

/-- The numerator M has degree c+b−1. Multiplication by p replaces
both putative leading terms by the same bracket used at e = 6. -/
lemma numerator (p B C D E : ℝ[X]) (hp : 0 < p.natDegree)
    (hb : 0 < B.natDegree) (hgap : B.natDegree < 2*p.natDegree)
    (hc : C*derivative p = D*p+E) (he : E.natDegree < C.natDegree) :
    (E-2*D*B+C*derivative B).natDegree + 1 = C.natDegree + B.natDegree := by
  have hpn := ne_zero_of_natDegree_gt hp
  have hcn := ne_zero_of_natDegree_gt (p := C) (n := 0) (by omega)
  obtain ⟨hn,hd⟩ := Sextic.bracket_degree p B hpn (ne_zero_of_natDegree_gt hb) hgap
  have hdeg := natDegree_mul hcn hn
  have hsmall : (E*(p+2*B)).natDegree < (C*Sextic.bracket p B).natDegree := by
    have h := natDegree_mul_le (p := (2 : ℝ[X])) (q := B)
    rw [natDegree_ofNat] at h
    have h' := natDegree_add_le p (2*B)
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  let M := E-2*D*B+C*derivative B
  have hM : M*p = E*(p+2*B)-C*Sextic.bracket p B := by
    unfold M Sextic.bracket
    linear_combination 2*B*hc
  have hdM : (M*p).natDegree = (C*Sextic.bracket p B).natDegree := by
    rw [hM,natDegree_sub_eq_right_of_natDegree_lt hsmall]
  have hMn : M ≠ 0 := by
    intro h
    rw [h,zero_mul,natDegree_zero] at hdM
    omega
  rw [natDegree_mul hMn hpn] at hdM
  change M.natDegree+1 = _
  omega

/-- In the elimination polynomial M² − LM + BL² the term M²
is strictly dominant. -/
lemma norm_degree (p B C D E : ℝ[X]) (hp : 0 < p.natDegree)
    (hb : 0 < B.natDegree) (hgap : B.natDegree < 2*p.natDegree)
    (hc : C*derivative p = D*p+E) (he : E.natDegree < C.natDegree) :
    let L := 2*E-D
    let M := E-2*D*B+C*derivative B
    (M^2-L*M+B*L^2).natDegree + 2 = 2*(C.natDegree+B.natDegree) := by
  intro L M
  have hM : M.natDegree+1 = C.natDegree+B.natDegree :=
    numerator p B C D E hp hb hgap hc he
  have hD : D.natDegree < C.natDegree := by
    by_cases h0 : D = 0
    · rw [h0,natDegree_zero]; omega
    have hd := natDegree_sub_le (C*derivative p) E
    rw [hc,add_sub_cancel_right,natDegree_mul h0 (ne_zero_of_natDegree_gt hp),← hc] at hd
    have hh := natDegree_mul_le (p := C) (q := derivative p)
    rw [natDegree_derivative] at hh
    omega
  have hL : L.natDegree < C.natDegree := by
    have ht := natDegree_mul_le (p := (2 : ℝ[X])) (q := E)
    rw [natDegree_ofNat] at ht
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
  have h1 : (M^2-L*M).natDegree = 2*M.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_pow]
    rw [natDegree_pow]
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rw [natDegree_add_eq_left_of_natDegree_lt,h1]
  · omega
  · rw [h1]
    have ht := natDegree_mul_le (p := B) (q := L^2)
    rw [natDegree_pow] at ht
    omega

/-- The algebraic elimination does not divide by L, M, or by the
discriminant of the quadratic. -/
lemma norm_dvd (p B C D E U : ℝ[X])
    (hc : C*derivative p = D*p+E) (hg : U ∣ p^2+p+B)
    (hd : U ∣ derivative (p^2+p+B)) :
    let L := 2*E-D
    let M := E-2*D*B+C*derivative B
    U ∣ M^2-L*M+B*L^2 := by
  intro L M
  have he : L*p+M = C*derivative (p^2+p+B)-2*D*(p^2+p+B) := by
    unfold L M
    rw [sq,derivative_add,derivative_add,derivative_mul]
    linear_combination -(2*p+1)*hc
  have hu : U ∣ L*p+M := by
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hg _)
  rw [show M^2-L*M+B*L^2 = (L*p+M)*(M-L*p-L)+L^2*(p^2+p+B) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hg _)

/-- Multiplicities at common roots are counted additively. -/
lemma repeated (A q d U : ℝ[X]) (ha : d ∣ A) (had : d ∣ derivative A)
    (hu : U^2 ∣ q+1) :
    d*U ∣ A*(q+1) ∧ d*U ∣ derivative (A*(q+1)) := by
  have hu1 := dvd_trans (dvd_pow_self U (by decide : 2 ≠ 0)) hu
  have hu2 : U ∣ derivative (q+1) := by
    obtain ⟨V,hV⟩ := hu
    refine ⟨2*derivative U*V+U*derivative V,?_⟩
    rw [hV,sq,derivative_mul,derivative_mul]; ring
  rw [derivative_mul]
  exact ⟨mul_dvd_mul ha hu1,dvd_add (mul_dvd_mul had hu1) (mul_dvd_mul ha hu2)⟩

variable {n : ℕ} {P Q R s : ℝ} {k : ℕ} {F : Data n P Q R}

theorem Supply.repeat_degrees (T : Supply F s k) (d : ℝ[X]) (ha : d ∣ F.A)
    (had : d ∣ derivative F.A) (hh : (F.Z*T.H)^2 ∣ F.q+1) :
    d.natDegree + F.Z.natDegree + T.H.natDegree + 2 ≤
      4*n + 2*F.V.natDegree + 2*F.A.natDegree := by
  have hA := ne_zero_of_natDegree_gt F.ha
  have h0 : d ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at ha
    exact hA ha
  have hZ := ne_zero_of_natDegree_gt (p := F.Z) (n := 0) (by have := F.hl; omega)
  have hw : 0 < n := F.nW ▸ F.hw
  have he := congrArg natDegree F.he
  rw [Double.fdeg F.hp,natDegree_mul hA (ne_zero_of_natDegree_gt F.hq)] at he
  obtain ⟨C,D,E,hc,hn,hd⟩ := differential F.W F.p F.V F.hw F.hv
  rw [F.nW] at hn
  let B := F.A+1
  have hb : B.natDegree = F.A.natDegree := natDegree_add_one
  have hdeg := norm_degree F.p B C D E F.hp (hb.symm ▸ F.ha) (by
    have := F.hq; omega) hc hd
  obtain ⟨hu,hv⟩ := repeated _ _ _ _ ha had hh
  have hg : F.A*(F.q+1) = F.p^2+F.p+B := by
    unfold B
    linear_combination -F.he
  rw [hg] at hu hv
  have hnorm := norm_dvd F.p B C D E _ hc hu hv
  dsimp only at hnorm hdeg
  have hs := natDegree_le_of_dvd hnorm (ne_zero_of_natDegree_gt (n := 0)
    (by have := F.ha; omega))
  rw [natDegree_mul h0 (mul_ne_zero hZ (ne_zero_of_natDegree_gt T.hH)),
    natDegree_mul hZ (ne_zero_of_natDegree_gt T.hH)] at hs
  omega

/-- The only geometric estimate in this hypothesis is the upper bound
on deg A minus the degree of the repeated factor. The factor is supplied
together with its two divisibilities. -/
def RepeatInput (F : Data n P Q R) (r : ℝ) : Prop :=
  ∃ d : ℝ[X], d ∣ F.A ∧ d ∣ derivative F.A ∧
    (F.A.natDegree : ℝ) ≤ d.natDegree + n*r + 1

theorem Supply.allowance (T : Supply F s k) {r : ℝ}
    (hrep : RepeatInput F r) (hh : (F.Z*T.H)^2 ∣ F.q+1) :
    2 ≤ n*(24-Q+(2*P-Q)-R-s) ∧ 1 ≤ n*(24-Q+r-R-s) := by
  obtain ⟨d,ha,had,hr⟩ := hrep
  have h := T.repeat_degrees d ha had hh
  have hm : (d.natDegree : ℝ) + F.Z.natDegree + T.H.natDegree + 2 ≤
      4*(n : ℝ) + 2*F.V.natDegree + 2*F.A.natDegree := by exact_mod_cast h
  have he := congrArg natDegree F.he
  rw [Double.fdeg F.hp,natDegree_mul (ne_zero_of_natDegree_gt F.ha)
    (ne_zero_of_natDegree_gt F.hq)] at he
  have hv := (joint_degrees _ _ _ _ _ F.hw F.hl F.hf F.hv).2.1
  rw [F.nW] at hv
  have hae : 2*(F.p.natDegree : ℝ) = F.A.natDegree + (F.q.natDegree : ℝ) := by exact_mod_cast he
  have hve : (F.p.natDegree : ℝ) + F.V.natDegree = 10*(n : ℝ) := by exact_mod_cast hv
  rw [F.nP,F.nQ] at hae
  rw [F.nP] at hve
  rw [F.nR,T.nH] at hm
  constructor
  · linarith only [hm,hae,hve,Nat.cast_nonneg (α := ℝ) d.natDegree]
  · linarith only [hm,hae,hve,hr]

end OddPerfect.Entry

#print axioms OddPerfect.Entry.Supply.allowance
