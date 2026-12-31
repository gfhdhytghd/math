import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Pointwise inequalities from Z² dividing A(q+1)

Everything in this file is over the integers. There are no analytic or
Diophantine hypotheses and no primality assumptions.
-/

namespace OddPerfect.IntegerBound

def f5 (x : ℤ) := x^4+x^3+x^2+x+1
def f (x : ℤ) := x^2+x+1
def resultant (c : ℤ) := c^4+3*c^3+9*c^2+17*c+11

private theorem resultant_dvd {z j c : ℤ}
    (hf : j ∣ f5 z) (hc : j ∣ c*z^2-2*z-1) : j ∣ resultant c := by
  let U := (c^4+3*c^3+8*c^2+8*c)*(1-z)+c^2+12*c+16
  let V := (c^3+3*c^2+8*c+8)*z^3+(2*c^2+5*c+4)*z^2+(c^2+6*c+6)*z+3*c+5
  have he : resultant c = U*f5 z + V*(c*z^2-2*z-1) := by
    unfold resultant U V f5
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hc _)

private theorem residue {z p q A j : ℤ} (hz : 3 ≤ z) (hj : 0 < j)
    (ha : 0 < A) (hf : p*j = f5 z) (hq : A*q = f p) (h : z^2 ∣ A*(q+1)) :
    ∃ c : ℤ, 0 < c ∧ c*z^2 = 1+2*z+(1+z)*j+(A+1)*j^2 ∧
      j ∣ resultant c := by
  obtain ⟨G,hG⟩ := h
  let T := z^2+z+1
  let c := G*j^2-1-2*(1+z)*T-z^2*T^2-T*j
  have hF : p*j = 1+z+z^2*T := by rw [hf]; unfold T f5; ring
  have he : c*z^2 = 1+2*z+(1+z)*j+(A+1)*j^2 := by
    unfold c
    unfold f at hq
    linear_combination -j^2*hG + j^2*hq + (p*j+1+z+z^2*T+j)*hF
  have hz' : 0 < z := by omega
  refine ⟨c, ?_, he, ?_⟩
  · have hpos : 0 < c*z^2 := by rw [he]; positivity
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  apply resultant_dvd (z := z)
  · exact ⟨p,by rw [← hf, mul_comm]⟩
  · exact ⟨1+z+(A+1)*j, by rw [he]; ring⟩

private theorem finite_sizes {z p : ℤ} (hz : 3 ≤ z) (hp : 3 ≤ p) :
    2*f5 z ≤ 3*z^4 ∧ 2*f p ≤ 3*p^2 := by
  constructor
  · unfold f5
    have h4 := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z^3 by positivity)
    have h3 := mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z)
    have h2 := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z by omega)
    linarith
  · unfold f
    nlinarith

private theorem c_bound {z j c A : ℤ} (hz : 3 ≤ z) (hj : 0 < j)
    (hc : 0 < c) (ha : 0 < A) (he : c*z^2 = 1+2*z+(1+z)*j+(A+1)*j^2) :
    c*z^2 ≤ 20*A*j^2 := by
  have hj1 : 1 ≤ j := by omega
  have h1 : 1+2*z+(1+z)*j ≤ 4*z*j := by
    nlinarith [mul_nonneg (show 0 ≤ 3*z-1 by omega) (sub_nonneg.mpr hj1)]
  have h2 := mul_nonneg (show 0 ≤ A-1 by omega) (sq_nonneg j)
  have h3 := mul_nonneg (show 0 ≤ c-1 by omega) (sq_nonneg z)
  linarith [sq_nonneg (z-4*j)]

private theorem j_bound {j c : ℤ} (hc : 0 < c)
    (h : j ∣ resultant c) : j ≤ 41*c^4 := by
  have hpos : 0 < resultant c := by unfold resultant; positivity
  have hle := Int.le_of_dvd hpos h
  have h1 : 1 ≤ c := by omega
  have h2 : c ≤ c^2 := by nlinarith
  have h3 : c^2 ≤ c^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  have h4 : c^3 ≤ c^4 := by nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
  unfold resultant at hle
  linarith

private theorem cq_bound {z p q A j c : ℤ}
    (hz : 3 ≤ z) (hp : 3 ≤ p) (hq : 0 < q) (ha : 0 < A) (hj : 0 < j)
    (hf : p*j = f5 z) (hA : A*q = f p) (hc : 0 < c)
    (he : c*z^2 = 1+2*z+(1+z)*j+(A+1)*j^2) : c*q ≤ 68*z^6 := by
  have hu := c_bound hz hj hc ha he
  obtain ⟨hz5,hp3⟩ := finite_sizes hz hp
  have hz' : 0 < z := by omega
  have hp' : 0 < p := by omega
  have hz8 : 4*(p*j)^2 ≤ 9*z^8 := by
    rw [← hf] at hz5
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz5)
      (show 0 ≤ 3*z^4+2*(p*j) by positivity)]
  have hqz : c*q ≤ 68*z^6 := by
    apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    have h1 := mul_le_mul_of_nonneg_right hu hq.le
    have h2 := mul_le_mul_of_nonneg_right hp3 (sq_nonneg j)
    rw [← hA] at h2
    linarith only [h1,h2,hz8,show 0 ≤ z^8 by positivity]
  exact hqz

theorem pointwise {z p q A j : ℤ}
    (hz : 3 ≤ z) (hp : 3 ≤ p) (hq : 0 < q) (ha : 0 < A) (hj : 0 < j)
    (hf : p*j = f5 z) (hA : A*q = f p) (h : z^2 ∣ A*(q+1)) :
    q^4 ≤ 41*68^4*p*z^20 := by
  obtain ⟨c,hc,he,hj'⟩ := residue hz hj ha hf hA h
  have hv := j_bound hc hj'
  have hqz := cq_bound hz hp hq ha hj hf hA hc he
  have hz' : 0 < z := by omega
  have hp' : 0 < p := by omega
  have hstep : j*q^4 ≤ 41*68^4*z^24 := by
    calc
      _ ≤ 41*c^4*q^4 := by gcongr
      _ = 41*(c*q)^4 := by ring
      _ ≤ 41*(68*z^6)^4 := by gcongr
      _ = _ := by ring
  have hlo : z^4 ≤ p*j := by rw [hf]; unfold f5; linarith [show 0 ≤ z^3 by positivity, sq_nonneg z]
  apply le_of_mul_le_mul_left _ (show 0 < z^4 by positivity)
  calc
    _ ≤ p*j*q^4 := by gcongr
    _ ≤ p*(41*68^4*z^24) := by rw [mul_assoc]; gcongr
    _ = _ := by ring

/- The second congruence only uses the degree-four cyclotomic relation.
Multiplying by z⁴, then by z, avoids any field or coprimality assumption. -/
private theorem next_residue {z c j : ℤ}
    (hf : j ∣ f5 z) (hc : j ∣ c*z^2-2*z-1) :
    j ∣ (4*c+3)*z+(c^2-4) := by
  let x := (4*c+3)*z+(c^2-4)
  have hv : j ∣ x*z^4 := by
    have he : x*z^4 = (3*z+1)*f5 z + (4*z^3+c*z^2+2*z+1)*(c*z^2-2*z-1) := by
      unfold x f5
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hc _)
  have hw : j ∣ z^5-1 := by
    rw [show z^5-1 = (z-1)*f5 z by unfold f5; ring]
    exact dvd_mul_of_dvd_right hf _
  rw [show (4*c+3)*z+(c^2-4) = x*z^4*z-x*(z^5-1) by unfold x; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_right hw _)

private theorem next_identity {z c j B L a b : ℤ}
    (hc : c*z^2 = 1+2*z+(1+z)*j+B*j^2)
    (ha : a = 4*c+3) (hb : b = c^2-4) (hL : L*j = a*z+b) :
    c*(L^2-4*L-16*B*c-24*B)*j^2 =
      (3*L+9*B)*j^2+a^2*j+a*b*(2*c*z-j)+a^2*(1+2*z)+c*b^2 := by
  subst a b
  linear_combination (4*c+3)^2*hc + (c*(L*j+(4*c+3)*z+(c^2-4))-(4*c+3)*j)*hL

private theorem positive_comparison {z j c B a b L : ℤ}
    (hz : 3 ≤ z) (hj : 0 < j) (hB : 1 ≤ B)
    (hc : 2 ≤ c) (hcz : c ≤ z) (hjz : 132*z ≤ j)
    (ha : a = 4*c+3) (hb : b = c^2-4)
    (hL : L*j = a*z+b) (he : c*z^2 = 1+2*z+(1+z)*j+B*j^2) :
    j^2 ≤ 242*c^3*z := by
  have hz' : 0 < z := by omega
  have hc' : 0 < c := by omega
  have hB' : 0 < B := by omega
  have ha' : 0 < a := by omega
  have hab : a ≤ 6*c := by omega
  have hb' : 0 ≤ b := by nlinarith
  have hbb : b ≤ c^2 := by omega
  have hL' : 0 < L := pos_of_mul_pos_left (by rw [hL]; positivity) hj.le
  have hBz : B*j^2 ≤ c*z^2 := by
    linarith only [he,show 0 ≤ 1+2*z+(1+z)*j by positivity]
  have hJ : j ≤ c*z := by
    have h1 : j^2 ≤ (c*z)^2 := by
      calc
        _ ≤ B*j^2 := by simpa using mul_le_mul_of_nonneg_right hB (sq_nonneg j)
        _ ≤ c*z^2 := hBz
        _ ≤ c^2*z^2 := by gcongr; nlinarith
        _ = _ := by ring
    nlinarith only [h1,hj,show 0 < c*z by positivity]
  have hgap : 0 ≤ 2*c*z-j := by linarith only [hJ,hj]
  have hk := next_identity he ha hb hL
  have hk0 : 0 < L^2-4*L-16*B*c-24*B := by
    have hpos : 0 < c*(L^2-4*L-16*B*c-24*B)*j^2 := by rw [hk]; positivity
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hpos (sq_nonneg j)) hc'.le
  have hlo : c*j^2 ≤ c*(L^2-4*L-16*B*c-24*B)*j^2 := by
    have : 1 ≤ L^2-4*L-16*B*c-24*B := by omega
    simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc'.le)
      (sq_nonneg j)
  have hLz : L*j ≤ 7*c*z := by
    rw [hL]
    nlinarith only [mul_le_mul_of_nonneg_right hab hz'.le,hbb,
                    mul_le_mul_of_nonneg_left hcz hc'.le]
  have h1 : (3*L+9*B)*j^2 ≤ 30*c*z*j := by
    linarith only [mul_le_mul_of_nonneg_right hLz hj.le,hBz,
      mul_le_mul_of_nonneg_left (show z ≤ j by omega) (show 0 ≤ c*z by positivity)]
  have h2 : a^2*j ≤ 36*c*z*j := by
    have hx : a^2 ≤ (6*c)^2 := by gcongr
    have hy : c*c ≤ c*z := by gcongr
    exact mul_le_mul_of_nonneg_right (by linarith only [hx,hy]) hj.le
  have h3 : a*b*(2*c*z-j) ≤ 12*c^4*z := by
    calc
      _ ≤ (6*c)*c^2*(2*c*z) := by gcongr; linarith only [hj]
      _ = _ := by ring
  have h4 : a^2*(1+2*z) ≤ 108*c^4*z := by
    have hpow : c^2 ≤ c^4 := by
      nlinarith only [show 1 ≤ c^2 by nlinarith,sq_nonneg (c^2-1)]
    calc
      _ ≤ (6*c)^2*(3*z) := by gcongr; omega
      _ = 108*c^2*z := by ring
      _ ≤ _ := by gcongr
  have h5 : c*b^2 ≤ c^4*z := by
    calc
      _ ≤ z*(c^2)^2 := by gcongr
      _ = _ := by ring
  have h6 := mul_le_mul_of_nonneg_right hjz (show 0 ≤ c*j by positivity)
  apply le_of_mul_le_mul_left _ hc'
  linarith only [hk,hlo,h1,h2,h3,h4,h5,h6]

private theorem second_comparison {z c j p A : ℤ}
    (hz : 3 ≤ z) (ha : 0 < A) (hj : 0 < j) (hc : 0 < c)
    (hf : p*j = f5 z) (hjz : 132*z ≤ j)
    (he : c*z^2 = 1+2*z+(1+z)*j+(A+1)*j^2) :
    j^2 ≤ 242*c^3*z := by
  have hz' : 0 < z := by omega
  have hlow : j^2 ≤ c*z^2 := by
    linarith only [he, show 0 ≤ 1+2*z+(1+z)*j+A*j^2 by positivity]
  have hc2 : 2 ≤ c := by
    by_contra! h
    have hc1 : c = 1 := by omega
    subst c
    nlinarith
  by_cases hcz : c ≤ z
  · obtain ⟨L,hL⟩ := next_residue (z := z) (j := j) (c := c)
      ⟨p,by rw [← hf, mul_comm]⟩ ⟨1+z+(A+1)*j,by rw [he]; ring⟩
    exact positive_comparison hz hj (show 1 ≤ A+1 by omega) hc2 hcz hjz
      rfl rfl (by rw [hL,mul_comm]) he
  · have hz2 : z ≤ c^2 := by nlinarith
    calc
      _ ≤ c*z^2 := hlow
      _ = c*z*z := by ring
      _ ≤ c*c^2*z := by gcongr
      _ ≤ 242*c^3*z := by linarith only [show 0 < c^3*z by positivity]

/-- A second pointwise bound. Its extra hypothesis holds eventually
whenever P < 3R along the subsequence. -/
theorem pointwise_cubic {z p q A j : ℤ}
    (hz : 3 ≤ z) (hp : 3 ≤ p) (hq : 0 < q) (ha : 0 < A) (hj : 0 < j)
    (hf : p*j = f5 z) (hA : A*q = f p) (h : z^2 ∣ A*(q+1))
    (hjz : 132*z ≤ j) : q^3 ≤ 242*68^3*p^2*z^11 := by
  obtain ⟨c,hc,he,_⟩ := residue hz hj ha hf hA h
  have hqz := cq_bound hz hp hq ha hj hf hA hc he
  have hv := second_comparison hz ha hj hc hf hjz he
  have hz' : 0 < z := by omega
  have hp' : 0 < p := by omega
  have hlo : z^4 ≤ p*j := by rw [hf]; unfold f5; linarith [show 0 ≤ z^3 by positivity,sq_nonneg z]
  apply le_of_mul_le_mul_left _ (show 0 < (z^4)^2 by positivity)
  calc
    _ ≤ (p*j)^2*q^3 := by gcongr
    _ = p^2*j^2*q^3 := by ring
    _ ≤ p^2*(242*c^3*z)*q^3 := by gcongr
    _ = 242*p^2*z*(c*q)^3 := by ring
    _ ≤ 242*p^2*z*(68*z^6)^3 := by gcongr
    _ = _ := by ring

#print axioms pointwise
#print axioms pointwise_cubic

end OddPerfect.IntegerBound
