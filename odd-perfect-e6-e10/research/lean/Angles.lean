import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact integer obstructions for three angles

Finite integer core of the contradictions in e10-angles, sections 3.2–3.3 and 4.2.
The limiting estimates from the Taylor expansion give the two strict
size hypotheses for all sufficiently late indices. They, the projection
from abc and the square-class argument supplying parity are separate.
-/

namespace OddPerfect.Angles

def L (b c v w : ℤ) := b*w + c*v
def D (a b c u v w : ℤ) := a*v*w + u*L b c v w
def N (a b c : ℤ) := a*c*(c^2-b^2)
def E (a b c u v w : ℤ) := b*c*D a b c u v w + a*(L b c v w)^2
def C (a b c u v w : ℤ) :=
  N a b c * v + L b c v w * (b*c*D a b c u v w - a*(2*c^2+b^2))
def F (a b c u v w : ℤ) :=
  D a b c u v w * (v^2*w^2 + v^2 + w^2) - u*(b*w^3 + c*v^3)
def V (b c v w : ℤ) := v*w*(c*w+b*v)

theorem angle_identity (a b c u v w : ℤ) :
    C a b c u v w * (v^2*w^2) + E a b c u v w * V b c v w =
      b*c*L b c v w * F a b c u v w := by
  unfold C E F N V D L
  ring

private lemma zero_of_small {r s : ℤ} (h : r ∣ s) (hsmall : |s| < |r|) : s = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hsmall

/-- No analytic estimates enter either divisibility argument. -/
theorem force_zero (a b c u v w : ℤ) (hL : L b c v w ≠ 0) (hN : N a b c ≠ 0)
    (hsmall : |b*c*L b c v w * F a b c u v w| + |E a b c u v w * V b c v w| <
      |v^2*w^2|)
    (hsharp : |N a b c * b*c * F a b c u v w| < |V b c v w|) :
    E a b c u v w = 0 := by
  have h := angle_identity a b c u v w
  have hC : C a b c u v w = 0 := by
    have he := eq_sub_of_add_eq h
    have hz : C a b c u v w * (v^2*w^2) = 0 := by
      apply zero_of_small (dvd_mul_left (v^2*w^2) (C a b c u v w))
      rw [he]
      exact lt_of_le_of_lt (abs_sub _ _) hsmall
    have hn : v^2*w^2 ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hsmall
      exact (not_lt_of_ge (add_nonneg (abs_nonneg _) (abs_nonneg _))) hsmall
    exact (mul_eq_zero.mp hz).resolve_right hn
  have hv : L b c v w ∣ N a b c * v := by
    refine ⟨a*(2*c^2+b^2) - b*c*D a b c u v w, ?_⟩
    unfold C at hC
    linear_combination hC
  have hD : L b c v w ∣ N a b c * D a b c u v w := by
    rw [show N a b c * D a b c u v w =
      N a b c * v * (a*w) + L b c v w * (N a b c*u) by unfold D; ring]
    exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_right _ _)
  have hE : L b c v w ∣ N a b c * E a b c u v w := by
    rw [show N a b c * E a b c u v w =
      N a b c * D a b c u v w * (b*c) + L b c v w * (a*N a b c*L b c v w)
      by unfold E; ring]
    exact dvd_add (dvd_mul_of_dvd_left hD _) (dvd_mul_right _ _)
  obtain ⟨j, hj⟩ := hE
  rw [hC, zero_mul, zero_add] at h
  have hjv : j * V b c v w = N a b c * b*c * F a b c u v w := by
    apply mul_left_cancel₀ hL
    linear_combination N a b c * h - V b c v w * hj
  have hzero := zero_of_small (dvd_mul_left (V b c v w) j)
    (by rw [hjv]; exact hsharp)
  have hV : V b c v w ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hsharp
    exact (not_lt_of_ge (abs_nonneg _)) hsharp
  rw [(mul_eq_zero.mp hzero).resolve_right hV, mul_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left hN

lemma parity (a b c u v w : ℤ)
    (ha : a ≡ 1 [ZMOD 2]) (hbc : b ≡ 1 [ZMOD 2] ∨ c ≡ 1 [ZMOD 2])
    (hu : u ≡ 1 [ZMOD 2]) (hv : v ≡ 1 [ZMOD 2]) (hw : w ≡ 1 [ZMOD 2]) :
    E a b c u v w ≠ 0 := by
  have aux (r s : ℤ) (hb : b ≡ r [ZMOD 2]) (hc : c ≡ s [ZMOD 2]) :
      E a b c u v w ≡ E 1 r s 1 1 1 [ZMOD 2] := by
    have hl := (hb.mul hw).add (hc.mul hv)
    have hd := ((ha.mul hv).mul hw).add (hu.mul hl)
    exact ((hb.mul hc).mul hd).add (ha.mul (hl.pow 2))
  intro h
  rw [h] at aux
  rcases hbc with hb | hc
  · rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · exact (by decide : ¬ (0 ≡ E 1 1 0 1 1 1 [ZMOD 2])) (aux 1 0 hb hc)
    · exact (by decide : ¬ (0 ≡ E 1 1 1 1 1 1 [ZMOD 2])) (aux 1 1 hb hc)
  · rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact (by decide : ¬ (0 ≡ E 1 0 1 1 1 1 [ZMOD 2])) (aux 0 1 hb hc)
    · exact (by decide : ¬ (0 ≡ E 1 1 1 1 1 1 [ZMOD 2])) (aux 1 1 hb hc)

theorem no_strict_maximum_core (a b c u v w : ℤ)
    (hL : L b c v w ≠ 0) (hN : N a b c ≠ 0)
    (ha : a ≡ 1 [ZMOD 2]) (hbc : b ≡ 1 [ZMOD 2] ∨ c ≡ 1 [ZMOD 2])
    (hu : u ≡ 1 [ZMOD 2]) (hv : v ≡ 1 [ZMOD 2]) (hw : w ≡ 1 [ZMOD 2])
    (hsmall : |b*c*L b c v w * F a b c u v w| + |E a b c u v w * V b c v w| <
      |v^2*w^2|)
    (hsharp : |N a b c * b*c * F a b c u v w| < |V b c v w|) : False :=
  parity a b c u v w ha hbc hu hv hw (force_zero a b c u v w hL hN hsmall hsharp)

/-- The equal-height case. Choose the sign of the first row to be positive.
The other signed values are either negative or congruent to the first
modulo 3. This excludes the exceptional coefficient a + b = 0. -/
private lemma signed_obstruction (u v w : ℤ) (hu : 3 < u)
    (h3 : ¬ (3 : ℤ) ∣ u^2+3)
    (hv : v < 0 ∨ (3 : ℤ) ∣ v-u) (hw : w < 0 ∨ (3 : ℤ) ∣ w-u) :
    (v-u)*(w-u) ≠ u^2+3 := by
  intro he
  rw [← he] at h3
  have hv' := hv.resolve_right (fun h => h3 (dvd_mul_of_dvd_left h _))
  have hw' := hw.resolve_right (fun h => h3 (dvd_mul_of_dvd_right h _))
  have hl : 1 ≤ -v := by omega
  have hr : 1 ≤ -w := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

/-- The finite congruence in e10-angles section 4.2. Taylor expansion supplies
the bound on D + 3(a+b+c). The right-hand side of this bound is W,
whereas the difference of the two single-share rows is smaller than W².
No primality assumption on the three row values is needed. -/
theorem no_equal_height_core (W a b c u v w : ℤ)
    (hW : Prime W) (hWu : ¬ W ∣ u) (hu : 3 < u) (h3 : ¬ (3 : ℤ) ∣ u^2+3)
    (hv : v < 0 ∨ (3 : ℤ) ∣ v-u) (hw : w < 0 ∨ (3 : ℤ) ∣ w-u)
    (h2 : W^2 ∣ u^2+3) (hvW : W ∣ v-u) (hwW : W ∣ w-u)
    (ha : a ≠ 0) (hABC : 2*a+b+c = 0) (hab : |a+b| < |W|)
    (hD : |D a b c u v w + 3*(a+b+c)| < |W|)
    (hDiff : |w-v| < |W^2|) (hdistinct : w ≠ v) : False := by
  have hprod : W^2 ∣ (v-u)*(w-u) := by
    rw [pow_two]
    exact mul_dvd_mul hvW hwW
  have hsum : W^2 ∣ (a+b+c)*(u^2+3) + a*((v-u)*(w-u)) :=
    dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right hprod _)
  have he : D a b c u v w + 3*(a+b+c) =
      (a+b+c)*(u^2+3) + a*((v-u)*(w-u)) + (a+b)*u*(w-v) := by
    unfold D L
    linear_combination (u*(v-u))*hABC
  have hz : D a b c u v w + 3*(a+b+c) = 0 := by
    apply zero_of_small _ hD
    rw [he]
    exact dvd_add (dvd_trans (dvd_pow_self W (by decide : 2 ≠ 0)) hsum)
      (dvd_mul_of_dvd_right (by simpa using dvd_sub hwW hvW) _)
  have hcoeff : ¬ W ∣ a+b := by
    intro hd
    have h0 := zero_of_small hd hab
    have h1 : (v-u)*(w-u) = u^2+3 := by
      apply mul_left_cancel₀ ha
      unfold D L at hz
      linear_combination hz - (u*v+3)*hABC - (u*w-u*v)*h0
    exact signed_obstruction u v w hu h3 hv hw h1
  have hdiv : W^2 ∣ (a+b)*u*(w-v) := by
    apply (dvd_add_right hsum).mp
    rw [← he, hz]
    exact dvd_zero _
  have hh := hW.pow_dvd_of_dvd_mul_left 2
    (mt hW.dvd_mul.mp (not_or.mpr ⟨hcoeff,hWu⟩)) hdiv
  exact hdistinct (sub_eq_zero.mp (zero_of_small hh hDiff))

end OddPerfect.Angles

#print axioms OddPerfect.Angles.no_strict_maximum_core
#print axioms OddPerfect.Angles.no_equal_height_core
