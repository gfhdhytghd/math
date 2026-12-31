import Entry
import LargeZ
import Network
import Allocations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# From the reduced disks to the global bound and QE

The input is a finite family of polynomial reductions satisfying the
divisibilities and degree properties stated in e10-caps, sections 2–5.
The nonarchimedean construction of this family is *not* formalized.
In particular the reductions on the disk of an actual odd integer point
must carry the extra data indicated by the 'actual' parameter.
-/

open Polynomial

namespace OddPerfect.Disks

variable {𝕜 : Type*} [Field 𝕜]

/-- In the large-Z case the two divisibilities give p ∣ B². If the
degree bound is sharp, then p is proportional to Z^4, incompatible
with a residue class at which Z vanishes and p does not. -/
theorem large_Z_bound (Z p B : 𝕜[X]) (M : ℕ)
    (hz : 0 < Z.natDegree) (hb : 0 < B.natDegree)
    (hdeg : B.natDegree + M = 2*p.natDegree)
    (hp : p ∣ Z^4) (hg : Z^2 ∣ p^2+p+B) :
    3*M ≤ 10*Z.natDegree+2*p.natDegree ∧
    ((∃ x : 𝕜, eval x Z = 0 ∧ eval x p ≠ 0) → 3*M < 10*Z.natDegree+2*p.natDegree) := by
  have hdiv := Double.div_square hp hg
  have hd := natDegree_le_of_dvd hdiv (pow_ne_zero _ (ne_zero_of_natDegree_gt hb))
  rw [natDegree_pow] at hd
  obtain ⟨L,hL⟩ := hp
  have hn : p*L ≠ 0 := by rw [← hL]; exact pow_ne_zero _ (ne_zero_of_natDegree_gt hz)
  obtain ⟨hp0,hl0⟩ := mul_ne_zero_iff.mp hn
  have hdL := congrArg natDegree hL
  rw [natDegree_pow,natDegree_mul hp0 hl0] at hdL
  refine ⟨by omega, ?_⟩
  rintro ⟨x,hxz,hxp⟩
  by_contra! hh
  have he : L.natDegree = 0 := by omega
  have heval := congrArg (eval x) hL
  rw [eval_pow,hxz,zero_pow (by decide : 4 ≠ 0),eval_mul] at heval
  have hv := (mul_eq_zero.mp heval.symm).resolve_left hxp
  apply hl0
  calc
    L = C (L.coeff 0) := eq_C_of_natDegree_eq_zero he
    _ = 0 := by
      rw [eq_C_of_natDegree_eq_zero he,eval_C] at hv
      rw [hv,map_zero]

/-- When nonconstant p divides Z^4, the whole of Z² cannot divide p²+p+1. -/
private lemma incompatible {p Z : 𝕜[X]} (hp : 0 < p.natDegree)
    (hpz : p ∣ Z^4) (hg : Z^2 ∣ p^2+p+1) : False := by
  have bad := Double.div_square hpz hg
  rw [one_pow] at bad
  have hs := natDegree_le_of_dvd bad one_ne_zero
  rw [natDegree_one] at hs
  omega

/-- The remaining cases after q is known to have unit norm. For a
QQ family extra information is available on large-Z and unit disks.
When H has norm greater than one, replace H by Z for these conditions. -/
inductive Local (Z p q : 𝕜[X]) (uZ uA : ℝ) (actual qq : Prop) : Prop
  | largeP (A H : 𝕜[X]) (hZ0 : uZ = 0) (hF : p ∣ Decic.f5 Z) (hA : A*q = p^2)
      (hq : Z^2 ∣ q+1)
      (hH : Z^3 ∣ q+1 ∨ (0 < H.natDegree ∧ Z^2*H ∣ q+1 ∧ Z^2 ∣ H^2+H+1))
      (hpoint : ¬ actual)
  | largeZ (B : 𝕜[X]) (hZ : 0 < uZ) (hA0 : uA = 0)
      (hdeg : B.natDegree+q.natDegree = 2*p.natDegree)
      (hp : p ∣ Z^4) (hg : Z^2 ∣ p^2+p+B)
      (hpoint : actual → ∃ x : 𝕜, eval x Z = 0 ∧ eval x p ≠ 0)
      (hQQ : qq → B+1 ∣ p^2+p+1 ∧ ∃ H : 𝕜[X],
        Z^4 ∣ p^2+p+B ∨ (0 < H.natDegree ∧ Z^2 ∣ H^2+H+1 ∧ Z^2*(H^2*(B+1)) ∣ p^2+p+B))
  | units (B : 𝕜[X]) (hZ0 : uZ = 0) (hA0 : uA = 0)
      (hdeg : B.natDegree+q.natDegree = 2*p.natDegree)
      (hp : p ∣ Decic.f5 Z) (hg : Z^2 ∣ p^2+p+B)
      (hQQ : qq → ∃ H : 𝕜[X], (Z*H)^2 ∣ p^2+p+B ∧ (H = Z ∨ Z^2 ∣ H^2+H+1) ∧
        Z.natDegree ≤ H.natDegree ∧ 2*Z.natDegree+2*H.natDegree ≤ q.natDegree)

/-- The first two alternatives are the large-q disk and the disk
with both p and Z of norm greater than one. -/
def Input (Z p q : 𝕜[X]) (uZ uA : ℝ) (actual qq : Prop) : Prop :=
  ((p ∣ Decic.f5 Z ∨ p ∣ Z^4) ∧ Z^2 ∣ p^2+p+1) ∨
  (0 < q.natDegree ∧ p ∣ Z^4 ∧ q ∣ p^2 ∧ Z^2 ∣ q+1) ∨
  (0 < q.natDegree ∧ 0 ≤ uZ ∧ 0 ≤ uA ∧ Local Z p q uZ uA actual qq)

/-- uZ and uA are the potentials Q log‖Z‖ − R log‖q‖ and
Q log‖A‖ − (2P−Q) log‖q‖ on the finite tree. In particular the
leaf values when q is a unit are Q times the respective log norms.
The identities for the slopes, harmonicity in the interior and the
three sums are the nonarchimedean inputs from root coverage. -/
structure Family (𝕜 ι : Type*) [Field 𝕜] (n : ℕ) (P Q R : ℝ) (qq : Prop) where
  tree : Network ι
  Z : ι → 𝕜[X]
  p : ι → 𝕜[X]
  q : ι → 𝕜[X]
  uZ : ι → ℝ
  uA : ι → ℝ
  actual : ι → Prop
  point : ∃ i ∈ tree.leaves, actual i
  hz : ∀ i ∈ tree.leaves, 0 < (Z i).natDegree
  hp : ∀ i ∈ tree.leaves, 0 < (p i).natDegree
  input : ∀ i ∈ tree.leaves, Input (Z i) (p i) (q i) (uZ i) (uA i) (actual i) qq
  zHarm : tree.Harmonic uZ
  aHarm : tree.Harmonic uA
  zSlope : ∀ i ∈ tree.leaves, tree.slope uZ i = Q*(Z i).natDegree-R*(q i).natDegree
  aSlope : ∀ i ∈ tree.leaves, tree.slope uA i = 2*(Q*(p i).natDegree-P*(q i).natDegree)
  Psum : ((∑ i ∈ tree.leaves, (p i).natDegree : ℕ) : ℝ) = n*P
  Qsum : ((∑ i ∈ tree.leaves, (q i).natDegree : ℕ) : ℝ) = n*Q
  Rsum : ((∑ i ∈ tree.leaves, (Z i).natDegree : ℕ) : ℝ) = n*R
  origin : Entry.Data n P Q R

variable {ι : Type*} {n : ℕ} {P Q R : ℝ} {qq : Prop}

lemma Family.pos (D : Family 𝕜 ι n P Q R qq) : 0 < Q := D.origin.bounds.1

lemma Family.omegaPos (D : Family 𝕜 ι n P Q R qq) : Q < 2*P := D.origin.bounds.2.1

lemma Family.six (D : Family 𝕜 ι n P Q R qq) : Q < 6*R := D.origin.bounds.2.2.2.2

lemma Family.positive_n (D : Family 𝕜 ι n P Q R qq) : 0 < n :=
  D.origin.nW ▸ D.origin.hw

variable [CharP 𝕜 2]

theorem Family.regular (D : Family 𝕜 ι n P Q R qq) (i : ι) (hi : i ∈ D.tree.leaves) :
    0 < (D.q i).natDegree ∧ 0 ≤ D.uZ i ∧ 0 ≤ D.uA i ∧
      Local (D.Z i) (D.p i) (D.q i) (D.uZ i) (D.uA i) (D.actual i) qq := by
  rcases D.input i hi with ⟨hf|hf,hg⟩ | ⟨hm,hpz,hqp,hq⟩ | h
  · exact (Decic.no_large_q _ _ (D.hz i hi) (D.hp i hi) hf hg).elim
  · exact (incompatible (D.hp i hi) hf hg).elim
  · obtain ⟨T,hT⟩ := hq
    have hc : IsCoprime (D.q i) ((D.Z i)^2) := by
      refine ⟨-1,T,?_⟩
      linear_combination -hT
    have hd : D.q i ∣ ((D.Z i)^2)^4 := by
      rw [show ((D.Z i)^2)^4 = ((D.Z i)^4)^2 by ring]
      exact dvd_trans hqp (pow_dvd_pow_of_dvd hpz 2)
    have hbad := hc.pow_right.dvd_of_dvd_mul_left
      (show D.q i ∣ ((D.Z i)^2)^4 * 1 by rwa [mul_one])
    have hn := natDegree_le_of_dvd hbad one_ne_zero
    rw [natDegree_one] at hn
    omega
  · exact h

/-- Applying the minimum principle to the two potentials gives the
local upper bound on M and positivity of the degree of A. -/
theorem Family.limits (D : Family 𝕜 ι n P Q R qq) (i : ι) (hi : i ∈ D.tree.leaves) :
    (D.uZ i = 0 → (D.q i).natDegree < 6*(D.Z i).natDegree) ∧
    (D.uA i = 0 → (D.q i).natDegree < 2*(D.p i).natDegree) := by
  have hr : 0 < R := by linarith only [D.six,D.pos]
  constructor
  · intro h0
    have h := D.tree.min_slope _ D.zHarm i hi
      (fun j hj => h0.trans_le (D.regular j hj).2.1)
    rw [D.zSlope i hi] at h
    have hs : 0 < ((D.Z i).natDegree : ℝ) := by exact_mod_cast D.hz i hi
    have h6 := mul_lt_mul_of_pos_right D.six hs
    have hd : ((D.q i).natDegree : ℝ) < 6*(D.Z i).natDegree := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [h,h6]
    exact_mod_cast hd
  · intro h0
    have h := D.tree.min_slope _ D.aHarm i hi
      (fun j hj => h0.trans_le (D.regular j hj).2.2.1)
    rw [D.aSlope i hi] at h
    have hs : 0 < ((D.q i).natDegree : ℝ) := by exact_mod_cast (D.regular i hi).1
    have h2 := mul_lt_mul_of_pos_right D.omegaPos hs
    have hd : ((D.q i).natDegree : ℝ) < 2*(D.p i).natDegree := by
      apply lt_of_mul_lt_mul_left _ D.pos.le
      linarith only [h,h2]
    exact_mod_cast hd

variable [PerfectRing 𝕜 2]

theorem local_bound (D : Family 𝕜 ι n P Q R qq) (i : ι) (hi : i ∈ D.tree.leaves) :
    3*(D.q i).natDegree ≤ 10*(D.Z i).natDegree+2*(D.p i).natDegree ∧
    (D.actual i → 3*(D.q i).natDegree < 10*(D.Z i).natDegree+2*(D.p i).natDegree) := by
  obtain ⟨h6,h2⟩ := D.limits i hi
  cases (D.regular i hi).2.2.2 with
  | largeP A H h0 hf hA hq hH hpoint =>
    have h := LargeP.large_p_disk_bound _ _ _ A H (D.hz i hi) (D.hp i hi)
      hf hA hq (h6 h0) hH
    exact ⟨by omega, fun a => (hpoint a).elim⟩
  | largeZ B _ h0 hd hpz hg hpoint _ =>
    have hb := h2 h0
    obtain ⟨h,h'⟩ := large_Z_bound _ _ B _ (D.hz i hi) (by omega) hd hpz hg
    exact ⟨h,fun a => h' (hpoint a)⟩
  | units B hZ hA hd hf hg _ =>
    have hb := h2 hA
    obtain ⟨J,hj⟩ := hf
    have h := Decic.unit_disk_bound _ _ J B _ hj.symm hg hd (by omega) (h6 hZ)
    exact ⟨h.le, fun _ => h⟩

/-- The sum loses at least one full degree, even if all disks except
the distinguished one give equality. -/
theorem global_bound (D : Family 𝕜 ι n P Q R qq) :
    3*Q + 1/(n : ℝ) ≤ 10*R+2*P := by
  have hd := local_bound D
  obtain ⟨a,ha,hpoint⟩ := D.point
  have h : (∑ i ∈ D.tree.leaves, 3*(D.q i).natDegree) <
      ∑ i ∈ D.tree.leaves, (10*(D.Z i).natDegree+2*(D.p i).natDegree) :=
    Finset.sum_lt_sum (fun i hi => (hd i hi).1) ⟨a,ha,(hd a ha).2 hpoint⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.add_one_le_iff.mpr h)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    D.Qsum,D.Psum,D.Rsum] at hh
  norm_num at hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast D.positive_n
  rw [← le_sub_iff_add_le',div_le_iff₀ hn']
  linarith only [hh]

/-- Substituting the reduced disk data directly into the QE endgame.
The projection, shift and supply estimates remain explicit inputs. -/
theorem no_QE_of_disks (D : Family 𝕜 ι n P Q R qq)
    (r E s t nT : ℝ) (K k l : ℕ)
    (H : Entry.Supply D.origin s k) (hE : 0 ≤ E)
    (hRad : Q ≥ 2*R+8+2*r+E)
    (hPay : (K : ℝ)+s ≤ 4*r+E)
    (hN : s+l ≤ nT) (hCharge : nT-4*t ≤ E)
    (hIndex : nT = 4*t ∨ nT ≤ 3*E)
    (hProjection : r < 2 → r-t < 1 →
      4 ≤ K+k ∧ (K+k = 4 → 2/3 ≤ r-t))
    (hTwo : K = 2 → l = 0 → E < 1/3 → 3/2 ≤ 2*(r-t)+E)
    (hThree : K = 3 → l = 0 → E < 2/3 → 2 ≤ 2*(r-t)+E) : False := by
  obtain ⟨_,hSize,hDer⟩ := H.bounds
  have hp := D.origin.bounds.2.2.1
  have hn := D.positive_n
  have hb := global_bound D
  have hpos : 0 < 1/(n : ℝ) := by positivity
  exact Allocations.no_QE P Q R r E s t nT K k l hE hp D.omegaPos
    (by linarith only [hb,hpos]) hRad hSize hDer.le hPay hN hCharge hIndex
    hProjection hTwo hThree

end OddPerfect.Disks

#print axioms OddPerfect.Disks.global_bound
#print axioms OddPerfect.Disks.no_QE_of_disks
