import Disks
import Repeat

/-!
# From the finite network and QQ polynomial reductions to Q ≤ 5R

All global selections use the finite maximum principle. The data in
Disks.Family are still inputs: the construction of a nonarchimedean
tree from the original integer and geometric hypotheses is separate.
-/

open Polynomial

namespace OddPerfect.Disks

variable {𝕜 ι : Type*} [Field 𝕜] [CharP 𝕜 2] [PerfectRing 𝕜 2]
    {n : ℕ} {P Q R : ℝ}

/-- A disk with large Z cannot realize the maximum when Q > 5R. -/
theorem Family.zero_Z (D : Family 𝕜 ι n P Q R True) (h5 : 5*R < Q) :
    ∀ i ∈ D.tree.leaves, D.uZ i = 0 := by
  obtain ⟨a,ha,_⟩ := D.point
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image D.tree.leaves D.uZ ⟨a,ha⟩
  have he : D.uZ i = 0 := by
    cases (D.regular i hi).2.2.2 with
    | largeP _ _ h0 => exact h0
    | units _ h0 => exact h0
    | largeZ B _ ha0 hd hpz _ _ hQQ =>
      have h := D.tree.max_slope _ D.zHarm i hi hmax
      rw [D.zSlope i hi] at h
      have hb := (D.limits i hi).2 ha0
      obtain ⟨hf,H,hh⟩ := hQQ trivial
      have hm := Double.large_Z_QQ _ B _ H _ (D.hp i hi) (by omega) (D.hz i hi)
        hd hpz hf hh
      have hm' : ((D.q i).natDegree : ℝ) ≤ 5*(D.Z i).natDegree := by exact_mod_cast hm
      have hs : 0 < ((D.Z i).natDegree : ℝ) := by exact_mod_cast D.hz i hi
      have hr : 0 < R := by linarith only [D.pos,D.six]
      linarith only [h,mul_le_mul_of_nonneg_left hm' hr.le,mul_lt_mul_of_pos_right h5 hs]
  intro j hj
  exact le_antisymm ((hmax j hj).trans_eq he) (D.regular j hj).2.1

/-- At a maximum of the A potential we get 2m ≤ 7S from 2P ≤ 7R.
The Z potential, now constant on the boundary, gives M/S = Q/R. -/
theorem QQ_bound (D : Family 𝕜 ι n P Q R True) : Q ≤ 5*R := by
  have h7 := D.origin.bounds.2.2.2.1.le
  by_contra! h5
  have hz := D.zero_Z h5
  obtain ⟨a,ha,_⟩ := D.point
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image D.tree.leaves D.uA ⟨a,ha⟩
  have hA := D.tree.max_slope _ D.aHarm i hi hmax
  rw [D.aSlope i hi] at hA
  have hZ : Q*(D.Z i).natDegree = R*(D.q i).natDegree := by
    have h := D.tree.max_slope _ D.zHarm i hi
      (fun j hj => ((hz j hj).trans (hz i hi).symm).le)
    have h' := D.tree.min_slope _ D.zHarm i hi
      (fun j hj => ((hz i hi).trans (hz j hj).symm).le)
    rw [D.zSlope i hi] at h h'
    exact sub_eq_zero.mp (le_antisymm h h')
  have hm : 5*(D.Z i).natDegree < (D.q i).natDegree := by
    have hr : 0 < R := by linarith only [D.pos,D.six]
    have hs : 0 < ((D.Z i).natDegree : ℝ) := by exact_mod_cast D.hz i hi
    have h : 5*((D.Z i).natDegree : ℝ) < (D.q i).natDegree := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hZ,mul_lt_mul_of_pos_right h5 hs]
    exact_mod_cast h
  have hp : 2*(D.p i).natDegree ≤ 7*(D.Z i).natDegree := by
    have h : 2*((D.p i).natDegree : ℝ) ≤ 7*(D.Z i).natDegree := by
      apply le_of_mul_le_mul_left _ D.pos
      linarith only [hA,hZ,mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ)
        (D.q i).natDegree)]
    exact_mod_cast h
  have h6 := (D.limits i hi).1 (hz i hi)
  cases (D.regular i hi).2.2.2 with
  | largeZ _ hlt => exact (ne_of_gt hlt) (hz i hi)
  | largeP A H _ hf haq hq hh _ =>
    have hprod : A*D.q i ≠ 0 := by rw [haq]; exact pow_ne_zero _ (ne_zero_of_natDegree_gt (D.hp i hi))
    have hdeg := congrArg natDegree haq
    rw [natDegree_mul (mul_ne_zero_iff.mp hprod).1 (mul_ne_zero_iff.mp hprod).2,
      natDegree_pow] at hdeg
    exact LargeP.no_high_ratio _ _ _ A H (D.hz i hi) (D.hp i hi) hf haq hq h6
      (by omega) hm hh
  | units B _ _ hd hf _ hQQ =>
    obtain ⟨H,hg,hh,hlo,hhi⟩ := hQQ trivial
    have h := Double.unit_QQ _ _ B H (D.hz i hi) hf hg hh hlo (by omega) hp
    omega

/-- Apply the QQ estimate to the endgame. The geometric bound on repeated
roots, the projection, shift and supply estimates are explicit inputs. -/
theorem no_QQ_of_disks (F : Family 𝕜 ι n P Q R True)
    (r E δ D : ℝ) (K k m : ℕ)
    (H : Entry.Supply F.origin (R+δ) k) (hE : 0 ≤ E)
    (hRad : Q ≥ 2*R+8+2*r+E)
    (hAbc : δ ≤ 1+r)
    (hQQ : (F.origin.Z*H.H)^2 ∣ F.origin.q+1) (hRepeat : Entry.RepeatInput F.origin r)
    (hBalance : 2*D ≤ 10-(K : ℝ)+4*r+E-(2*P-Q)-2*δ)
    (hRows : K+k ≤ 5 → 1 ≤ r ∧ 8-(K : ℝ)-k ≤ D)
    (hHigh : (K : ℝ)-m ≤ 3*E)
    (hFourth : 1 ≤ m → 2*r+E ≥ 2*((K : ℝ)-m)/3+m-1/2)
    (hOther : m = 0 → 2*r+E ≥ 2*(K : ℝ)/3)
    (hMany : K+k ≤ 3 →
      (1 ≤ m → 5/4 ≤ r) ∧ (2 ≤ m → 3/2 ≤ r) ∧
      (m = 0 → E ≥ (K : ℝ)*(5-4*r)))
    (hSix : K+k = 4 → 2 ≤ m → 5/4 ≤ r ∧ (3 ≤ m → 3/2 ≤ r)) :
    False := by
  obtain ⟨hPos,hSize,hDer⟩ := H.bounds
  obtain ⟨h1,h2⟩ := H.allowance hRepeat hQQ
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hDiff : 0 < 24-Q+(2*P-Q)-2*R-δ := by
    apply pos_of_mul_pos_right _ hn
    linarith only [h1]
  have hRep : 0 < 24-Q+r-2*R-δ := by
    apply pos_of_mul_pos_right _ hn
    linarith only [h2]
  exact Allocations.no_QQ R Q r E (2*P-Q) δ D K k m hE (QQ_bound F)
    hRad (by linarith only [hPos]) (by linarith only [hSize]) (by linarith only [hDer]) hAbc
    hDiff hRep hBalance hRows hHigh hFourth hOther hMany hSix

end OddPerfect.Disks

#print axioms OddPerfect.Double.unit_QQ
#print axioms OddPerfect.Double.large_Z_QQ
#print axioms OddPerfect.Disks.QQ_bound
#print axioms OddPerfect.Disks.no_QQ_of_disks
