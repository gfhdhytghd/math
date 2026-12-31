import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Maximum principle for the finite network of disks

Conductances are reciprocals of edge lengths, zero off edges. A rank
decreasing toward the boundary can be taken to be the distance in the
unweighted graph to the nearest boundary vertex. No connectedness,
symmetry or tree assumption beyond these data is needed for the lemma.
-/

namespace OddPerfect

structure Network (ι : Type*) where
  nodes : Finset ι
  leaves : Finset ι
  sub : leaves ⊆ nodes
  c : ι → ι → ℝ
  rank : ι → ℕ
  nonneg : ∀ i ∈ nodes, ∀ j ∈ nodes, 0 ≤ c i j
  step : ∀ i ∈ nodes, i ∉ leaves → ∃ j ∈ nodes, 0 < c i j ∧ rank j < rank i

namespace Network

variable {ι : Type*} (T : Network ι)

noncomputable def slope (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ T.nodes, T.c i j*(u j-u i)

def Harmonic (u : ι → ℝ) : Prop :=
  ∀ i ∈ T.nodes, i ∉ T.leaves → T.slope u i = 0

/-- At a maximum on the boundary the outgoing slope is nonpositive. -/
theorem max_slope (u : ι → ℝ) (hu : T.Harmonic u)
    (a : ι) (ha : a ∈ T.leaves) (hm : ∀ j ∈ T.leaves, u j ≤ u a) :
    T.slope u a ≤ 0 := by
  classical
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image T.nodes u ⟨a,T.sub ha⟩
  let peaks := T.nodes.filter fun j => u j = u k
  have hp : k ∈ peaks := Finset.mem_filter.mpr ⟨hk,rfl⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image peaks T.rank ⟨k,hp⟩
  obtain ⟨hni,hei⟩ := Finset.mem_filter.mp hi
  have hl : i ∈ T.leaves := by
    by_contra hn
    obtain ⟨j,hj,hc,hr⟩ := T.step i hni hn
    have hlt : u j < u i := by
      rw [hei]
      exact lt_of_le_of_ne (hmax j hj) (fun h =>
        (not_lt_of_ge (hmin j (Finset.mem_filter.mpr ⟨hj,h⟩))) hr)
    have hneg : T.slope u i < 0 := by
      apply Finset.sum_neg'
      · intro b hb
        exact mul_nonpos_of_nonneg_of_nonpos (T.nonneg i hni b hb)
          (sub_nonpos.mpr ((hmax b hb).trans_eq hei.symm))
      exact ⟨j,hj,mul_neg_of_pos_of_neg hc (sub_neg.mpr hlt)⟩
    exact (ne_of_lt hneg) (hu i hni hn)
  apply Finset.sum_nonpos
  intro b hb
  exact mul_nonpos_of_nonneg_of_nonpos (T.nonneg a (T.sub ha) b hb)
    (sub_nonpos.mpr (((hmax b hb).trans_eq hei.symm).trans (hm i hl)))

theorem min_slope (u : ι → ℝ) (hu : T.Harmonic u)
    (a : ι) (ha : a ∈ T.leaves) (hm : ∀ j ∈ T.leaves, u a ≤ u j) :
    0 ≤ T.slope u a := by
  have he : ∀ i, T.slope (fun j => -u j) i = -T.slope u i := by
    intro i
    rw [slope,slope,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_neg,neg_sub_neg,neg_sub]
  have hh : T.Harmonic (fun j => -u j) := by
    intro i hi hin
    rw [he,hu i hi hin,neg_zero]
  have h := T.max_slope _ hh a ha (fun j hj => neg_le_neg (hm j hj))
  rwa [he,neg_nonpos] at h

end Network

end OddPerfect

#print axioms OddPerfect.Network.max_slope
