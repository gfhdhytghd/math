import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer, degree and mass calculations in odd-rotation.md, balanced-roots.md
and first-layer.md. Analytic continuation, the description of the eigenspaces,
the integral-points theorem and the graph inputs are not formalized here. -/
namespace OddPerfect.OddRotation

/-- c of the ℓ signs are positive. Equality of the two representations
of the mean forces a constant sign, including the exceptional case ℓ = 3. -/
theorem sign_mean {ℓ t c : ℕ} (ho : Odd ℓ) (ht : ℓ.Coprime t) (hc : c ≤ ℓ)
    {z : ℤ} (hz : (t : ℤ) * (2*c - (ℓ : ℤ)) = (ℓ : ℤ)*z) :
    c = 0 ∨ c = ℓ := by
  have hdiv : ℓ ∣ (t * 2) * c := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨z + (t : ℤ), ?_⟩
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_add, ← hz]
    ring
  have h : ℓ ∣ c :=
    (ht.mul_right (Nat.coprime_two_right.mpr ho)).dvd_of_dvd_mul_left hdiv
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h hlt)
  · exact Or.inr heq

/-- A degree ℓ − 1 block with room for at most two dimensions. -/
theorem odd_block {ℓ d : ℕ} (ho : Odd ℓ) (hp : 1 < ℓ)
    (hd : d ≤ 2) (he : ℓ-1 ≤ d) : ℓ = 3 ∧ d = 2 := by
  obtain ⟨k,hk⟩ := ho
  omega

theorem balanced_count {s l r : ℕ} (hd : l+r = 2*s) (hb : l = r) :
    l = s ∧ r = s := by
  omega

/-- J₂, Jhigh are sums of base sizes, and I, I₂, D are masses. -/
theorem next_two {I I₂ J₂ Jhigh D J : ℝ} (hi : J₂+Jhigh = I)
    (hj : I₂ ≤ Jhigh) (hm : 2*J₂+4*Jhigh ≤ J) (hd : I ≤ D) :
    2*I + 2*I₂ ≤ J ∧ 4*I + 2*I₂ ≤ I + J + D :=
  ⟨by linarith, by linarith⟩

theorem external_cost {γ γF I₂ Ihigh Jhigh B : ℝ}
    (h : 2*γF + Ihigh + 4*Jhigh + B ≤ 2*γ) (hj : I₂ ≤ Jhigh) :
    γF + Ihigh/2 + 2*I₂ + B/2 ≤ γ := by
  linarith

#print axioms sign_mean
#print axioms odd_block
#print axioms balanced_count
#print axioms next_two
#print axioms external_cost
end OddPerfect.OddRotation
