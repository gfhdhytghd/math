import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Closing the decic allocations

Each theorem is an implication from the estimates in the notes. The
number-theoretic reductions that supply those estimates are not axioms in
this file. In particular nothing here proves abc or Vojta, or claims to
resolve the radical inequality in full.
-/

namespace OddPerfect.Allocations

/-- QE. Here s is the height of H, nT is the height of the whole supplying
prime power and t that of its base. The two cases in hIndex cover a fourth
power and an exponent at least six (including unbounded exponents).
hProjection packages the row count and the shift for the unique list 321.
hTwo and hThree charge the remaining W shares once the supplier gives none.
The weak size inequalities from integer abc suffice. -/
theorem qe_floor (R r E s t nT : ℝ) (K k l : ℕ)
    (hE : 0 ≤ E)
    (hR : K+k = 4 → 2 < R)
    (hSize : 2*s ≥ 2*R+k) (hDer : s ≥ R+k-1)
    (hPay : (K : ℝ)+s ≤ 4*r+E)
    (hN : s+l ≤ nT) (hCharge : nT-4*t ≤ E)
    (hIndex : nT = 4*t ∨ nT ≤ 3*E)
    (hProjection : r < 2 → r-t < 1 →
      4 ≤ K+k ∧ (K+k = 4 → 2/3 ≤ r-t))
    (hTwo : K = 2 → l = 0 → E < 1/3 → 3/2 ≤ 2*(r-t)+E)
    (hThree : K = 3 → l = 0 → E < 2/3 → 2 ≤ 2*(r-t)+E) :
    min 4 (R/2+2) ≤ 2*r+E := by
  by_contra! hbad
  obtain ⟨h4,h3⟩ := lt_min_iff.mp hbad
  have hr : r < 2 := by linarith only [h4,hE]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hs : s ≥ R := by linarith only [hSize,hk0]
  have hl0 : (0 : ℝ) ≤ l := by positivity
  have hy : r-t < 1 := by linarith only [h3, hs, hN, hCharge, hE, hl0]
  obtain ⟨hlo, hshift⟩ := hProjection hr hy
  have hhi : K+k < 5 := by
    have h : (K : ℝ)+k < 5 := by linarith only [hPay, h3, hDer, hE]
    exact_mod_cast h
  have hsum : K+k = 4 := by omega
  have hsum' : (K : ℝ)+k = 4 := by exact_mod_cast hsum
  have hsmall := hshift hsum
  have he : E < 1 := by linarith only [hPay, h3, hDer, hsum']
  have hk1 : 0 < k := by
    have ht : (0 : ℝ) < k := by linarith only [h3, hPay, hsum', hE, hs]
    exact_mod_cast ht
  have hfour : nT = 4*t := hIndex.resolve_right (by
    intro hn
    have hbig := hR hsum
    by_cases hk : k = 1
    · have h1 : (k : ℝ) = 1 := by exact_mod_cast hk
      linarith only [hbig,h1,hSize,hN,hl0,hPay,h3,hsum',hn]
    · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith only [hbig,h2,hDer,hN,hl0,he,hn])
  have hleft : 2*(r-t)+E < 2-(s-R+l)/2 := by linarith only [h3, hfour, hN]
  have hδ : s-R+l < 4/3 := by linarith only [hleft, hsmall, hE]
  have hpos : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hl : l = 0 := by
    have ht : (l : ℝ) < 1 := by linarith only [hδ, hpos, hSize]
    have : l < 1 := by exact_mod_cast ht
    omega
  have hk3 : k < 3 := by
    have ht : (k : ℝ) < 3 := by linarith only [hδ, hDer, hl0]
    exact_mod_cast ht
  rcases (show k = 1 ∨ k = 2 by omega) with h | h
  · have hw : 2*(r-t)+E < 7/4 := by linarith only [hleft, hpos, hSize, hl0]
    have ht := hThree (by omega) hl (by linarith only [hw, hsmall])
    linarith only [ht, hw]
  · have hk2 : (k : ℝ) = 2 := by exact_mod_cast h
    have hw : 2*(r-t)+E < 3/2 := by linarith only [hleft, hk2, hDer, hl0]
    exact (not_lt_of_ge (hTwo (by omega) hl (by linarith only [hw, hsmall]))) hw

/-- The weaker non-strict binary bound suffices for the exclusion. -/
theorem no_QE (P Q R r E s t nT : ℝ) (K k l : ℕ)
    (hE : 0 ≤ E)
    (hp : P ≤ 10) (hQ : Q < 2*P) (hBinary : 3*Q ≤ 10*R+2*P)
    (hRad : Q ≥ 2*R+8+2*r+E)
    (hSize : 2*s ≥ 2*R+k) (hDer : s ≥ R+k-1)
    (hPay : (K : ℝ)+s ≤ 4*r+E)
    (hN : s+l ≤ nT) (hCharge : nT-4*t ≤ E)
    (hIndex : nT = 4*t ∨ nT ≤ 3*E)
    (hProjection : r < 2 → r-t < 1 →
      4 ≤ K+k ∧ (K+k = 4 → 2/3 ≤ r-t))
    (hTwo : K = 2 → l = 0 → E < 1/3 → 3/2 ≤ 2*(r-t)+E)
    (hThree : K = 3 → l = 0 → E < 2/3 → 2 ≤ 2*(r-t)+E) : False := by
  have h1 : 3*(2*r+E) ≤ 4*R-4 := by linarith only [hBinary, hRad, hp]
  have h2 : 2*r+E < 12-2*R := by linarith only [hp, hQ, hRad]
  have hr : K+k = 4 → 2 < R := by
    intro heq
    have hsum : (K : ℝ)+k = 4 := by exact_mod_cast heq
    linarith only [h1, hPay, hDer, hsum, hE]
  have hfloor := qe_floor R r E s t nT K k l hE hr hSize hDer hPay
    hN hCharge hIndex hProjection hTwo hThree
  rcases min_le_iff.mp hfloor with h | h <;> linarith only [h, h1, h2]

/-- QQ. The parameters K,k count the W shares, m counts those of K
coming from fourth powers. δ = [H] - R and D sums the ordinary heights.
hHigh, hFourth and hOther charge the external suppliers. hMany and hSix are
the projection/spacing consequences when U = 10-K-k is at least seven
or exactly six, respectively. No restriction to the four CSV labels. -/
theorem no_QQ (R Q r E ω δ D : ℝ) (K k m : ℕ)
    (hE : 0 ≤ E)
    (hBinary : Q ≤ 5*R) (hRad : Q ≥ 2*R+8+2*r+E)
    (hPos : 0 < δ) (hSize : 2*δ ≥ k) (hDer : δ > (k : ℝ)-1)
    (hAbc : δ ≤ 1+r)
    (hDiff : 0 < 24-Q+ω-2*R-δ) (hRep : 0 < 24-Q+r-2*R-δ)
    (hBalance : 2*D ≤ 10-(K : ℝ)+4*r+E-ω-2*δ)
    (hRows : K+k ≤ 5 → 1 ≤ r ∧ 8-(K : ℝ)-k ≤ D)
    (hHigh : (K : ℝ)-m ≤ 3*E)
    (hFourth : 1 ≤ m → 2*r+E ≥ 2*((K : ℝ)-m)/3+m-1/2)
    (hOther : m = 0 → 2*r+E ≥ 2*(K : ℝ)/3)
    (hMany : K+k ≤ 3 →
      (1 ≤ m → 5/4 ≤ r) ∧ (2 ≤ m → 3/2 ≤ r) ∧
      (m = 0 → E ≥ (K : ℝ)*(5-4*r)))
    (hSix : K+k = 4 → 2 ≤ m → 5/4 ≤ r ∧ (3 ≤ m → 3/2 ≤ r)) :
    False := by
  have htotal : 11*r+7*E+3*δ < 16 := by linarith only [hBinary, hRad, hRep]
  have hr2 : r < 3/2 := by linarith only [htotal, hE, hPos]
  have hk2 : k ≤ 2 := by
    have h : (k : ℝ) < 3 := by linarith only [htotal, hAbc, hDer, hE]
    have : k < 3 := by exact_mod_cast h
    omega
  have hK3 : K ≤ 3 := by
    by_contra! hn
    have h4 : (4 : ℝ) ≤ K := by exact_mod_cast (show 4 ≤ K by omega)
    by_cases h0 : m = 0
    · have hz : (m : ℝ) = 0 := by exact_mod_cast h0
      linarith only [h4, hOther h0, htotal, hPos, hz, hHigh]
    have h1 : 1 ≤ m := by omega
    have hf := hFourth h1
    have h1' : (1 : ℝ) ≤ m := by exact_mod_cast h1
    have h2 : (m : ℝ) < 2 := by linarith only [htotal, hHigh, hf, h4, hPos]
    have h5 : (K : ℝ)+k < 5 := by
      linarith only [htotal, hHigh, hf, h4, h1', hSize]
    have h5' : K+k < 5 := by exact_mod_cast h5
    have hlow := (hRows (by omega)).1
    have h2' : m < 2 := by exact_mod_cast h2
    have h1m : (m : ℝ) = 1 := by exact_mod_cast (show m = 1 by omega)
    linarith only [hlow, hHigh, h4, h1m, htotal, hPos]
  obtain ⟨hr1, hD⟩ := hRows (by omega)
  have hK : (K : ℝ) ≤ 3 := by exact_mod_cast hK3
  have h15 : 2+2*r+4*E+9*δ < 3*(K : ℝ)+6*k := by
    linarith only [hBinary, hRad, hDiff, hBalance, hD]
  by_cases U : K+k ≤ 3
  · obtain ⟨h1, h2, h0⟩ := hMany U
    have hlt : m ≤ 1 := by
      by_contra! h
      exact hr2.not_ge (h2 h)
    have hK1 : K ≤ 1 := by
      by_contra! hh
      have hh' : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
      by_cases h : m = 0
      · have hm0 : (m : ℝ) = 0 := by exact_mod_cast h
        have hp : 0 ≤ 5-4*r := by linarith only [htotal, hHigh, hh', hm0, hPos]
        have he := mul_le_mul_of_nonneg_right hh' hp
        linarith only [he, h0 h, htotal, hr1, hPos, hHigh, hh', hm0]
      · have hm1 : (m : ℝ) = 1 := by exact_mod_cast (show m = 1 by omega)
        linarith only [h1 (by omega), hm1, hh', hHigh, htotal, hPos]
    have hk1 : (K : ℝ) ≤ 1 := by exact_mod_cast hK1
    have hcase : K = 0 ∨ E ≥ 1/3 ∨ 5/4 ≤ r := by
      by_cases h : K = 0
      · exact Or.inl h
      by_cases h' : m = 0
      · have hm0 : (m : ℝ) = 0 := by exact_mod_cast h'
        have hh : (K : ℝ) = 1 := by exact_mod_cast (show K = 1 by omega)
        exact Or.inr (Or.inl (by linarith only [hh, hm0, hHigh]))
      · exact Or.inr (Or.inr (h1 (by omega)))
    interval_cases k <;> norm_num at h15 hSize hDer <;>
      rcases hcase with h | h | h
    all_goals
      try rw [h] at h15
      norm_num at h15
      linarith only [h15, hSize, hDer, htotal, hr1, hE, hk1, h, hPos]
  · have h4 : (4 : ℝ) ≤ (K : ℝ)+k := by exact_mod_cast (show 4 ≤ K+k by omega)
    have hk1 : (1 : ℝ) ≤ k := by linarith only [h4, hK]
    have h2 : (2 : ℝ) ≤ m := by
      by_contra! h
      have h' : m < 2 := by exact_mod_cast h
      have h1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
      interval_cases k <;> norm_num at h4 hSize hDer hk1 <;>
        linarith only [h4, h1, hHigh, hSize, hDer, htotal, hr1]
    have h2' : 2 ≤ m := by exact_mod_cast h2
    by_cases heq : K+k = 4
    · obtain ⟨hr5, h3⟩ := hSix heq h2'
      have hm2 : (m : ℝ) ≤ 2 := by
        exact_mod_cast (show m ≤ 2 by
          by_contra! hn
          exact hr2.not_ge (h3 hn))
      linarith only [h4, hHigh, hSize, hDer, htotal, hr5, hm2, hK]
    · have hh : (k : ℝ) = 2 := by exact_mod_cast (show k = 2 by omega)
      have h3 : (K : ℝ) = 3 := by exact_mod_cast (show K = 3 by omega)
      have he : 2 < (m : ℝ) := by linarith only [h3, hh, hHigh, htotal, hDer, hr1]
      have he' : 2 < m := by exact_mod_cast he
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      linarith only [hFourth (by omega), h3, hh, htotal, hDer, hE, hm3]

end OddPerfect.Allocations

#print axioms OddPerfect.Allocations.qe_floor
#print axioms OddPerfect.Allocations.no_QE
#print axioms OddPerfect.Allocations.no_QQ
