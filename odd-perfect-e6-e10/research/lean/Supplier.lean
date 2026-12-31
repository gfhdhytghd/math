import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# External suppliers before the decic curve reduction

The logarithmic inputs to `caps` are the two integer bounds after
normalization, plus the radical and size inequalities. The inputs to
`multiple` explicitly separate the two-column estimate, the square-class
and parity obstructions, and the finite-core estimate.
-/

namespace OddPerfect.Supplier

structure Caps (R g : ℝ) : Prop where
  total : g ≤ 52/11
  shifted : g-2*R/3 ≤ 76/33
  doubled : 2*g-R ≤ 64/11

theorem caps (P Q R g : ℝ)
    (hp : P ≤ 10) (hu : Q ≤ 2*P) (hrad : 2*R+8+g ≤ Q)
    (h4 : 4*Q ≤ 20*R+P) (h3 : P < 3*R → 3*Q ≤ 11*R+2*P) :
    Caps R g := by
  by_cases h : P < 3*R
  · have hq := h3 h
    constructor <;> linarith only [hq,hp,hu,hrad]
  · constructor <;> linarith only [h,hp,h4,hrad]

/-- Data after projection in Section 4. The row with b shares has height x.
The other row has d shares and height u. A row giving T but not W forces
the two smaller heights to agree. For b = 3, this would imply a square
(so this case is excluded). For b = 4, the odd-integer obstruction gives
2u ≥ x. In the absence of such a row, the finite-core bound applies. -/
structure Pair (r t g : ℝ) where
  x : ℝ
  u : ℝ
  b : ℕ
  d : ℕ
  large : 3 ≤ b
  sum : 5 ≤ b+d
  xlo : (b : ℝ)-1 ≤ x
  xhi : x ≤ 1+r
  xout : x ≤ 1+(r-t) ∨ 2*x ≥ b+t
  umin : x > r → u ≤ r
  ulo : (d : ℝ)-1 ≤ u
  small : x > r → u ≤ r → u ≤ 16/11
  extras : Prop
  square : extras → b = 3 → d = 2 → False
  odd : extras → b = 4 → d ≤ 2 → 2*u ≥ x
  core : ¬ extras → x ≥ 2 → 2*u < 1+t → g-2*t ≥ 4/5

private theorem no_three {R r t g : ℝ} (C : Caps R g) (hr : 2*r ≤ g)
    (ht : 2 ≤ t) (D : Pair r t g) : False := by
  have hx0 : D.x ≥ 2 := by
    have hb : (3 : ℝ) ≤ D.b := by exact_mod_cast D.large
    linarith only [D.xlo,hb]
  have hb4 : D.b ≤ 4 := by
    have h : (D.b : ℝ) < 5 := by linarith only [D.xlo,D.xhi,hr,C.total]
    have h' : D.b < 5 := by exact_mod_cast h
    omega
  have hx : 2*D.x ≥ D.b+t := D.xout.resolve_left (by
    linarith only [hx0,hr,C.total,ht])
  have hxr : D.x > r := by
    have hb : (3 : ℝ) ≤ D.b := by exact_mod_cast D.large
    linarith only [hx,hb,hr,C.total,ht]
  have hur := D.umin hxr
  have hu := D.small hxr hur
  have hd2 : D.d ≤ 2 := by
    have h : (D.d : ℝ) < 3 := by linarith only [D.ulo,hu,C.total,ht]
    have h' : D.d < 3 := by exact_mod_cast h
    omega
  have hnone : ¬ D.extras := by
    intro ha
    have h3 : D.b ≠ 3 := by
      intro h
      exact D.square ha h (by have := D.sum; omega)
    have h4 : D.b = 4 := by have := D.large; omega
    have hb : (D.b : ℝ) = 4 := by exact_mod_cast h4
    linarith only [D.odd ha h4 hd2,hb,hx,hu,ht,C.total]
  have hc := D.core hnone hx0 (by linarith only [hu,C.total,ht])
  linarith only [hc,C.total,ht]

/-- a is the actual fixed even exponent, l the number of W shares.
hSix packages the QQ/QE split and the two-column count for r < 2.
hThree describes the projected pair with its remaining arithmetic inputs.
The unbounded case is excluded separately by integer abc. -/
theorem multiple (R s r t g : ℝ) (a l K k : ℕ)
    (C : Caps R g) (hR : 11/5 < R) (hsize : 2*s ≥ 2*R+k)
    (ha : a = 4 ∨ a = 6 ∨ 8 ≤ a) (hl : 2 ≤ l) (hK : l ≤ K)
    (habc : (l : ℝ)-1 ≤ t) (hcharge : 2*r+(a-4 : ℝ)*t ≤ g) (ht : t ≤ r)
    (hSix : a = 6 → l = 2 → r < 2 → r-t < 1/2 →
      5 ≤ K+k ∧ (4*t+s/2 ≤ g ∨ (6*t ≥ s+2 ∧ 4*t+((K : ℝ)-2)/2 ≤ g)))
    (hThree : a = 4 → l = 3 → r-t < 1/2 → Nonempty (Pair r t g)) :
    a = 4 ∧ l = 2 := by
  have ht1 : 1 ≤ t := by
    have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith only [habc,h]
  rcases ha with h4 | h6 | h8
  · have hc : 2*r ≤ g := by simpa [h4] using hcharge
    by_cases h2 : l = 2
    · exact ⟨h4,h2⟩
    have h3 : l = 3 := by
      have h : (l : ℝ) < 4 := by linarith only [C.total,hc,ht,habc]
      have h' : l < 4 := by exact_mod_cast h
      omega
    have ht2 : 2 ≤ t := by
      have hl' : (l : ℝ) = 3 := by exact_mod_cast h3
      linarith only [hl',habc]
    obtain ⟨D⟩ := hThree h4 h3 (by linarith only [ht2,hc,C.total])
    exact False.elim (no_three C hc ht2 D)
  · have hc : 2*r+2*t ≤ g := by norm_num [h6] at hcharge; exact hcharge
    have h2 : l = 2 := by
      have h : (l : ℝ) < 3 := by linarith only [C.total,hc,ht,habc]
      have h' : l < 3 := by exact_mod_cast h
      omega
    obtain ⟨hlo,hpay⟩ := hSix h6 h2 (by linarith only [ht1,hc,C.total])
      (by linarith only [ht1,hc,C.total])
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
    have hsum : (5 : ℝ) ≤ K+k := by exact_mod_cast hlo
    rcases hpay with h | ⟨h1,h2'⟩
    · linarith only [h,C.total,ht1,hR,hsize,hk0]
    · linarith only [hsum,hK2,hsize,h1,h2',C.shifted]
  · have h8' : (8 : ℝ) ≤ a := by exact_mod_cast h8
    have hmul := mul_le_mul_of_nonneg_right h8' (show 0 ≤ t by linarith only [ht1])
    linarith only [hmul,hcharge,ht,ht1,C.total]

/-- K = 4. The last clause makes the additional upstream cost assumption
explicit. The charge 301/240 includes the remaining finite core. -/
theorem capacity (R g s t μ : ℝ) (k : ℕ)
    (C : Caps R g) (hsize : 2*s ≥ 2*R+k)
    (hsupply : s+2+μ ≤ 4*t) (hother : 2*t+301/240 ≤ g)
    (hfirst : g ≤ 3*R-11/2) :
    μ ≤ 1729/1320-k/2 ∧ μ < 3/2 ∧ (1 ≤ k → μ < 1) ∧
    (g ≤ 22/5 → μ ≤ 119/120-k/2 ∧ μ < 1 ∧ (1 ≤ k → μ < 1/2)) := by
  have hk : (0 : ℝ) ≤ k := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [C.doubled,hsize,hsupply,hother]
  · linarith only [C.doubled,hsize,hsupply,hother,hk]
  · intro hk1
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith only [C.doubled,hsize,hsupply,hother,h]
  · intro h22
    have h : 2*g-R ≤ 11/2 := by linarith only [h22,hfirst]
    have hμ : μ ≤ 119/120-k/2 := by linarith only [h,hsize,hsupply,hother]
    refine ⟨hμ,by linarith only [hμ,hk],?_⟩
    intro hk1
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith only [hμ,h1]

end OddPerfect.Supplier

#print axioms OddPerfect.Supplier.caps
#print axioms OddPerfect.Supplier.multiple
#print axioms OddPerfect.Supplier.capacity
