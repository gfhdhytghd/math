import Abundance
import Growth
import Mathlib.Tactic.LinearCombination

/-!
# An integer abundance product cannot have the VV endpoint sizes

This file proves the entire expansion and the limiting contradiction of
e6-abc `4. The six prime coordinates below may be arbitrary integer
sequences with the stated sizes and identities. In particular `C` and `D`
are allowed to vary. Their size zero does not require them to be bounded.
-/

namespace OddPerfect.Abundance

open Filter OddPerfect.Scale

set_option maxHeartbeats 1500000

def f (u : Seq) := u^2 + u + 1
def f5 (u : Seq) := u^4 + u^3 + u^2 + u + 1
def f7 (u : Seq) := u^6 + u^5 + u^4 + u^3 + u^2 + u + 1

/-- `M = C Z Π`, cleared using `f(X) = C Z`. -/
def productRelation (W X Z H p q C M : Seq) : Prop :=
  M * X^2 * Z^2 * W^6 * H^2 * p^2 * q =
    C^2 * f5 Z * f7 W * f H * f p * (q+1)

private lemma one (s : Base) : Upper s 1 0 := by simpa using Upper.const s 1
private lemma two (s : Base) : Upper s 2 0 := by simpa using Upper.const s 2
private lemma three (s : Base) : Upper s 3 0 := by simpa using Upper.const s 3
private lemma four (s : Base) : Upper s 4 0 := by simpa using Upper.const s 4

private def center (X C : Seq) := X^2 + 2*X + 3 + C

/-- The error in (4), after multiplication by W X² H, has exponent ≤ 81.
The denominator cancelled at the end has exponent 748. -/
private theorem initial_error {s : Base} {W X Z H p q C M K : Seq}
    (w : Size s W 30) (x : Size s X 17) (z : Size s Z 34) (h : Size s H 62)
    (hp : Size s p 112) (hq : Size s q 214) (c : Upper s C 0)
    (fX : f X = C*Z) (prod : productRelation W X Z H p q C M)
    (hK : K = M*(W-1) - W*center X C) :
    Upper s (K*X^2*H - W*((C+2)*X*H + (C^2+C+1)*H + X^4)) 81 := by
  let R := C^2 * f5 Z
  let G := (W^7-1) * f p * (q+1)
  let G₀ := W^7 * p^2 * q
  let a := C+2
  let b := C^2+C+1
  let P := center X C
  have ea : Upper s a 0 := (c.add (two s)).weaken (by decide)
  have eb : Upper s b 0 := (((c.pow 2).add c).add (one s)).weaken (by decide)
  have uR : Upper s R 136 :=
    ((c.pow 2).mul (((((z.up.pow 4).add (z.up.pow 3)).add (z.up.pow 2)).add z.up).add (one s))).weaken (by decide)
  have hR : R = Z^2 * (P*X^2 + a*X + b) + C^2*(Z+1) := by
    unfold R P a b center f5
    unfold f at fX
    linear_combination -Z^2*(C*Z + (X^2+X+1) + C)*fX
  have ez : Upper s (R - X^4*Z^2) 119 := by
    rw [show R - X^4*Z^2 = Z^2 * (((2*X+3+C)*X^2 + a*X) + b) + C^2*(Z+1) by
      rw [hR]; unfold P center; ring]
    exact (((z.up.pow 2).mul (((((((two s).mul x.up).add (three s)).add c).mul
      (x.up.pow 2)).add (ea.mul x.up)).add eb)).add ((c.pow 2).mul (z.up.add (one s)))).weaken (by decide)
  have eg : Upper s (G-G₀) 536 := by
    rw [show G-G₀ = W^7*((p+1)*q + f p) - f p*(q+1) by unfold G G₀ f; ring]
    have efp : Upper s (f p) 224 := (((hp.up.pow 2).add hp.up).add (one s)).weaken (by decide)
    exact (((w.up.pow 7).mul (((hp.up.add (one s)).mul hq.up).add efp)).sub
      (efp.mul (hq.up.add (one s)))).weaken (by decide)
  have eh : Upper s (R*f H - Z^2*H*(P*X^2*H + a*X*H + b*H + X^4)) 181 := by
    rw [show R*f H - Z^2*H*(P*X^2*H + a*X*H + b*H + X^4) =
        C^2*(Z+1)*H^2 + (R-X^4*Z^2)*H + R by rw [hR]; unfold f; ring]
    exact (((((c.pow 2).mul (z.up.add (one s))).mul (h.up.pow 2)).add (ez.mul h.up)).add uR).weaken (by decide)
  let den := Z^2*W^6*H*p^2*q
  have lo : Lower s den 748 :=
    (((((z.low.pow 2).mul (w.low.pow 6)).mul h.low).mul (hp.low.pow 2)).mul hq.low).weaken (by decide)
  have uG : Upper s G₀ 648 := (((w.up.pow 7).mul (hp.up.pow 2)).mul hq.up).weaken (by decide)
  have e : Upper s ((K*X^2*H - W*(a*X*H + b*H + X^4))*den) 829 := by
    rw [show (K*X^2*H - W*(a*X*H + b*H + X^4))*den =
      R*f H*(G-G₀) + G₀*(R*f H - Z^2*H*(P*X^2*H + a*X*H + b*H + X^4)) by
        rw [hK]
        unfold R G G₀ den P
        unfold productRelation f7 at prod
        linear_combination (W-1)*prod]
    have efh : Upper s (f H) 124 := (((h.up.pow 2).add h.up).add (one s)).weaken (by decide)
    exact ((((uR.mul efh).mul eg).add (uG.mul eh))).weaken (by decide)
  exact (e.cancel lo).weaken (by decide)

/-- The exact identities of the two integer remainders use no division. -/
private theorem remainders {s : Base} {W X H C M K d L : Seq}
    (w : Size s W 30) (x : Size s X 17) (h : Size s H 62)
    (c : Upper s C 0)
    (hd : d = M-center X C) (hK : K = d*W - M)
    (hL : L = d*K - (C+2)*X - 2*(C+2) - (C^2+C+1))
    (he : Upper s (K*X^2*H - W*((C+2)*X*H + (C^2+C+1)*H + X^4)) 81) :
    Size s d 4 ∧ Upper s (d*W-X^2) 17 ∧ Upper s L 6 ∧
      Upper s ((d*L-(C+2)^2)*(X^2*H)-d*X^6) 89 := by
  let a := C+2
  let b := C^2+C+1
  let Δ := d*W-X^2
  let E := K*X^2*H - W*(a*X*H+b*H+X^4)
  have ea : Upper s a 0 := (c.add (two s)).weaken (by decide)
  have eb : Upper s b 0 := (((c.pow 2).add c).add (one s)).weaken (by decide)
  have eP : Upper s (center X C) 34 :=
    ((((x.up.pow 2).add ((two s).mul x.up)).add (three s)).add c).weaken (by decide)
  have eK : Upper s K 13 := by
    have ek : Upper s (K*(X^2*H)) 109 := by
      rw [show K*(X^2*H) = E+W*(a*X*H+b*H+X^4) by unfold E; ring]
      exact (he.add (w.up.mul ((((ea.mul x.up).mul h.up).add (eb.mul h.up)).add
        (x.up.pow 4)))).weaken (by decide)
    exact (ek.cancel ((x.low.pow 2).mul h.low)).weaken (by decide)
  have du : Upper s d 4 := by
    have dw : Upper s (d*(W-1)) 34 := by
      rw [show d*(W-1) = K + center X C by rw [hK, hd]; ring]
      exact (eK.add eP).weaken (by decide)
    have lo : Lower s (W-1) 30 := w.low.transfer (m := 0) (by
      rw [show W-1-W = 0-1 by ring]
      exact ((Upper.const s 0).sub (one s)).weaken (by decide)) (by decide)
    exact (dw.cancel lo).weaken (by decide)
  have hΔ : Δ = 2*X+3+C+d+K := by
    unfold Δ
    rw [hK, hd]
    unfold center
    ring
  have eΔ : Upper s Δ 17 := by
    rw [hΔ]
    exact ((((((two s).mul x.up).add (three s)).add c).add du).add eK).weaken (by decide)
  have dl : Lower s d 4 :=
    (((x.low.pow 2).transfer (y := d*W) eΔ (by decide)).cancel w.up).weaken (by decide)
  have eF : Upper s (d*K-a*X) 6 := by
    have e0 : Upper s ((d*K-a*X)*(X^2*H)) 102 := by
      rw [show (d*K-a*X)*(X^2*H) = d*E + Δ*a*X*H + d*W*(b*H+X^4) by
        unfold E Δ; ring]
      exact (((du.mul he).add (((eΔ.mul ea).mul x.up).mul h.up)).add
        ((du.mul w.up).mul ((eb.mul h.up).add (x.up.pow 4)))).weaken (by decide)
    exact (e0.cancel ((x.low.pow 2).mul h.low)).weaken (by decide)
  have el : Upper s L 6 := by
    rw [hL]
    exact ((eF.sub ((two s).mul ea)).sub eb).weaken (by decide)
  refine ⟨⟨du,dl⟩, eΔ, el, ?_⟩
  have haux : (d*L-a^2)*(X^2*H) - d*X^6 =
      d^2*E + (d*a*(3+C+d)+a*(d*K-a*X))*X*H + b*d*Δ*H + d*Δ*X^4 := by
    change L = d*K-a*X-2*a-b at hL
    rw [hL]
    unfold E
    have aux : d*W-X^2 = Δ := rfl
    linear_combination (d*a*X*H)*hΔ + (d*b*H + d*X^4 + d*a*X*H)*aux
  rw [haux]
  have e1 := (((du.mul ea).mul (((three s).add c).add du)).add (ea.mul eF)).mul x.up
  exact (((((du.pow 2).mul he).add (e1.mul h.up)).add
    (((eb.mul du).mul eΔ).mul h.up)).add ((du.mul eΔ).mul (x.up.pow 4))).weaken (by decide)

/-- Transfer the square relation for H. The exponent 119 comes from
the loss of 17 in replacing dW by X². -/
private theorem transfer_square {s : Base} {W X H C D d : Seq}
    (w : Size s W 30) (x : Size s X 17) (h : Size s H 62)
    (c : Upper s C 0) (eD : Upper s D 0) (ed : Size s d 4)
    (he : Upper s (d*W-X^2) 17)
    (hF : C*f H = D*f X*W^3) :
    Upper s (D*X^8-C*d^3*H^2) 119 := by
  have h1 : D*X^8-C*d^3*H^2 =
      C*d^3*(H+1) - D*((d*W)^3*(X+1) +
        X^2*(d*W-X^2)*((d*W)^2 + d*W*X^2 + X^4)) := by
    unfold f at hF
    linear_combination -d^3*hF
  rw [h1]
  have ew := ed.up.mul w.up
  have e1 := ((ew.pow 2).add (ew.mul (x.up.pow 2))).add (x.up.pow 4)
  exact (((c.mul (ed.up.pow 3)).mul (h.up.add (one s))).sub (eD.mul
    (((ew.pow 3).mul (x.up.add (one s))).add (((x.up.pow 2).mul he).mul e1)))).weaken (by decide)

/-- After clearing all fractions the two polynomial errors have exponents
at most 3 and 2. Their respective divisors have exponents 4 and 8. -/
private theorem last_errors {s : Base} {X H C D a d L S : Seq}
    (x : Size s X 17) (h : Size s H 62) (eD : Upper s D 0)
    (ea : Upper s a 0) (ed : Size s d 4) (el : Upper s L 6)
    (hS : S = D*L^2-C*d^3)
    (he : Upper s ((d*L-a^2)*(X^2*H)-d*X^6) 89)
    (hf : Upper s (D*X^8-C*d^3*H^2) 119) :
    Upper s (D*(d*L-a^2)^2-C*d^5-D*a^4) 3 ∧ Upper s (4*D*a^4*S) 2 := by
  let U := d*L-a^2
  have eu : Upper s U 10 := ((ed.up.mul el).sub (ea.pow 2)).weaken (by decide)
  have e1 : Upper s (D*U^2-C*d^5) 3 := by
    have e2 : Upper s ((D*U^2-C*d^5)*(X^2*H)^2) 195 := by
      rw [show (D*U^2-C*d^5)*(X^2*H)^2 =
        D*(U*(X^2*H)-d*X^6)*(U*(X^2*H)+d*X^6) +
          d^2*X^4*(D*X^8-C*d^3*H^2) by ring]
      have eplus := (eu.mul ((x.up.pow 2).mul h.up)).add (ed.up.mul (x.up.pow 6))
      exact (((eD.mul he).mul eplus).add
        (((ed.up.pow 2).mul (x.up.pow 4)).mul hf)).weaken (by decide)
    exact (e2.cancel (((x.low.pow 2).mul h.low).pow 2)).weaken (by decide)
  have eS : Upper s S 2 := by
    have e3 : Upper s (S*d^2) 10 := by
      rw [show S*d^2 = D*U^2-C*d^5+D*a^2*(2*d*L-a^2) by rw [hS]; unfold U; ring]
      exact (e1.add ((eD.mul (ea.pow 2)).mul
        ((((two s).mul ed.up).mul el).sub (ea.pow 2)))).weaken (by decide)
    exact (e3.cancel (ed.low.pow 2)).weaken (by decide)
  exact ⟨(e1.sub (eD.mul (ea.pow 4))).weaken (by decide),
    ((((four s).mul eD).mul (ea.pow 4)).mul eS).weaken (by decide)⟩

/-- VV is impossible from the six sizes, the two residual identities
and an integral M = C Z Π. No boundedness assumption on C or D is needed. -/
theorem no_vv {s : Base} {W X Z H p q C D M : Seq}
    (w : Size s W 30) (x : Size s X 17) (z : Size s Z 34) (h : Size s H 62)
    (hp : Size s p 112) (hq : Size s q 214)
    (c : Upper s C 0) (eD : Upper s D 0)
    (hc : ∀ i, 0 < C i) (hD : ∀ i, 0 < D i)
    (fX : f X = C*Z) (fH : f H = D*Z*W^3)
    (prod : productRelation W X Z H p q C M) : False := by
  let d := M-center X C
  let K := d*W-M
  let a := C+2
  let L := d*K - a*X - 2*a - (C^2+C+1)
  let S := D*L^2-C*d^3
  have e := initial_error (K := K) w x z h hp hq c fX prod (by unfold K d; ring)
  obtain ⟨ed, eΔ, el, eu⟩ := remainders (d := d) (L := L) (M := M) w x h c rfl rfl rfl e
  have ef := transfer_square w x h c eD ed eΔ (by rw [fH, fX]; ring)
  have ea : Upper s a 0 := (c.add (two s)).weaken (by decide)
  obtain ⟨e1, e2⟩ := last_errors (S := S) x h eD ea ed el rfl eu ef
  obtain ⟨i, h1, h2⟩ := ((e1.smaller ed.low (by decide)).and
    (e2.smaller (ed.low.pow 2) (by decide))).exists
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply] at h1 h2
  have hd : d i ≠ 0 := by
    intro hi
    rw [hi, abs_zero] at h1
    exact not_lt_of_ge (abs_nonneg _) h1
  have ha : a i ≠ 0 := by
    simp only [a, Pi.add_apply, Pi.ofNat_apply]
    linarith only [hc i]
  exact obstruction (C i) (D i) (a i) (d i) (L i) (S i)
    (hc i).ne' (hD i).ne' ha hd rfl h1 h2

#print axioms no_vv

end OddPerfect.Abundance
