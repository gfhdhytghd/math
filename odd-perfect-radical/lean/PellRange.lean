import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The determinant obstruction for an entire interval of Pell indices.
The integer program provides the three rows. Its computation and the
analytic bounds giving a short vector are separate from this proof. -/
namespace OddPerfect.PellRange

structure Row where
  x : ℤ
  y : ℤ
  z : ℤ

def D (a b c : Row) : ℤ :=
  a.x*b.y*c.z + a.y*b.z*c.x + a.z*b.x*c.y +
  a.x*b.z*(-c.y) + a.y*b.x*(-c.z) + a.z*b.y*(-c.x)

def Rel (M A B : ℤ) (a : Row) : Prop := M ∣ A*a.x+B*a.y+a.z
def Short (S : ℤ) (a : Row) : Prop := |a.x| < S ∧ |a.y| < S ∧ |a.z| < S

theorem divides {M A B : ℤ} {a b c : Row}
    (ha : Rel M A B a) (hb : Rel M A B b) (hc : Rel M A B c) : M ∣ D a b c := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  refine ⟨(b.x*c.y-b.y*c.x)*u+(c.x*a.y-c.y*a.x)*v+(a.x*b.y-a.y*b.x)*w, ?_⟩
  unfold D
  linear_combination (b.x*c.y-b.y*c.x)*hu+(c.x*a.y-c.y*a.x)*hv+(a.x*b.y-a.y*b.x)*hw

theorem term {H S a b c : ℤ} (ha : |a| < H) (hb : |b| < S) (hc : |c| < S) :
    |a*b*c| < H*S*S := by
  rw [abs_mul, abs_mul]
  have hp := lt_of_le_of_lt (abs_nonneg a) ha
  have hq := lt_of_le_of_lt (abs_nonneg b) hb
  gcongr

theorem estimate {H S : ℤ} {a b c : Row}
    (ha : Short H a) (hb : Short S b) (hc : Short S c) :
    |D a b c| < 6*H*S*S := by
  obtain ⟨ax,ay,az⟩ := ha
  obtain ⟨bx,by',bz⟩ := hb
  obtain ⟨cx,cy,cz⟩ := hc
  unfold D
  have h : ∀ x y : ℤ, |x+y| ≤ |x|+|y| := fun x y => abs_add_le x y
  refine lt_of_le_of_lt (h _ _) ?_
  refine lt_of_le_of_lt (add_le_add_left (h _ _) _) ?_
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_left (h _ _) _) _) ?_
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_left (add_le_add_left (h _ _) _) _) _) ?_
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_left (h _ _) _) _) _) _) ?_
  linarith only [term ax by' cz, term ay bz cx, term az bx cy,
    term ax bz (show |-c.y| < S by simpa using cy),
    term ay bx (show |-c.z| < S by simpa using cz),
    term az by' (show |-c.x| < S by simpa using cx)]

theorem vanish {M A B H S : ℤ} {a b c : Row}
    (ha : Rel M A B a) (hb : Rel M A B b) (hc : Rel M A B c)
    (sa : Short H a) (sb : Short S b) (sc : Short S c)
    (hs : 6*H*S*S ≤ M) : D a b c = 0 := by
  by_contra hn
  exact not_le_of_gt ((estimate sa sb sc).trans_le hs) (Int.le_of_dvd
    (abs_pos.mpr hn) (by simpa only [dvd_abs] using divides ha hb hc))

theorem obstruction {M A B H S : ℤ} {r a b c : Row}
    (hr : Rel M A B r) (ha : Rel M A B a) (hb : Rel M A B b) (hc : Rel M A B c)
    (sr : Short H r) (sa : Short S a) (sb : Short S b) (sc : Short S c)
    (hs : 6*H*S*S ≤ M) (hd : D a b c ≠ 0) : r.x = 0 := by
  have h₁ := vanish hr hb hc sr sb sc hs
  have h₂ := vanish hr hc ha sr sc sa hs
  have h₃ := vanish hr ha hb sr sa sb hs
  apply (mul_eq_zero.mp (show r.x*D a b c = 0 from ?_)).resolve_right hd
  unfold D at *
  linear_combination a.x*h₁ + b.x*h₂ + c.x*h₃

theorem pell_error (p w t J R r x : ℤ)
    (hw : w = 2*(t*p+r)+x) (hp : J*p = R^2+R+1) :
    J*w-2*t*R^2 = 2*t*(R+1)+2*J*r+J*x := by
  linear_combination J*hw + 2*t*hp

theorem graph_value (g J t R n m F d w : ℤ) (hn : g*n=J)
    (hm : g*m=t*R^2) (hf : F=2*w*d) :
    g*(n*F-4*m*d) = 2*d*(J*w-2*t*R^2) := by
  linear_combination F*hn - 4*d*hm + J*hf

theorem two_squares (r t J s p x C w u : ℤ)
    (hp : J*p = r^2+r+1) (hs : s = t*p+r) (hc : C*s = x^2+x+1)
    (hw : w = 2*s+x) (hu : u^2 = 2*w-1) :
    (2*t*r+t+J)^2 = 4*t*J*s+J^2+2*t*J-3*t^2 ∧
    t*J*u^2-(2*t*r+t+J)^2 = 2*t*J*x+3*t^2-3*t*J-J^2 ∧
    C*u^2 = 4*x^2+(2*C+4)*x+4-C := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -4*t*J*hs - 4*t^2*hp
  · linear_combination t*J*hu + 2*t*J*hw + 4*t*J*hs + 4*t^2*hp
  · linear_combination C*hu + 2*C*hw + 4*hc

#print axioms two_squares
#print axioms divides
#print axioms term
#print axioms estimate
#print axioms vanish
#print axioms obstruction
#print axioms pell_error
#print axioms graph_value
end OddPerfect.PellRange
