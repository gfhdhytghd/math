import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
Logarithmic sizes for integer sequences. With `s.logBase i = log (W i) / 30`,
`Upper s x n` means `|x| ≤ W^(n/30+o(1))`. All operations are eventual.
-/

namespace OddPerfect.Scale

open Filter

abbrev Seq := ℕ → ℤ

structure Base where
  logBase : ℕ → ℝ
  grows : Tendsto logBase atTop atTop

def Upper (s : Base) (x : Seq) (n : ℤ) : Prop :=
  ∀ e : ℝ, n < e → ∀ᶠ i in atTop, |(x i : ℝ)| ≤ Real.exp (e * s.logBase i)

def Lower (s : Base) (x : Seq) (n : ℤ) : Prop :=
  ∀ e : ℝ, e < n → ∀ᶠ i in atTop, Real.exp (e * s.logBase i) ≤ |(x i : ℝ)|

structure Size (s : Base) (x : Seq) (n : ℤ) : Prop where
  up : Upper s x n
  low : Lower s x n

variable {s : Base} {x y : Seq} {n m : ℤ}

theorem Upper.weaken (h : Upper s x n) (h' : n ≤ m) : Upper s x m := by
  exact fun e he => h e (lt_of_le_of_lt (by exact_mod_cast h') he)

theorem Lower.weaken (h : Lower s x n) (h' : m ≤ n) : Lower s x m := by
  exact fun e he => h e (lt_of_lt_of_le he (by exact_mod_cast h'))

theorem Upper.const (s : Base) (k : ℕ) : Upper s (k : Seq) 0 := by
  intro e he
  simp only [Int.cast_zero] at he
  filter_upwards [tendsto_atTop.1 s.grows (k / e)] with i hi
  simp only [Pi.natCast_apply, Int.cast_natCast, Nat.abs_cast]
  have h := (div_le_iff₀ he).mp hi
  linarith only [h, Real.add_one_le_exp (e*s.logBase i)]

theorem Upper.mul (hx : Upper s x n) (hy : Upper s y m) : Upper s (x*y) (n+m) := by
  intro e he
  rw [Int.cast_add] at he
  obtain ⟨r, hr, hr'⟩ := exists_between (show (n : ℝ) < e-m by linarith)
  filter_upwards [hx r hr, hy (e-r) (by linarith)] with i hi hj
  rw [Pi.mul_apply, Int.cast_mul, abs_mul]
  refine (mul_le_mul hi hj (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Lower.mul (hx : Lower s x n) (hy : Lower s y m) : Lower s (x*y) (n+m) := by
  intro e he
  rw [Int.cast_add] at he
  obtain ⟨r, hr, hr'⟩ := exists_between (show e-m < (n : ℝ) by linarith)
  filter_upwards [hx r hr', hy (e-r) (by linarith)] with i hi hj
  rw [Pi.mul_apply, Int.cast_mul, abs_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul hi hj (Real.exp_pos _).le (abs_nonneg _))
  rw [← Real.exp_add]
  congr 1
  ring

theorem Upper.cancel (h : Upper s (x*y) n) (hy : Lower s y m) :
    Upper s x (n-m) := by
  intro e he
  rw [Int.cast_sub] at he
  obtain ⟨r, hr, hr'⟩ := exists_between (show (n : ℝ) - e < m by linarith)
  filter_upwards [h (e+r) (by linarith), hy r hr'] with i hi hj
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add] at hi
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans hi) (Real.exp_pos _)

theorem Lower.cancel (h : Lower s (x*y) n) (hy : Upper s y m) :
    Lower s x (n-m) := by
  intro e he
  rw [Int.cast_sub] at he
  obtain ⟨r, hr, hr'⟩ := exists_between (show (m : ℝ) < n-e by linarith)
  filter_upwards [h (e+r) (by linarith), hy r hr] with i hi hj
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add] at hi
  exact le_of_mul_le_mul_right
    (hi.trans (mul_le_mul_of_nonneg_left hj (abs_nonneg _))) (Real.exp_pos _)

theorem Upper.pow (hx : Upper s x n) (k : ℕ) : Upper s (x^k) (n*k) := by
  induction k with
  | zero => simpa using Upper.const s 1
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hx

theorem Lower.pow (hx : Lower s x n) (k : ℕ) : Lower s (x^k) (n*k) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero]
    intro e he
    rw [Int.cast_zero] at he
    filter_upwards [tendsto_atTop.1 s.grows 1] with i hi
    simpa only [Pi.one_apply, Int.cast_one, abs_one] using
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos he (show 0 < s.logBase i by linarith))).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hx

private lemma double_exp (s : Base) {r t : ℝ} (h : r < t) :
    ∀ᶠ i in atTop, Real.exp (r*s.logBase i) + Real.exp (r*s.logBase i) ≤
      Real.exp (t*s.logBase i) := by
  filter_upwards [tendsto_atTop.1 s.grows (1/(t-r))] with i hi
  have hh : (2 : ℝ) ≤ Real.exp ((t-r)*s.logBase i) := by
    have h' := (div_le_iff₀ (sub_pos.mpr h)).mp hi
    linarith only [h', Real.add_one_le_exp ((t-r)*s.logBase i)]
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Upper.add (hx : Upper s x n) (hy : Upper s y m) : Upper s (x+y) (max n m) := by
  intro e he
  obtain ⟨r, hr, hr'⟩ := exists_between he
  rw [Int.cast_max] at hr
  filter_upwards [hx r (max_lt_iff.mp hr).1, hy r (max_lt_iff.mp hr).2, double_exp s hr']
    with i hi hj hd
  rw [Pi.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add hi hj).trans hd)

theorem Upper.sub (hx : Upper s x n) (hy : Upper s y m) : Upper s (x-y) (max n m) := by
  intro e he
  obtain ⟨r, hr, hr'⟩ := exists_between he
  rw [Int.cast_max] at hr
  filter_upwards [hx r (max_lt_iff.mp hr).1, hy r (max_lt_iff.mp hr).2, double_exp s hr']
    with i hi hj hd
  rw [Pi.sub_apply, Int.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add hi hj).trans hd)

theorem Lower.transfer (hx : Lower s x n) (h : Upper s (y-x) m) (hm : m < n) :
    Lower s y n := by
  intro e he
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt he hmn)
  obtain ⟨t, ht, ht'⟩ := exists_between hr'
  filter_upwards [hx t ht', h r (max_lt_iff.mp hr).2, double_exp s ht,
    tendsto_atTop.1 s.grows 0] with i hi hj hd hp
  rw [Pi.sub_apply, Int.cast_sub] at hj
  have hu : |(x i : ℝ)| ≤ |(y i : ℝ)| + |(y i : ℝ) - (x i : ℝ)| := by
    simpa only [sub_sub_cancel] using abs_sub (y i : ℝ) ((y i : ℝ) - (x i : ℝ))
  refine le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (max_lt_iff.mp hr).1.le hp)) ?_
  linarith only [hi, hj, hd, hu]

theorem Upper.smaller (hx : Upper s x n) (hy : Lower s y m) (hm : n < m) :
    ∀ᶠ i in atTop, |x i| < |y i| := by
  have hnm : (n : ℝ) < m := by exact_mod_cast hm
  obtain ⟨r, hr, hr'⟩ := exists_between hnm
  obtain ⟨t, ht, ht'⟩ := exists_between hr'
  filter_upwards [hx r hr, hy t ht', tendsto_atTop.1 s.grows 1] with i hi hj hp
  have h := hi.trans_lt ((Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right ht (show 0 < s.logBase i by linarith))).trans_le hj)
  exact_mod_cast h

end OddPerfect.Scale
