import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
















namespace CovarianceLoss.UniformPredictive

open Finset

 
def roundDown (i m : ℕ) : ℕ := m / 2 ^ i * 2 ^ i

theorem roundDown_zero (m : ℕ) : roundDown 0 m = m := by simp [roundDown]

theorem roundDown_le (i m : ℕ) : roundDown i m ≤ m := Nat.div_mul_le_self m (2 ^ i)

theorem lt_succ_mul (i m : ℕ) : m < (m / 2 ^ i + 1) * 2 ^ i := by
  rw [mul_comm]
  exact Nat.lt_mul_div_succ m (by positivity)

 
theorem roundDown_succ_cases (i m : ℕ) : roundDown (i + 1) m = roundDown i m ∨
    ∃ l, l < m / 2 ^ i ∧ roundDown (i + 1) m = l * 2 ^ i ∧ roundDown i m = (l + 1) * 2 ^ i := by
  have h1 : m / 2 ^ (i + 1) = m / 2 ^ i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have h2 : roundDown (i + 1) m = m / 2 ^ i / 2 * 2 * 2 ^ i := by
    rw [roundDown, h1, pow_succ]
    ring
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h3 | h3
  · left
    rw [h2, roundDown]
    congr 1
    omega
  · right
    refine ⟨m / 2 ^ i / 2 * 2, by omega, h2, ?_⟩
    rw [roundDown]
    congr 1
    omega

variable (T : Finset ℕ) (h q : ℕ → ℕ → ℝ)

 
def levelSum (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑ k ∈ T, w k * (h k m - q k m)

theorem levelSum_sub (w v : ℕ → ℝ) (m : ℕ) :
    levelSum T h q (fun k => w k - v k) m = levelSum T h q w m - levelSum T h q v m := by
  simp only [levelSum]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

variable {T h q}

 
theorem abs_levelSum_sub_le (hh : ∀ k, Monotone (h k)) (hq : ∀ k, Monotone (q k)) {v : ℕ → ℝ}
    (hv : ∀ k ∈ T, 0 ≤ v k) {a b m m' : ℕ} (ha : a ≤ m) (hm : m ≤ m') (hb : m' ≤ b) :
    |levelSum T h q v m' - levelSum T h q v m| ≤
      |levelSum T h q v b - levelSum T h q v a| + ∑ k ∈ T, v k * (q k b - q k a) := by
  have e1 (x y : ℕ) : levelSum T h q v y - levelSum T h q v x =
      ∑ k ∈ T, v k * (h k y - h k x) - ∑ k ∈ T, v k * (q k y - q k x) := by
    simp only [levelSum]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h1 : 0 ≤ ∑ k ∈ T, v k * (h k m' - h k m) :=
    sum_nonneg fun k hk => mul_nonneg (hv k hk) (sub_nonneg.2 (hh k hm))
  have h2 : 0 ≤ ∑ k ∈ T, v k * (q k m' - q k m) :=
    sum_nonneg fun k hk => mul_nonneg (hv k hk) (sub_nonneg.2 (hq k hm))
  have h3 : ∑ k ∈ T, v k * (h k m' - h k m) ≤ ∑ k ∈ T, v k * (h k b - h k a) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by linarith [hh k ha, hh k hb]) (hv k hk)
  have h4 : ∑ k ∈ T, v k * (q k m' - q k m) ≤ ∑ k ∈ T, v k * (q k b - q k a) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by linarith [hq k ha, hq k hb]) (hv k hk)
  have h5 := e1 a b
  have h6 := le_abs_self (levelSum T h q v b - levelSum T h q v a)
  have h7 := abs_nonneg (levelSum T h q v b - levelSum T h q v a)
  rw [e1 m m', abs_le]
  constructor <;> linarith

 
def cellTerm (T : Finset ℕ) (h q : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (i l : ℕ) : ℝ :=
  |levelSum T h q v ((l + 1) * 2 ^ i) - levelSum T h q v (l * 2 ^ i)| +
    ∑ k ∈ T, v k * (q k ((l + 1) * 2 ^ i) - q k (l * 2 ^ i))

 
theorem abs_levelSum_sub_roundDown_le (hh : ∀ k, Monotone (h k)) (hq : ∀ k, Monotone (q k))
    {w : ℕ → ℕ → ℝ} (hw : ∀ i, ∀ k ∈ T, w i k ≤ w (i + 1) k) (m J : ℕ) :
    |levelSum T h q (w J) m - levelSum T h q (w J) (roundDown J m)| ≤ ∑ i ∈ range J,
      (|levelSum T h q (w i) (roundDown i m) - levelSum T h q (w i) (roundDown (i + 1) m)| +
        cellTerm T h q (fun k => w (i + 1) k - w i k) (i + 1) (m / 2 ^ (i + 1))) := by
  induction J with
  | zero => simp [roundDown_zero]
  | succ J ih =>
    rw [sum_range_succ]
    have h1 := abs_levelSum_sub_le (T := T) hh hq (v := fun k => w (J + 1) k - w J k)
      (fun k hk => sub_nonneg.2 (hw J k hk)) (a := roundDown (J + 1) m)
      (b := (m / 2 ^ (J + 1) + 1) * 2 ^ (J + 1)) le_rfl (roundDown_le (J + 1) m)
      (lt_succ_mul (J + 1) m).le
    have h2 : levelSum T h q (w (J + 1)) m - levelSum T h q (w (J + 1)) (roundDown (J + 1) m) =
        (levelSum T h q (w J) m - levelSum T h q (w J) (roundDown J m)) +
          (levelSum T h q (w J) (roundDown J m) - levelSum T h q (w J) (roundDown (J + 1) m)) +
            (levelSum T h q (fun k => w (J + 1) k - w J k) m -
              levelSum T h q (fun k => w (J + 1) k - w J k) (roundDown (J + 1) m)) := by
      rw [levelSum_sub, levelSum_sub]
      ring
    rw [h2]
    refine (abs_add_three _ _ _).trans ?_
    rw [← add_assoc]
    exact add_le_add (add_le_add ih le_rfl) h1

 
theorem abs_levelSum_succ_sub_le (hh : ∀ k, Monotone (h k)) (hq : ∀ k, Monotone (q k))
    {w : ℕ → ℕ → ℝ} (hw : ∀ i, ∀ k ∈ T, w i k ≤ w (i + 1) k) (m J : ℕ) :
    |levelSum T h q (w J) (m + 1) - levelSum T h q (w J) m| ≤
      |levelSum T h q (w 0) (m + 1) - levelSum T h q (w 0) m| + ∑ i ∈ range J,
        cellTerm T h q (fun k => w (i + 1) k - w i k) (i + 1) (m / 2 ^ (i + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have h1 := abs_levelSum_sub_le (T := T) hh hq (v := fun k => w (J + 1) k - w J k)
      (fun k hk => sub_nonneg.2 (hw J k hk)) (a := roundDown (J + 1) m)
      (b := (m / 2 ^ (J + 1) + 1) * 2 ^ (J + 1)) (roundDown_le (J + 1) m) m.le_succ
      (lt_succ_mul (J + 1) m)
    have h2 : levelSum T h q (w (J + 1)) (m + 1) - levelSum T h q (w (J + 1)) m =
        (levelSum T h q (w J) (m + 1) - levelSum T h q (w J) m) +
          (levelSum T h q (fun k => w (J + 1) k - w J k) (m + 1) -
            levelSum T h q (fun k => w (J + 1) k - w J k) m) := by
      rw [levelSum_sub, levelSum_sub]
      ring
    rw [h2, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ih h1)

end CovarianceLoss.UniformPredictive
