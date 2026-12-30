import Mathlib.Analysis.SpecialFunctions.Integrals.Basic









namespace CovarianceLoss.Intervention.RatPoly

open MeasureTheory Finset

 
def evalRat (z : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: p => a + z * evalRat z p

 
noncomputable def evalReal (z : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: p => a + z * evalReal z p

 
def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

 
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

 
def anti (c : ℕ) : ℕ → List ℚ → List ℚ
  | _, [] => []
  | i, a :: p => a / ((2 * i + c : ℕ) : ℚ) :: anti c (i + 1) p

theorem cast_evalRat (z : ℚ) (p : List ℚ) : ((evalRat z p : ℚ) : ℝ) = evalReal z p := by
  induction p with
  | nil => simp [evalRat, evalReal]
  | cons a p ih => simp [evalRat, evalReal, ih]

theorem evalReal_add (z : ℝ) (p q : List ℚ) :
    evalReal z (add p q) = evalReal z p + evalReal z q := by
  induction p generalizing q with
  | nil => simp [add, evalReal]
  | cons a p ih =>
    cases q with
    | nil => simp [add, evalReal]
    | cons b q =>
      simp only [add, evalReal, ih, Rat.cast_add]
      ring

theorem evalReal_map_mul (z : ℝ) (a : ℚ) (q : List ℚ) :
    evalReal z (q.map (a * ·)) = a * evalReal z q := by
  induction q with
  | nil => simp [evalReal]
  | cons b q ih =>
    simp only [List.map_cons, evalReal, ih, Rat.cast_mul]
    ring

theorem evalReal_mul (z : ℝ) (p q : List ℚ) :
    evalReal z (mul p q) = evalReal z p * evalReal z q := by
  induction p with
  | nil => simp [mul, evalReal]
  | cons a p ih =>
    simp only [mul, evalReal, evalReal_add, evalReal_map_mul, ih, Rat.cast_zero]
    ring

theorem evalReal_range (z : ℝ) (f : ℕ → ℚ) (n : ℕ) :
    evalReal z ((List.range n).map f) = ∑ i ∈ range n, (f i : ℝ) * z ^ i := by
  induction n generalizing f with
  | zero => simp [evalReal]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalReal, ih, sum_range_succ', mul_sum,
      add_comm]
    simp only [Function.comp_apply, pow_zero, mul_one, Nat.succ_eq_add_one]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    ring

theorem continuous_evalReal (p : List ℚ) : Continuous fun z => evalReal z p := by
  induction p with
  | nil => simpa only [evalReal] using continuous_const
  | cons a p ih =>
    have h : Continuous fun z : ℝ => (a : ℝ) + z * evalReal z p := by fun_prop
    exact h

 
theorem integral_evalReal (c : ℕ) (x : ℝ) (p : List ℚ) (i : ℕ) :
    ∫ y in (0 : ℝ)..x, y ^ (2 * i + c) * evalReal (y ^ 2) p =
      x ^ (2 * i + c + 1) * evalReal (x ^ 2) (anti (c + 1) i p) := by
  induction p generalizing i with
  | nil => simp [evalReal, anti]
  | cons a p ih =>
    have h1 : (fun y : ℝ => y ^ (2 * i + c) * evalReal (y ^ 2) (a :: p)) = fun y =>
        a * y ^ (2 * i + c) + y ^ (2 * (i + 1) + c) * evalReal (y ^ 2) p := by
      funext y
      rw [evalReal]
      ring
    have h2 : Continuous fun y : ℝ => y ^ (2 * (i + 1) + c) * evalReal (y ^ 2) p :=
      (continuous_pow _).mul ((continuous_evalReal p).comp (continuous_pow 2))
    have h3 : Continuous fun y : ℝ => (a : ℝ) * y ^ (2 * i + c) := by fun_prop
    rw [h1, intervalIntegral.integral_add (h3.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, ih, anti, evalReal]
    push_cast
    have h4 : (2 * (i : ℝ) + (c + 1)) ≠ 0 := by positivity
    field_simp
    ring

end CovarianceLoss.Intervention.RatPoly
