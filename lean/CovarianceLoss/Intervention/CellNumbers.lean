import CovarianceLoss.Intervention.CellSums










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset RatPoly

 

 
def massEntry (l r : ℤ) : ℚ := oddEntry tableOne r - oddEntry tableOne l

 
def sinEntry (l r : ℤ) : ℚ := evenEntry tableSin r - evenEntry tableSin l

 
def cosEntry (l r : ℤ) : ℚ := oddEntry tableCos r - oddEntry tableCos l

 
def shiftEntry (l r : ℤ) : ℚ :=
  877582561890 / 10 ^ 12 * sinEntry (l - 4) (r - 4) +
    479425538604 / 10 ^ 12 * cosEntry (l - 4) (r - 4)

 
def cellOk (l r : ℤ) : Bool :=
  decide (l < r ∧ l.natAbs ≤ 48 ∧ r.natAbs ≤ 48 ∧ (l - 4).natAbs ≤ 48 ∧ (r - 4).natAbs ≤ 48 ∧
    1 / 10 ^ 10 ≤ massEntry l r ∧ 0 ≤ massEntry (l - 4) (r - 4) ∧
    massEntry (l - 4) (r - 4) ≤ 18 * massEntry l r ∧ |shiftEntry l r| ≤ 19 * massEntry l r ∧
    |sinEntry (l - 4) (r - 4)| ≤ 1 ∧ |cosEntry (l - 4) (r - 4)| ≤ 1)

 
def sumTo (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem cast_sumTo (f : ℕ → ℚ) (n : ℕ) : ((sumTo f n : ℚ) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Rat.cast_add, ih, sum_range_succ]

 
def leftEnd (u i : ℕ) : ℤ := -40 + i * u

 
def driftEntry (u i : ℕ) : ℚ :=
  sinEntry (leftEnd u i) (leftEnd u i + u) / massEntry (leftEnd u i) (leftEnd u i + u) *
    massEntry (leftEnd u i - 4) (leftEnd u i + u - 4) - shiftEntry (leftEnd u i) (leftEnd u i + u)

 
def squareEntry (u i : ℕ) : ℚ :=
  (sinEntry (leftEnd u i) (leftEnd u i + u) / massEntry (leftEnd u i) (leftEnd u i + u)) ^ 2 *
    massEntry (leftEnd u i - 4) (leftEnd u i + u - 4)

 
def crossEntry (u i : ℕ) : ℚ :=
  sinEntry (leftEnd u i) (leftEnd u i + u) / massEntry (leftEnd u i) (leftEnd u i + u) *
    shiftEntry (leftEnd u i) (leftEnd u i + u)

 
def levelOk (u N : ℕ) (b g x : ℚ) : Bool :=
  ((List.range N).all fun i => cellOk (leftEnd u i) (leftEnd u i + u)) &&
    decide (|sumTo (driftEntry u) N - b| ≤ 1 / 10 ^ 11 ∧
      |sumTo (squareEntry u) N - g| ≤ 1 / 10 ^ 11 ∧ |sumTo (crossEntry u) N - x| ≤ 1 / 10 ^ 11)

set_option maxRecDepth 100000 in
theorem levelOk_zero :
    levelOk 8 11 (-0.052626537889) 1.049126452571 1.053881490697 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem levelOk_one :
    levelOk 4 22 (-0.013714201710) 1.131444506302 1.132845261873 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem levelOk_two :
    levelOk 2 44 (-0.003463108149) 1.153969935724 1.154336025972 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem levelOk_three :
    levelOk 1 88 (-0.000867924664) 1.159735290051 1.159827858517 = true := by
  decide +kernel

 

 
theorem cell_errors {κ M S P T m s p t η : ℝ} (hκS : κ * M = S) (hκ : |κ| ≤ 1)
    (hm : |M - m| ≤ η) (hs : |S - s| ≤ η) (hp : |P - p| ≤ η) (ht : |T - t| ≤ η) (hη : 0 < η)
    (hm0 : 2 * η ≤ m) (hp0 : 0 ≤ p) (hpm : p ≤ 18 * m) (htm : |t| ≤ 19 * m) :
    |κ * P - T - (s / m * p - t)| ≤ 110 * η ∧ |κ ^ 2 * P - (s / m) ^ 2 * p| ≤ 110 * η ∧
      |κ * T - s / m * t| ≤ 110 * η := by
  have hm1 : 0 < m := by linarith
  set d := κ - s / m with hd
  have hdm : |d| * m ≤ 2 * η := by
    have h1 : d * m = κ * (m - M) + (S - s) := by
      rw [hd, sub_mul, div_mul_cancel₀ _ hm1.ne', ← hκS]
      ring
    rw [← abs_of_pos hm1, ← abs_mul, h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm m M]
    have h2 := mul_le_mul hκ hm (abs_nonneg _) zero_le_one
    linarith
  have hd1 : |d| ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hdp : |d| * p ≤ 36 * η := by
    have := mul_le_mul_of_nonneg_left hpm (abs_nonneg d)
    linarith
  have hdt : |d| * |t| ≤ 38 * η := by
    have := mul_le_mul_of_nonneg_left htm (abs_nonneg d)
    linarith
  have hsm : s / m = κ - d := by rw [hd]; ring
  have hκP : |κ * (P - p)| ≤ η := by
    rw [abs_mul]
    have := mul_le_mul hκ hp (abs_nonneg _) zero_le_one
    linarith
  have hκT : |κ * (T - t)| ≤ η := by
    rw [abs_mul]
    have := mul_le_mul hκ ht (abs_nonneg _) zero_le_one
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : κ * P - T - (s / m * p - t) = κ * (P - p) + d * p - (T - t) := by
      rw [hsm]
      ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    have h2 := abs_add_le (κ * (P - p)) (d * p)
    rw [abs_mul d p, abs_of_nonneg hp0] at h2
    linarith
  · have h1 : κ ^ 2 * P - (s / m) ^ 2 * p = κ * (κ * (P - p)) + (2 * κ - d) * (d * p) := by
      rw [hsm]
      ring
    have h2 : |2 * κ - d| ≤ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul κ, abs_mul (2 * κ - d), abs_mul d p, abs_of_nonneg hp0]
    have h3 := mul_le_mul hκ hκP (abs_nonneg _) zero_le_one
    have h4 := mul_le_mul h2 hdp (by positivity) zero_le_three
    linarith
  · have h1 : κ * T - s / m * t = κ * (T - t) + d * t := by
      rw [hsm]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul d t]
    linarith

 
theorem abs_cos_half_sub_le : |Real.cos (1 / 2) - 877582561890 / 10 ^ 12| ≤ 1 / 10 ^ 12 := by
  have h1 := Real.sum_lt_cos (x := 1 / 2) (by norm_num) (n := 6) (by decide) (by norm_num)
  have h2 := Real.cos_lt_sum (x := 1 / 2) (by norm_num) (n := 7) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [abs_le]
  constructor <;> norm_num <;> linarith

theorem abs_sin_half_sub_le : |Real.sin (1 / 2) - 479425538604 / 10 ^ 12| ≤ 1 / 10 ^ 12 := by
  have h1 := Real.sum_lt_sin_of_pos (x := 1 / 2) (by norm_num) (n := 6) (by decide) (by norm_num)
  have h2 := Real.sin_lt_sum_of_pos (x := 1 / 2) (by norm_num) (n := 7) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [abs_le]
  constructor <;> norm_num <;> linarith

 
theorem normalConst_bounds : 0.39894228 < normalConst ∧ normalConst < 0.398942281 := by
  have h0 := normalConst_pos
  have h1 : normalConst ^ 2 * (2 * Real.pi) = 1 := by
    rw [normalConst, inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  have h2 := Real.pi_gt_d20
  have h3 := Real.pi_lt_d20
  constructor
  · by_contra h
    push Not at h
    have h4 : normalConst ^ 2 ≤ 0.39894228 ^ 2 := pow_le_pow_left₀ h0.le h 2
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * Real.pi)
    norm_num at h5 h3
    linarith
  · by_contra h
    push Not at h
    have h4 : 0.398942281 ^ 2 ≤ normalConst ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * Real.pi)
    norm_num at h5 h2
    linarith

end CovarianceLoss.Intervention
