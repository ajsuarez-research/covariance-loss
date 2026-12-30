import CovarianceLoss.GaussianInterval.TriggerTail










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Finset



def tailCoeff (e κ : ℚ) : ℕ → ℚ
  | 0 => 1 / 2
  | 1 => -κ
  | j + 2 => tailCoeff e κ j * (e - j) / ((j + 1) * (j + 2))

 
noncomputable def tailPoly (e κ : ℚ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range N, (tailCoeff e κ j : ℝ) * x ^ j

 
noncomputable def tailPoly₁ (e κ : ℚ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range N, (tailCoeff e κ j : ℝ) * (j * x ^ (j - 1))

 
noncomputable def tailPoly₂ (e κ : ℚ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range N, (tailCoeff e κ j : ℝ) * (j * ((j - 1 : ℕ) * x ^ (j - 1 - 1)))

section Polynomial

variable (e κ : ℚ) (N : ℕ) (x : ℝ)

theorem hasDerivAt_tailPoly : HasDerivAt (tailPoly e κ N) (tailPoly₁ e κ N x) x :=
  HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j x).const_mul _

theorem hasDerivAt_tailPoly₁ : HasDerivAt (tailPoly₁ e κ N) (tailPoly₂ e κ N x) x :=
  HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pow (j - 1) x).const_mul _).const_mul _

theorem tailPoly_zero_right (m : ℕ) : tailPoly e κ (m + 1) 0 = 1 / 2 := by
  rw [tailPoly, sum_range_succ', sum_eq_zero fun j _ => by rw [zero_pow j.succ_ne_zero, mul_zero]]
  simp [tailCoeff]

 
theorem tailPoly_defect (m : ℕ) :
    tailPoly₂ e κ (m + 2) x + x * tailPoly₁ e κ (m + 2) x - e * tailPoly e κ (m + 2) x =
      (((m : ℚ) - e) * tailCoeff e κ m : ℚ) * x ^ m +
        (((m : ℚ) + 1 - e) * tailCoeff e κ (m + 1) : ℚ) * x ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [tailPoly, tailPoly₁, tailPoly₂, sum_range_succ, range_zero, sum_empty, tailCoeff]
    push_cast
    ring
  | succ m ih =>
    have h1 : tailCoeff e κ (m + 2) * (((m : ℚ) + 1) * (m + 2)) = tailCoeff e κ m * (e - m) := by
      rw [tailCoeff, div_mul_cancel₀]
      positivity
    have h2 : ((tailCoeff e κ (m + 2) : ℚ) : ℝ) * (((m : ℝ) + 1) * (m + 2)) =
        (tailCoeff e κ m : ℝ) * (e - m) := by
      exact_mod_cast h1
    have h3 : tailPoly e κ (m + 1 + 2) x =
        tailPoly e κ (m + 2) x + (tailCoeff e κ (m + 2) : ℝ) * x ^ (m + 2) := sum_range_succ _ _
    have h4 : tailPoly₁ e κ (m + 1 + 2) x = tailPoly₁ e κ (m + 2) x +
        (tailCoeff e κ (m + 2) : ℝ) * (((m : ℝ) + 2) * x ^ (m + 1)) := by
      refine (sum_range_succ _ _).trans ?_
      push_cast
      rfl
    have h5 : tailPoly₂ e κ (m + 1 + 2) x = tailPoly₂ e κ (m + 2) x +
        (tailCoeff e κ (m + 2) : ℝ) * (((m : ℝ) + 2) * (((m : ℝ) + 1) * x ^ m)) := by
      refine (sum_range_succ _ _).trans ?_
      have h6 : m + 2 - 1 = m + 1 := rfl
      have h7 : m + 2 - 1 - 1 = m := rfl
      rw [h7, h6]
      push_cast
      rfl
    rw [h3, h4, h5]
    push_cast at ih ⊢
    linear_combination ih + x ^ m * h2

end Polynomial

section Comparison

variable {η : ℝ} {e κ : ℚ} {m : ℕ} {X x : ℝ}



theorem tailPoly_le_mixtureTail (hη : 0 < η) (he : (e : ℝ) = 2 * η)
    (h1 : 0 ≤ ((m : ℚ) - e) * tailCoeff e κ m)
    (h2 : 0 ≤ ((m : ℚ) + 1 - e) * tailCoeff e κ (m + 1)) (hX : tailPoly e κ (m + 2) X ≤ 0)
    (hx : x ∈ Icc 0 X) : tailPoly e κ (m + 2) x ≤ mixtureTail η x := by
  have h := nonpos_of_differential_inequality (e := 2 * η) (X := X)
    (d := fun y => tailPoly e κ (m + 2) y - mixtureTail η y)
    (d₁ := fun y => tailPoly₁ e κ (m + 2) y - -mixtureDensity η y)
    (d₂ := fun y => tailPoly₂ e κ (m + 2) y - - -mixtureSlope η y) (by positivity)
    (ContinuousOn.sub (fun y _ => (hasDerivAt_tailPoly e κ _ y).continuousAt.continuousWithinAt)
      (continuous_mixtureTail hη).continuousOn)
    (fun y hy => (hasDerivAt_tailPoly e κ _ y).fun_sub (hasDerivAt_mixtureTail hη hy.1))
    (fun y hy => (hasDerivAt_tailPoly₁ e κ _ y).fun_sub (hasDerivAt_mixtureDensity hη hy.1).fun_neg)
    (fun y hy => ?_) ?_ ?_ hx
  · linarith
  · have h3 := tailPoly_defect e κ y m
    have h4 : (0 : ℝ) ≤ (((m : ℚ) - e) * tailCoeff e κ m : ℚ) := by exact_mod_cast h1
    have h5 : (0 : ℝ) ≤ (((m : ℚ) + 1 - e) * tailCoeff e κ (m + 1) : ℚ) := by exact_mod_cast h2
    have h6 := mul_nonneg h4 (pow_nonneg hy.1.le m)
    have h7 := mul_nonneg h5 (pow_nonneg hy.1.le (m + 1))
    rw [mixtureSlope_eq hη hy.1]
    rw [he] at h3
    linarith
  · simp only [tailPoly_zero_right, mixtureTail_zero hη, sub_self, le_refl]
  · linarith [mixtureTail_nonneg η X]



theorem mixtureTail_le_tailPoly (hη : 0 < η) (he : (e : ℝ) = 2 * η)
    (h1 : ((m : ℚ) - e) * tailCoeff e κ m ≤ 0)
    (h2 : ((m : ℚ) + 1 - e) * tailCoeff e κ (m + 1) ≤ 0) (hX0 : 0 ≤ X)
    (hX : 1 - stdCDF X ≤ tailPoly e κ (m + 2) X) (hx : x ∈ Icc 0 X) :
    mixtureTail η x ≤ tailPoly e κ (m + 2) x := by
  have h := nonpos_of_differential_inequality (e := 2 * η) (X := X)
    (d := fun y => mixtureTail η y - tailPoly e κ (m + 2) y)
    (d₁ := fun y => -mixtureDensity η y - tailPoly₁ e κ (m + 2) y)
    (d₂ := fun y => - -mixtureSlope η y - tailPoly₂ e κ (m + 2) y) (by positivity)
    ((continuous_mixtureTail hη).continuousOn.sub
      fun y _ => (hasDerivAt_tailPoly e κ _ y).continuousAt.continuousWithinAt)
    (fun y hy => (hasDerivAt_mixtureTail hη hy.1).fun_sub (hasDerivAt_tailPoly e κ _ y))
    (fun y hy => (hasDerivAt_mixtureDensity hη hy.1).fun_neg.fun_sub (hasDerivAt_tailPoly₁ e κ _ y))
    (fun y hy => ?_) ?_ ?_ hx
  · linarith
  · have h3 := tailPoly_defect e κ y m
    have h4 : ((((m : ℚ) - e) * tailCoeff e κ m : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h1
    have h5 : ((((m : ℚ) + 1 - e) * tailCoeff e κ (m + 1) : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h2
    have h6 := mul_nonpos_of_nonpos_of_nonneg h4 (pow_nonneg hy.1.le m)
    have h7 := mul_nonpos_of_nonpos_of_nonneg h5 (pow_nonneg hy.1.le (m + 1))
    rw [mixtureSlope_eq hη hy.1]
    rw [he] at h3
    linarith
  · simp only [tailPoly_zero_right, mixtureTail_zero hη, sub_self, le_refl]
  · linarith [mixtureTail_le hη hX0]

end Comparison

section Evaluation

 
def seriesLoop (e y : ℚ) : ℕ → ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _, s => s
  | n + 1, j, t, u, s => seriesLoop e y n (j + 1) u (t * y * (e - j) / ((j + 1) * (j + 2))) (s + t)

theorem seriesLoop_eq (e κ x : ℚ) (n j : ℕ) (s : ℚ) :
    seriesLoop e (x ^ 2) n j (tailCoeff e κ j * x ^ j) (tailCoeff e κ (j + 1) * x ^ (j + 1)) s =
      s + ∑ i ∈ range n, tailCoeff e κ (j + i) * x ^ (j + i) := by
  induction n generalizing j s with
  | zero => rw [seriesLoop, range_zero, sum_empty, add_zero]
  | succ n ih =>
    have h1 : tailCoeff e κ j * x ^ j * x ^ 2 * (e - j) / ((j + 1) * (j + 2)) =
        tailCoeff e κ (j + 1 + 1) * x ^ (j + 1 + 1) := by
      rw [tailCoeff]
      ring
    rw [seriesLoop, h1, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring

 
def tailValue (e κ : ℚ) (N : ℕ) (x : ℚ) : ℚ := seriesLoop e (x ^ 2) N 0 (1 / 2) (-κ * x) 0

theorem cast_tailValue (e κ : ℚ) (N : ℕ) (x : ℚ) :
    (tailValue e κ N x : ℝ) = tailPoly e κ N x := by
  have h := seriesLoop_eq e κ x N 0 0
  simp only [tailCoeff, pow_zero, mul_one, zero_add, pow_one] at h
  rw [tailValue, h, tailPoly]
  push_cast
  rfl

end Evaluation

end CovarianceLoss.GaussianInterval
