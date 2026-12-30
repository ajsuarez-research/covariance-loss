import CovarianceLoss.GaussianInterval.ExitLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ}



noncomputable def exitTest (Q : HarmonicRule E a) (g : E → ℝ) (θ z : ℝ) (n : ℕ) :
    ∀ k, History (Fin n → E) E k → ℝ
  | 0, _ => Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)
  | k + 1, w => (repeats E n k).indicator (fun w =>
      Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + ((n + (k + 1) : ℕ) : ℝ))))) *
        Real.sin (θ * (√n * (Q.predictiveMean g (n + (k + 1)) (Fin.append w.1 w.2) -
          Q.predictiveMean g n w.1) + z))) w

theorem measurable_exitTest [MeasurableEq E] (Q : HarmonicRule E a) {g : E → ℝ}
    (hg : Measurable g) (θ z : ℝ) (n : ℕ) : ∀ k, Measurable (Q.exitTest g θ z n k)
  | 0 => measurable_const
  | k + 1 => by
    have h1 : Measurable fun w : History (Fin n → E) E (k + 1) =>
        Q.predictiveMean g (n + (k + 1)) (Fin.append w.1 w.2) :=
      (Q.measurable_predictiveMean hg _).comp (measurable_fin_append n (k + 1))
    have h2 : Measurable fun w : History (Fin n → E) E (k + 1) => Q.predictiveMean g n w.1 :=
      (Q.measurable_predictiveMean hg _).comp measurable_fst
    exact ((Real.measurable_sin.comp ((((h1.sub h2).const_mul _).add_const z).const_mul
      θ)).const_mul _).indicator (measurableSet_repeats n k)

theorem abs_exp_mul_sin_le_one {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    |Real.exp (-r) * Real.sin u| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-r) * |Real.sin u| ≤ 1 * 1 := mul_le_mul
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hr)) (Real.abs_sin_le_one u) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_exitTest_le_one (ha : 0 < a) (Q : HarmonicRule E a) (g : E → ℝ) (θ z : ℝ) (n : ℕ) :
    ∀ k w, |Q.exitTest g θ z n k w| ≤ 1
  | 0, _ => abs_exp_mul_sin_le_one (by positivity) _
  | k + 1, w => by
    by_cases hw : w ∈ repeats E n k
    · rw [exitTest, indicator_of_mem hw]
      exact abs_exp_mul_sin_le_one (by positivity) _
    · rw [exitTest, indicator_of_notMem hw, abs_zero]
      exact zero_le_one

variable [MeasurableEq E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ}
  (hg : Measurable g) {z : ℝ}

 
theorem abs_exitTest_step_succ_le (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 ≤ z) {θ : ℝ}
    (hθ : Real.sin (θ * (z + z)) = 0) {n k : ℕ} (hn0 : 0 < n) {w : History (Fin n → E) E (k + 1)}
    (hx : Function.Injective w.1) :
    |∫ y, ((polyaRule Q₀ ha).exitRule ha.le hg z).exitTest g θ z n (k + 2) (append (w, y))
        ∂(((polyaRule Q₀ ha).exitRule ha.le hg z).future n (k + 1) w) -
      ((polyaRule Q₀ ha).exitRule ha.le hg z).exitTest g θ z n (k + 1) w| ≤
      clockStep a n ((n + (k + 1) : ℕ) : ℝ) * exitError a θ z n
        (((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n w.1) := by
  set Q := (polyaRule Q₀ ha).exitRule ha.le hg z with hQ
  by_cases hw : w ∈ repeats E n k
  · have hlt : n < n + (k + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos k)
    have h1 (y : E) : append (w, y) ∈ repeats E n (k + 1) := hw
    have hcast : a + ((n + (k + 1 + 1) : ℕ) : ℝ) = a + ((n + (k + 1) : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have h2 (y : E) : Q.exitTest g θ z n (k + 2) (append (w, y)) =
        Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + ((n + (k + 1) : ℕ) : ℝ) + 1)))) *
          Real.sin (θ * (√n * (Q.predictiveMean g (n + (k + 1) + 1)
            (Fin.snoc (α := fun _ => E) (Fin.append w.1 w.2) y) - Q.predictiveMean g n w.1) +
              z)) := by
      rw [exitTest, indicator_of_mem (h1 y), hcast, ← Fin.append_snoc]
      rfl
    have h3 : Q.exitTest g θ z n (k + 1) w =
        Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + ((n + (k + 1) : ℕ) : ℝ))))) *
          Real.sin (θ * (√n * (Q.predictiveMean g (n + (k + 1)) (Fin.append w.1 w.2) -
            Q.predictiveMean g n w.1) + z)) := by
      rw [exitTest, indicator_of_mem hw]
    have h4 := abs_exitRule_step_le Q₀ ha hg hg1 hz hθ hn0 hlt (firstRepeat_append hlt hw hx)
    rw [restrictHistory_append] at h4
    simp only [h2, h3]
    exact h4
  · have h1 (y : E) : append (w, y) ∉ repeats E n (k + 1) := hw
    have h2 (y : E) : Q.exitTest g θ z n (k + 2) (append (w, y)) = 0 := by
      rw [exitTest, indicator_of_notMem (h1 y)]
    have h3 : Q.exitTest g θ z n (k + 1) w = 0 := by
      rw [exitTest, indicator_of_notMem hw]
    simp only [h2, h3]
    rw [integral_zero, sub_self, abs_zero]
    exact mul_nonneg (clockStep_nonneg ha (Nat.cast_nonneg n)
      (by exact_mod_cast Nat.le_add_right n (k + 1))) (exitError_nonneg ha _ _ _ _)

 
theorem real_compl_range_le {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    (((polyaRule Q₀ ha).exitRule ha.le hg z).opinion n x).real (range x)ᶜ ≤ a / (a + n) := by
  have h1 : MeasurableSet (range x)ᶜ := (finite_range x).measurableSet.compl
  have h2 (i : Fin n) : Measure.dirac (x i) (range x)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ h1, indicator_of_notMem (notMem_compl_iff.2 (mem_range_self i))]
  rw [exitRule_opinion_of_injective _ _ _ hx, polyaRule_opinion, measureReal_def, add_apply,
    smul_apply, sum_apply]
  simp only [smul_apply, h2, smul_zero, Finset.sum_const_zero, add_zero]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (measureReal_le_one (μ := Q₀))

 
noncomputable def firstError (a θ : ℝ) (n : ℕ) : ℝ :=
  θ ^ 2 / 2 * clockStep a n n + |θ| * (2 * (√n / (a + n))) + a / (a + n)

theorem abs_exitTest_step_zero_le (hg1 : ∀ x, g x ^ 2 = 1) (θ : ℝ) {n : ℕ} {x : Fin n → E}
    (hx : Function.Injective x) :
    |∫ y, ((polyaRule Q₀ ha).exitRule ha.le hg z).exitTest g θ z n 1 (append (start x, y))
        ∂(((polyaRule Q₀ ha).exitRule ha.le hg z).future n 0 (start x)) -
      ((polyaRule Q₀ ha).exitRule ha.le hg z).exitTest g θ z n 0 (start x)| ≤
      firstError a θ n := by
  set Q := (polyaRule Q₀ ha).exitRule ha.le hg z with hQ
  have := Q.markov_opinion n
  have hC (t : E) : |g t| ≤ 1 := by
    have h := hg1 t
    rw [abs_le]
    constructor <;> nlinarith
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hΔ := clockStep_nonneg (m := n) ha hnR le_rfl
  have hmeas : Measurable fun y : E => Q.exitTest g θ z n 1 (append (start x, y)) :=
    (Q.measurable_exitTest hg θ z n 1).comp (measurable_append.comp measurable_prodMk_left)
  have hint : Integrable (fun y : E => Q.exitTest g θ z n 1 (append (start x, y)))
      (Q.opinion n x) := integrable_of_abs_le hmeas fun y => abs_exitTest_le_one ha Q g θ z n 1 _
  have hS : MeasurableSet (range x)ᶜ := (finite_range x).measurableSet.compl
  have hpoint (y : E) : |Q.exitTest g θ z n 1 (append (start x, y)) -
      Q.exitTest g θ z n 0 (start x)| ≤
        (θ ^ 2 / 2 * clockStep a n n + |θ| * (2 * (√n / (a + n)))) +
          (range x)ᶜ.indicator (fun _ => (1 : ℝ)) y := by
    by_cases hy : y ∈ range x
    · have h1 : append (start x, y) ∈ repeats E n 0 := hy
      have h2 : Q.predictiveMean g (n + (0 + 1)) (Fin.append (append (start x, y)).1
          (append (start x, y)).2) = Q.predictiveMean g (n + 1) (Fin.snoc (α := fun _ => E) x y) :=
        congrArg (Q.predictiveMean g (n + 1)) (append_start_eq x y)
      have h3 : (append (start x, y)).1 = x := rfl
      have hcast : a + ((n + (0 + 1) : ℕ) : ℝ) = a + n + 1 := by
        push_cast
        ring
      set D := √n * (Q.predictiveMean g (n + 1) (Fin.snoc (α := fun _ => E) x y) -
        Q.predictiveMean g n x) with hD
      have h4 : Q.exitTest g θ z n 1 (append (start x, y)) =
          Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + n + 1)))) * Real.sin (θ * (D + z)) := by
        rw [exitTest, indicator_of_mem h1, h2, h3, hcast]
      rw [indicator_of_notMem (notMem_compl_iff.2 hy), add_zero, h4, exitTest]
      have hD1 : |D| ≤ 2 * (√n / (a + n)) := by
        have h4 := Q.sqrt_mul_abs_step_le ha hg hC le_rfl x y
        rwa [hD, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_one (2 : ℝ)]
      have h5 : (a + n) / (a + n) = 1 := div_self (by positivity)
      have h6 := abs_frozen_step_le ha hnR le_rfl θ (Real.sin (θ * (D + z)))
      rw [h5, mul_one] at h6
      have h7 : |Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * (D + z)) -
          Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)| ≤ |θ| * (2 * (√n / (a + n))) := by
        have h8 := Real.lipschitzWith_sin.dist_le_mul (θ * (D + z)) (θ * z)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, add_sub_cancel_right,
          abs_mul] at h8
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h9 : Real.exp (-(θ ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        exact (mul_le_of_le_one_left (abs_nonneg _) h9).trans
          (h8.trans (mul_le_mul_of_nonneg_left hD1 (abs_nonneg θ)))
      refine (abs_sub_le _ (Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * (D + z))) _).trans
        (add_le_add (h6.trans ?_) h7)
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · have h1 : append (start x, y) ∉ repeats E n 0 := hy
      have h4 : Q.exitTest g θ z n 1 (append (start x, y)) = 0 := by
        rw [exitTest, indicator_of_notMem h1]
      rw [indicator_of_mem (show y ∈ (range x)ᶜ from hy), h4, zero_sub, abs_neg]
      have h2 := abs_exitTest_le_one ha Q g θ z n 0 (start x)
      have h3 : 0 ≤ θ ^ 2 / 2 * clockStep a n n + |θ| * (2 * (√n / (a + n))) := by positivity
      linarith
  rw [Q.future_zero]
  have h1 : ∫ y, Q.exitTest g θ z n 1 (append (start x, y)) ∂(Q.opinion n x) -
      Q.exitTest g θ z n 0 (start x) = ∫ y, (Q.exitTest g θ z n 1 (append (start x, y)) -
        Q.exitTest g θ z n 0 (start x)) ∂(Q.opinion n x) := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  have h2 : Integrable (fun y => (θ ^ 2 / 2 * clockStep a n n + |θ| * (2 * (√n / (a + n)))) +
      (range x)ᶜ.indicator (fun _ => (1 : ℝ)) y) (Q.opinion n x) :=
    (integrable_const _).add ((integrable_const _).indicator hS)
  have h3 := norm_integral_le_of_norm_le h2 (ae_of_all (Q.opinion n x) fun y =>
    (Real.norm_eq_abs _).trans_le (hpoint y))
  rw [h1, ← Real.norm_eq_abs]
  refine h3.trans ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hS), integral_const,
    probReal_univ, one_smul, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    firstError]
  have h4 := real_compl_range_le (z := z) Q₀ ha hg hx
  linarith

end HarmonicRule

end CovarianceLoss.GaussianInterval
