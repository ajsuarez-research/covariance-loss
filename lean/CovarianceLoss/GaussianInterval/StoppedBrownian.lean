import CovarianceLoss.GaussianInterval.StoppedPath









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}

 
noncomputable def gridIndex (z : ℝ) (b : ℝ≥0 → ℝ) (N : ℕ) : ℕ :=
  ⌈(N : ℝ≥0) * stopTime z b⌉₊

theorem gridIndex_le (z : ℝ) (b : ℝ≥0 → ℝ) (N : ℕ) : gridIndex z b N ≤ N := by
  refine Nat.ceil_le.2 ?_
  calc (N : ℝ≥0) * stopTime z b ≤ (N : ℝ≥0) * 1 := by
        gcongr
        exact stopTime_le_one z b
    _ = (N : ℝ≥0) := mul_one _

 
noncomputable def gridTime (z : ℝ) (b : ℝ≥0 → ℝ) (N : ℕ) : ℝ≥0 :=
  (gridIndex z b (N + 1) : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0)

theorem gridTime_le_one (z : ℝ) (b : ℝ≥0 → ℝ) (N : ℕ) : gridTime z b N ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast gridIndex_le _ _ _) zero_le

theorem tendsto_gridTime (z : ℝ) (b : ℝ≥0 → ℝ) :
    Tendsto (gridTime z b) atTop (𝓝 (stopTime z b)) := by
  have h4 : Tendsto (fun N : ℕ => stopTime z b + 1 / ((N + 1 : ℕ) : ℝ≥0)) atTop
      (𝓝 (stopTime z b)) := by
    have h5 : Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).congr fun N => ?_
      push_cast
      rfl
    simpa using h5.const_add (stopTime z b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun N => ?_) fun N => ?_
  · have h5 : (0 : ℝ≥0) < ((N + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.succ_pos N
    rw [gridTime, le_div_iff₀ h5, mul_comm]
    exact Nat.le_ceil _
  · have h5 : (0 : ℝ≥0) < ((N + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.succ_pos N
    rw [gridTime, div_le_iff₀ h5, add_mul, one_div, inv_mul_cancel₀ h5.ne', mul_comm]
    exact (Nat.ceil_lt_add_one zero_le).le



theorem IsNormalizedBrownian.integral_grid (hB : IsNormalizedBrownian B P) (hz : 0 < z) (θ : ℝ)
    {N : ℕ} (hN : 0 < N) (j : ℕ) (hj : j ≤ N) :
    Integrable (fun ω => expMart θ
      ((min (gridIndex z (fun t => B t ω) N) j : ℕ) / N)
        (B ((min (gridIndex z (fun t => B t ω) N) j : ℕ) / N) ω)) P ∧
    ∫ ω, expMart θ ((min (gridIndex z (fun t => B t ω) N) j : ℕ) / N)
        (B ((min (gridIndex z (fun t => B t ω) N) j : ℕ) / N) ω) ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  induction j with
  | zero =>
    have h1 (ω : Ω) : expMart θ ((min (gridIndex z (fun t => B t ω) N) 0 : ℕ) / N)
        (B ((min (gridIndex z (fun t => B t ω) N) 0 : ℕ) / N) ω) = 1 := by
      rw [Nat.min_zero, Nat.cast_zero, zero_div, hB.zero, expMart]
      simp
    simp only [h1]
    exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hj)
    set s : ℝ≥0 := (j : ℝ≥0) / N with hs
    set t : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / N with ht
    have hst : s ≤ t := by
      rw [hs, ht]
      gcongr
      exact Nat.le_succ j
    have hs1 : s < 1 := by
      rw [hs, div_lt_one hN']
      exact_mod_cast Nat.lt_of_succ_le hj
    set A : Set Ω := {ω | (fun u : Iic s => B u ω) ∈ (reached z s)ᶜ} with hA
    have hAm : MeasurableSet A :=
      (Measurable.of_eval fun u : Iic s => hB.measurable u) (measurableSet_reached z s).compl
    have hiff (ω : Ω) : ω ∈ A ↔ j < (gridIndex z (fun t => B t ω) N) := by
      rw [hA, mem_ofPred_eq, mem_compl_iff, ← hB.stopTime_le_iff_mem hz hs1, not_le,
        gridIndex, Nat.lt_ceil, hs, div_lt_iff₀ hN', mul_comm]
    have hstep (ω : Ω) : expMart θ
        ((min (gridIndex z (fun t => B t ω) N) (j + 1) : ℕ) / N)
          (B ((min (gridIndex z (fun t => B t ω) N) (j + 1) : ℕ) / N) ω) =
        expMart θ ((min (gridIndex z (fun t => B t ω) N) j : ℕ) / N)
          (B ((min (gridIndex z (fun t => B t ω) N) j : ℕ) / N) ω) +
        A.indicator (fun ω => expMart θ t (B t ω) - expMart θ s (B s ω)) ω := by
      by_cases h : ω ∈ A
      · have h1 := (hiff ω).1 h
        rw [indicator_of_mem h, min_eq_right (Nat.succ_le_of_lt h1), min_eq_right h1.le]
        ring
      · have h1 := not_lt.1 (mt (hiff ω).2 h)
        rw [indicator_of_notMem h, min_eq_left h1, min_eq_left (h1.trans (Nat.le_succ j)), add_zero]
    have hi : Integrable (fun ω => expMart θ t (B t ω) - expMart θ s (B s ω)) P :=
      (hB.integrable_expMart θ t).sub (hB.integrable_expMart θ s)
    simp only [hstep]
    refine ⟨ih1.add (hi.indicator hAm), ?_⟩
    rw [integral_add ih1 (hi.indicator hAm), ih2, integral_indicator hAm,
      integral_sub (hB.integrable_expMart θ t).integrableOn
        (hB.integrable_expMart θ s).integrableOn,
      hB.setIntegral_expMart θ hst (measurableSet_reached z s).compl, sub_self, add_zero]

theorem IsNormalizedBrownian.integral_gridTime (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    (θ : ℝ) (N : ℕ) :
    Integrable (fun ω => expMart θ (gridTime z (fun t => B t ω) N)
      (B (gridTime z (fun t => B t ω) N) ω)) P ∧
    ∫ ω, expMart θ (gridTime z (fun t => B t ω) N) (B (gridTime z (fun t => B t ω) N) ω) ∂P =
      1 := by
  have h1 := hB.integral_grid hz θ (Nat.succ_pos N) (N + 1) le_rfl
  have h2 (ω : Ω) : min (gridIndex z (fun t => B t ω) (N + 1)) (N + 1) =
      gridIndex z (fun t => B t ω) (N + 1) := min_eq_left (gridIndex_le _ _ _)
  simp only [Nat.succ_eq_add_one, h2] at h1
  exact h1

 
theorem IsNormalizedBrownian.integral_expMart_stop (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    (θ : ℝ) : ∫ ω, expMart θ (stopTime z fun t => B t ω) (stopValue z fun t => B t ω) ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have h1 := hB.integral_gridTime hz θ
  have hbound (N : ℕ) (ω : Ω) : ‖expMart θ (gridTime z (fun t => B t ω) N)
      (B (gridTime z (fun t => B t ω) N) ω)‖ ≤ Real.exp (θ ^ 2 / 2) := by
    rw [norm_expMart]
    refine Real.exp_le_exp.2 ?_
    have h6 : (gridTime z (fun t => B t ω) N : ℝ) ≤ 1 := by
      exact_mod_cast gridTime_le_one z (fun t => B t ω) N
    linarith [mul_le_of_le_one_right (sq_nonneg θ) h6]
  have hlim (ω : Ω) : Tendsto (fun N => expMart θ (gridTime z (fun t => B t ω) N)
      (B (gridTime z (fun t => B t ω) N) ω)) atTop
        (𝓝 (expMart θ (stopTime z fun t => B t ω) (stopValue z fun t => B t ω))) := by
    have h5 := tendsto_gridTime z fun t => B t ω
    have h6 : Tendsto (fun N => B (gridTime z (fun t => B t ω) N) ω) atTop
        (𝓝 (stopValue z fun t => B t ω)) :=
      ((hB.continuous ω).tendsto (stopTime z fun t => B t ω)).comp h5
    exact tendsto_expMart θ h5 h6
  have h4 := tendsto_integral_of_dominated_convergence (fun _ => Real.exp (θ ^ 2 / 2))
    (fun N => (h1 N).1.aestronglyMeasurable) (integrable_const _)
    (fun N => ae_of_all P (hbound N)) (ae_of_all P hlim)
  simp only [fun N => (h1 N).2] at h4
  exact tendsto_nhds_unique h4 tendsto_const_nhds

end CovarianceLoss.GaussianInterval
