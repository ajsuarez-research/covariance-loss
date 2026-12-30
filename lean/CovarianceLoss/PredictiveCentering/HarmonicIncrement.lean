import CovarianceLoss.FixedKernel.EmpiricalError
import CovarianceLoss.PredictiveCentering.PrintedTheorem


















namespace CovarianceLoss.PredictiveCentering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {f : E → ℝ} {B : ℝ}

 
theorem abs_mul_opinionMean_sub_le (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (j : ℕ) (ω : ℕ → E) :
    |a * (opinionMean R f (j + 1) ω - opinionMean R f j ω)| ≤ a * (2 * B) / (a + j + 1) := by
  have h0 : (0 : ℝ) < a + j + 1 := by positivity
  have h1 := abs_sub (∫ z, f z ∂R.smoothing j (samplePrefix j ω, ω j)) (opinionMean R f j ω)
  have h2 : |∫ z, f z ∂R.smoothing j (samplePrefix j ω, ω j)| ≤ B := abs_integral_le_of_abs_le hB
  have h3 := abs_opinionMean_le (R := R) hB j ω
  rw [opinionMean_succ_sub ha hf hB, abs_mul, abs_of_pos ha, abs_div, abs_of_pos h0, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h0.le) ha.le
  linarith

 
theorem abs_displacement_le (R : HarmonicRule E a) (hB : ∀ y, |f y| ≤ B) (j : ℕ) (x : Fin j → E)
    (y : E) : |R.displacement f j x y| ≤ 2 * B :=
  R.norm_displacement_le (Φ := f) (B := B) hB j x y

section WorkingLaw

variable [StandardBorelSpace E] [Nonempty E]



theorem centeringIncrement_workingLaw (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (j : ℕ) :
    centeringIncrement R.workingLaw (prefixFiltration E) (fun n ω => f (ω n)) j
      =ᵐ[R.workingLaw] fun ω => -R.displacement f j (samplePrefix j ω) (ω j) +
        a * (opinionMean R f (j + 1) ω - opinionMean R f j ω) := by
  filter_upwards [condExp_next R hf hB j, condExp_next R hf hB (j + 1)] with ω h1 h2
  have h3 := R.smul_opinion_succ ha.le hf.stronglyMeasurable hB j ω
  simp only [smul_eq_mul] at h3
  push_cast at h3
  rw [centeringIncrement, h1, h2, HarmonicRule.displacement]
  unfold opinionMean
  linear_combination -h3

 
theorem centeringError_workingLaw (R : HarmonicRule E a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    centeringError R.workingLaw (prefixFiltration E) (fun n ω => f (ω n)) n =ᵐ[R.workingLaw]
      empiricalError R f n := by
  filter_upwards [condExp_next R hf hB n] with ω h1
  rw [centeringError, h1, empiricalError_eq, sum_empiricalStep, div_eq_inv_mul]

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]



theorem isCidFor_workingLaw (R : HarmonicRule E a) (ha : 0 < a) :
    IsCidFor R.workingLaw (prefixFiltration E) fun n (ω : ℕ → E) => ω n where
  adapted n := (measurable_pi_apply (Fin.last n)).comp (comap_measurable (samplePrefix (n + 1)))
  same_mean f hf hb n j := by
    obtain ⟨C, hC⟩ := hb
    have hle := (prefixFiltration E).mono (Nat.le_add_right n j)
    have h1 := condExp_condExp_of_le (μ := R.workingLaw) (f := fun ω : ℕ → E => f (ω (n + j)))
      hle ((prefixFiltration E).le (n + j))
    have h2 := condExp_condExp_of_le (μ := R.workingLaw)
      (f := fun ω => ∫ z, f z ∂(R.occupation ω : Measure E)) hle ((prefixFiltration E).le (n + j))
    have h3 := (condExp_next R hf hC (n + j)).trans (condExp_occupation R ha hf hC (n + j)).symm
    exact (h1.symm.trans (condExp_congr_ae h3)).trans
      (h2.trans ((condExp_occupation R ha hf hC n).trans (condExp_next R hf hC n).symm))

 
theorem integral_sq_centeringError_workingLaw_le (R : HarmonicRule E a) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    ∫ ω, centeringError R.workingLaw (prefixFiltration E) (fun n ω => f (ω n)) n ω ^ 2
      ∂R.workingLaw ≤ (4 * B) ^ 2 := by
  have h := (isCidFor_workingLaw R ha).comp hf
  have h2 : MemLp (fun ω : ℕ → E => f (ω 0)) 2 R.workingLaw :=
    memLp_two_of_abs_le (hf.comp (measurable_pi_apply 0)) fun ω => hB (ω 0)
  have h3 (j : ℕ) : ∫ ω, centeringIncrement R.workingLaw (prefixFiltration E)
      (fun n ω => f (ω n)) j ω ^ 2 ∂R.workingLaw ≤ (4 * B) ^ 2 := by
    refine (integral_mono_ae (memLp_centeringIncrement h h2 j).integrable_sq
      (integrable_const ((4 * B) ^ 2)) ?_).trans_eq (by simp)
    filter_upwards [centeringIncrement_workingLaw R ha hf hB j] with ω h4
    have h5 := abs_mul_opinionMean_sub_le R ha hf hB j ω
    have h6 := abs_displacement_le R hB j (samplePrefix j ω) (ω j)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (ω 0))
    have h7 : a * (2 * B) / (a + j + 1) ≤ 2 * B := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hB0 (Nat.cast_nonneg (α := ℝ) j)]
    rw [h4]
    refine sq_le_sq' ?_ ?_
    · linarith [neg_abs_le (a * (opinionMean R f (j + 1) ω - opinionMean R f j ω)),
        le_abs_self (R.displacement f j (samplePrefix j ω) (ω j))]
    · linarith [le_abs_self (a * (opinionMean R f (j + 1) ω - opinionMean R f j ω)),
        neg_abs_le (R.displacement f j (samplePrefix j ω) (ω j))]
  simp only [centeringError_eq_sum, mul_pow]
  rw [integral_const_mul, integral_sq_sum (stronglyMeasurable_centeringIncrement h)
    (memLp_centeringIncrement h h2) (condExp_centeringIncrement h h2)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [range_zero, sum_empty, mul_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [inv_pow, Real.sq_sqrt hn0.le, inv_mul_le_iff₀ hn0, ← mul_pow]
    exact (sum_le_sum fun j _ => h3 j).trans_eq (by simp)




theorem stableLimit_workingLaw (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {U : (ℕ → E) → ℝ} (hU : Measurable U)
    (hM : TendstoInMeasure R.workingLaw (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ j ∈ range n, R.displacement f j (samplePrefix j ω) (ω j) ^ 2) atTop U) :
    StableLimit R.workingLaw (empiricalError R f) (normalKernel hU) := by
  have h := (isCidFor_workingLaw R ha).comp hf
  have h2 : MemLp (fun ω : ℕ → E => f (ω 0)) 2 R.workingLaw :=
    memLp_two_of_abs_le (hf.comp (measurable_pi_apply 0)) fun ω => hB (ω 0)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun j : ℕ => a * (2 * B) / (a + j + 1) := ⟨_, rfl⟩
  have hw0 : Tendsto w atTop (𝓝 0) := by
    rw [hw]
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, w j * (w j + 4 * B)) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun j => w j * (w j + 4 * B)) atTop (𝓝 0) := by
      simpa using hw0.mul (hw0.add_const (4 * B))
    exact h3.cesaro
  have h4 : TendstoInMeasure R.workingLaw (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n,
      centeringIncrement R.workingLaw (prefixFiltration E) (fun n ω => f (ω n)) j ω ^ 2)
      atTop U := by
    refine TendstoInMeasure.congr_left (f := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n,
      (-R.displacement f j (samplePrefix j ω) (ω j) +
        a * (opinionMean R f (j + 1) ω - opinionMean R f j ω)) ^ 2) (fun n => ?_) ?_
    · filter_upwards [ae_all_iff.2 (centeringIncrement_workingLaw R ha hf hB)] with ω hω
      simp only [hω]
    · rw [tendstoInMeasure_iff_norm] at hM ⊢
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hM (ε / 2) (half_pos hε)) (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hv.eventually_lt_const (half_pos hε)] with n hn
      refine measure_mono fun ω hω => ?_
      obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ,
        r = fun j => R.displacement f j (samplePrefix j ω) (ω j) := ⟨_, rfl⟩
      obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ,
        δ = fun j => a * (opinionMean R f (j + 1) ω - opinionMean R f j ω) := ⟨_, rfl⟩
      have h5 (j : ℕ) : |(-r j + δ j) ^ 2 - r j ^ 2| ≤ w j * (w j + 4 * B) := by
        have h6 : |δ j| ≤ w j := by
          rw [hδ, hw]
          exact abs_mul_opinionMean_sub_le R ha hf hB j ω
        have h7 : |r j| ≤ 2 * B := by
          rw [hr]
          exact abs_displacement_le R hB j (samplePrefix j ω) (ω j)
        have h8 : |δ j - 2 * r j| ≤ w j + 4 * B := by
          have h9 := abs_sub (δ j) (2 * r j)
          rw [abs_mul, abs_two] at h9
          linarith
        rw [show (-r j + δ j) ^ 2 - r j ^ 2 = δ j * (δ j - 2 * r j) by ring, abs_mul]
        exact mul_le_mul h6 h8 (abs_nonneg _) ((abs_nonneg _).trans h6)
      have h6 : |(n : ℝ)⁻¹ * ∑ j ∈ range n, (-r j + δ j) ^ 2 -
          (n : ℝ)⁻¹ * ∑ j ∈ range n, r j ^ 2| < ε / 2 := by
        refine lt_of_le_of_lt ?_ hn
        rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h5 j)) (by positivity)
      have h7 : ε ≤ |(n : ℝ)⁻¹ * ∑ j ∈ range n, (-r j + δ j) ^ 2 - U ω| := by
        rw [hr, hδ]
        exact hω
      have h8 : ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ j ∈ range n, r j ^ 2 - U ω| := by
        have h9 := abs_sub_le ((n : ℝ)⁻¹ * ∑ j ∈ range n, (-r j + δ j) ^ 2)
          ((n : ℝ)⁻¹ * ∑ j ∈ range n, r j ^ 2) (U ω)
        linarith
      rw [hr] at h8
      exact h8
  have h5 := stableLimit_centeringError h h2 (C := ((4 * B) ^ 2).toNNReal) (fun n => by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    exact integral_sq_centeringError_workingLaw_le R ha hf hB n) hU h4
  intro Z hZ D hD φ
  refine (h5 Z hZ D hD φ).congr fun n => integral_congr_ae ?_
  filter_upwards [centeringError_workingLaw R hf hB n] with ω hω
  rw [hω]

end WorkingLaw

end CovarianceLoss.PredictiveCentering
