import CovarianceLoss.GaussianInterval.CrimaldiCid
import CovarianceLoss.GaussianInterval.DriftRates
import CovarianceLoss.GaussianInterval.QuasiMartingale














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → ℝ}

 
noncomputable def predictedMean (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (n : ℕ) :
    Ω → ℝ := μ[X n | 𝒢 n]




structure SmallDrift (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) : Prop where
  adapted : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (X n)
  squares : UniformIntegrable X 2 μ
  drift : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
    ∫ ω, ((μ[predictedMean μ 𝒢 X (n + 1) | 𝒢 n]) ω - predictedMean μ 𝒢 X n ω) ^ 2 ∂μ) atTop (𝓝 0)

theorem stronglyAdapted_predictedMean : StronglyAdapted 𝒢 (predictedMean μ 𝒢 X) :=
  fun _ => stronglyMeasurable_condExp

theorem measurable_predictedMean (n : ℕ) : Measurable (predictedMean μ 𝒢 X n) :=
  ((stronglyAdapted_predictedMean n).mono (𝒢.le n)).measurable

 
theorem uniformIntegrable_one_of_two [IsProbabilityMeasure μ] {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 2 μ) : UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hf.aestronglyMeasurable fun ε hε => ?_
  obtain ⟨C, hC⟩ := hf.spec two_ne_zero ENNReal.ofNat_ne_top hε
  exact ⟨C, fun i => (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (hC i)⟩

namespace SmallDrift

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem measurable (h : SmallDrift μ 𝒢 X) (n : ℕ) : Measurable (X n) :=
  ((h.adapted n).mono (𝒢.le _)).measurable

omit [IsProbabilityMeasure μ] in
theorem memLp (h : SmallDrift μ 𝒢 X) (n : ℕ) : MemLp (X n) 2 μ := h.squares.memLp two_ne_zero n

theorem integrable (h : SmallDrift μ 𝒢 X) (n : ℕ) : Integrable (X n) μ :=
  (h.memLp n).integrable one_le_two

omit [IsProbabilityMeasure μ] in
theorem memLp_predictedMean (h : SmallDrift μ 𝒢 X) (n : ℕ) : MemLp (predictedMean μ 𝒢 X n) 2 μ :=
  (h.memLp n).condExp one_le_two

omit [IsProbabilityMeasure μ] in
theorem integrable_predictedMean (n : ℕ) : Integrable (predictedMean μ 𝒢 X n) μ :=
  integrable_condExp

theorem uniformIntegrable_predictedMean (h : SmallDrift μ 𝒢 X) :
    UniformIntegrable (predictedMean μ 𝒢 X) 1 μ :=
  uniformIntegrable_condExp_sequence (uniformIntegrable_one_of_two h.squares) fun n => 𝒢.le n

omit [IsProbabilityMeasure μ] in
theorem memLp_condDrift (h : SmallDrift μ 𝒢 X) (k : ℕ) :
    MemLp (condDrift μ 𝒢 (predictedMean μ 𝒢 X) k) 2 μ :=
  ((h.memLp_predictedMean (k + 1)).sub (h.memLp_predictedMean k)).condExp one_le_two

 
theorem tendsto_rate (h : SmallDrift μ 𝒢 X) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * √((k : ℝ) + 1) *
      ∫ ω, |condDrift μ 𝒢 (predictedMean μ 𝒢 X) k ω| ∂μ) atTop (𝓝 0) := by
  refine tendsto_rate_of_sq h.memLp_condDrift (h.drift.congr fun n => ?_)
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [condDrift_ae_eq (μ := μ) stronglyAdapted_predictedMean
    integrable_predictedMean n] with ω hω
  rw [hω, Pi.sub_apply]



theorem exists_drift_means (h : SmallDrift μ 𝒢 X) : ∃ d : ℕ → ℝ,
    (∀ k, ∫⁻ ω, ENNReal.ofReal |condDrift μ 𝒢 (predictedMean μ 𝒢 X) k ω| ∂μ =
      ENNReal.ofReal (d k)) ∧ (∀ k, 0 ≤ d k) ∧
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * √((k : ℝ) + 1) * d k) atTop (𝓝 0) :=
  ⟨fun k => ∫ ω, |condDrift μ 𝒢 (predictedMean μ 𝒢 X) k ω| ∂μ, fun k =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_condDrift k).abs
      (ae_of_all _ fun _ => abs_nonneg _)).symm, fun _ => integral_nonneg fun _ => abs_nonneg _,
    h.tendsto_rate⟩

theorem lintegral_tailDrift_ne_top (h : SmallDrift μ 𝒢 X) :
    ∫⁻ ω, tailDrift μ 𝒢 (predictedMean μ 𝒢 X) 0 ω ∂μ ≠ ∞ := by
  obtain ⟨d, h1, -, h3⟩ := h.exists_drift_means
  simp only [lintegral_tailDrift, zero_add, h1]
  exact tsum_ofReal_ne_top_of_rate h3

theorem tendsto_sqrt_mul_tailDrift (h : SmallDrift μ 𝒢 X) :
    Tendsto (fun n : ℕ => ENNReal.ofReal √(n : ℝ) *
      ∫⁻ ω, tailDrift μ 𝒢 (predictedMean μ 𝒢 X) n ω ∂μ) atTop (𝓝 0) := by
  obtain ⟨d, h1, -, h3⟩ := h.exists_drift_means
  simp only [lintegral_tailDrift, h1]
  exact tendsto_sqrt_mul_tail_of_rate h3

 
theorem tendsto_lintegral_weighted_drift (h : SmallDrift μ 𝒢 X) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ∑ k ∈ range n,
      ENNReal.ofReal (((k : ℝ) + 1) * |condDrift μ 𝒢 (predictedMean μ 𝒢 X) k ω|) ∂μ) atTop
        (𝓝 0) := by
  obtain ⟨d, h1, h2, h3⟩ := h.exists_drift_means
  have h4 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_weighted_sum_of_rate h3)
  rw [ENNReal.ofReal_zero] at h4
  have h5 (k : ℕ) : Measurable fun ω =>
      ENNReal.ofReal (((k : ℝ) + 1) * |condDrift μ 𝒢 (predictedMean μ 𝒢 X) k ω|) :=
    ((measurable_condDrift k).norm.const_mul _).ennreal_ofReal
  refine h4.congr fun n => ?_
  rw [Function.comp_apply, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    lintegral_finsetSum _ fun k _ => h5 k,
    ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (h2 k)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ← h1 k, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω => (ENNReal.ofReal_mul (by positivity)).symm

end SmallDrift

end CovarianceLoss.GaussianInterval
