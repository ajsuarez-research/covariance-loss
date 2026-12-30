import CovarianceLoss.GaussianInterval.Mixture
import CovarianceLoss.SparseBarriers.StoppedMoments





















open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Real Topology

namespace CovarianceLoss.NormalMean

variable {Ω : Type*} [MeasurableSpace Ω] {R₀ : Measure Ω} {T Y : Ω → ℝ}

 
theorem lintegral_sub_sq_gaussianReal (c m : ℝ) (b : ℝ≥0) :
    ∫⁻ h, ENNReal.ofReal ((c - h) ^ 2) ∂(gaussianReal m b) =
      ENNReal.ofReal ((c - m) ^ 2 + b) := by
  have h1 : gaussianReal m b = (gaussianReal 0 b).map (m + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [h1, lintegral_map (by fun_prop) (by fun_prop)]
  have h2 (y : ℝ) : (c - (m + y)) ^ 2 = (m - c + y) ^ 2 := by ring
  simp only [h2]
  rw [SparseBarriers.lintegral_add_sq_gaussianReal]
  congr 2
  ring

 
theorem tendsto_shrink_succ :
    Tendsto (fun n : ℕ => ((shrink (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := by
  have h1 (n : ℕ) : ((shrink (n + 1) : ℝ≥0) : ℝ) = 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    have h := one_sub_shrink ((n : ℝ≥0) + 1)
    push_cast at h ⊢
    rw [add_comm (1 : ℝ) ((n : ℝ) + 1)] at h
    linarith
  simp only [h1]
  have h2 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) 1).2
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2



theorem lintegral_le_sqrt_of_mixedLaw (hT : Measurable T) (v : ℝ≥0) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {K : ℝ≥0∞}
    (h : ∫⁻ ω, f ω ∂(mixedLaw R₀ T (shrink v)) ≤ ENNReal.ofReal (1 - shrink v) * K) :
    ∫⁻ ω, f ω ∂R₀ ≤ ENNReal.ofReal √(1 - shrink v) * K := by
  have hb1 : 0 < 1 - ((shrink v : ℝ≥0) : ℝ) := by linarith [shrink_lt_one v]
  have h1 := (lintegral_le_mixedLaw R₀ hT (shrink v) hf).trans h
  have h2 : ENNReal.ofReal (1 - shrink v)
      = ENNReal.ofReal √(1 - shrink v) * ENNReal.ofReal √(1 - shrink v) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hb1.le]
  rw [h2, mul_assoc] at h1
  have h3 : ENNReal.ofReal √(1 - shrink v) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 hb1
  exact (ENNReal.mul_le_mul_iff_right h3 ENNReal.ofReal_ne_top).1 h1



theorem lintegral_sq_sub_shrink_le [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) (hY : Measurable Y)
    (hrisk : ∀ᵐ h : ℝ, ∫⁻ ω, ENNReal.ofReal ((Y ω - h) ^ 2) ∂(shiftLaw R₀ T h) ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal ((Y ω - shrink v * T ω) ^ 2) ∂R₀ ≤ ENNReal.ofReal √(1 - shrink v) := by
  have hprob : IsProbabilityMeasure (mixedLaw R₀ T (shrink v)) :=
    isProbabilityMeasure_mixedLaw hT hlaw hv
  have hb1 : 0 < 1 - ((shrink v : ℝ≥0) : ℝ) := by linarith [shrink_lt_one v]
  have h1 : ∫⁻ h, ∫⁻ ω, ENNReal.ofReal ((Y ω - h) ^ 2) ∂(shiftLaw R₀ T h) ∂(gaussianReal 0 v)
      ≤ 1 := by
    refine (lintegral_mono_ae ((gaussianReal_absolutelyContinuous 0 hv).ae_le hrisk)).trans ?_
    simp
  rw [lintegral_mixture R₀ hT hv (F := fun ω h => ENNReal.ofReal ((Y ω - h) ^ 2))
    (by fun_prop)] at h1
  have h2 (ω : Ω) : ENNReal.ofReal ((Y ω - shrink v * T ω) ^ 2 + shrink v) =
      ENNReal.ofReal ((Y ω - shrink v * T ω) ^ 2) + shrink v := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  simp only [lintegral_sub_sq_gaussianReal, h2] at h1
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
  have h3 : ∫⁻ ω, ENNReal.ofReal ((Y ω - shrink v * T ω) ^ 2) ∂(mixedLaw R₀ T (shrink v)) ≤
      ENNReal.ofReal (1 - shrink v) * 1 := by
    refine ENNReal.le_of_add_le_add_right ENNReal.coe_ne_top (h1.trans ?_)
    rw [mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hb1.le (NNReal.coe_nonneg _),
      sub_add_cancel, ENNReal.ofReal_one]
  simpa using lintegral_le_sqrt_of_mixedLaw hT v (by fun_prop) h3



theorem ae_eq_of_sq_risk_le [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) (hY : Measurable Y)
    (hrisk : ∀ᵐ h : ℝ, ∫⁻ ω, ENNReal.ofReal ((Y ω - h) ^ 2) ∂(shiftLaw R₀ T h) ≤ 1) :
    Y =ᵐ[R₀] T := by
  have hb : Tendsto (fun n : ℕ => ((shrink (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := tendsto_shrink_succ
  have hmeas (n : ℕ) : Measurable fun ω =>
      ENNReal.ofReal ((Y ω - (shrink (n + 1) : ℝ≥0) * T ω) ^ 2) := by fun_prop
  have hfatou := lintegral_liminf_le (μ := R₀) (u := atTop) hmeas
  have hlim (ω : Ω) : liminf (fun n : ℕ =>
      ENNReal.ofReal ((Y ω - (shrink (n + 1) : ℝ≥0) * T ω) ^ 2)) atTop =
        ENNReal.ofReal ((Y ω - T ω) ^ 2) := by
    refine (ENNReal.tendsto_ofReal ?_).liminf_eq
    simpa using ((tendsto_const_nhds (x := Y ω)).sub (hb.mul_const (T ω))).pow 2
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal √(1 - (shrink (n + 1) : ℝ≥0))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hb).sqrt
    rwa [sub_self, Real.sqrt_zero, ENNReal.ofReal_zero] at h
  simp only [hlim] at hfatou
  have hint : ∫⁻ ω, ENNReal.ofReal ((Y ω - T ω) ^ 2) ∂R₀ = 0 :=
    le_antisymm (hfatou.trans ((liminf_le_liminf (Eventually.of_forall fun n =>
      lintegral_sq_sub_shrink_le hT hlaw hY hrisk (by positivity))).trans hzero.liminf_eq.le))
      zero_le
  rw [lintegral_eq_zero_iff (by fun_prop)] at hint
  filter_upwards [hint] with ω hω
  have h1 : (Y ω - T ω) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  have h2 : Y ω - T ω = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

 
theorem shiftLaw_id (h : ℝ) : shiftLaw (gaussianReal 0 1) id h = gaussianReal h 1 := by
  have h1 := map_shiftLaw (R₀ := gaussianReal 0 1) measurable_id Measure.map_id h
  rwa [Measure.map_id] at h1

 
noncomputable def sqRisk (δ : ℝ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((δ x - θ) ^ 2) ∂(gaussianReal θ 1)

 
theorem sqRisk_id (θ : ℝ) : sqRisk id θ = 1 := by
  have h1 (x : ℝ) : (id x - θ) ^ 2 = (θ - x) ^ 2 := by
    rw [id]
    ring
  simp only [sqRisk, h1]
  rw [lintegral_sub_sq_gaussianReal]
  simp



theorem ae_eq_id_of_sq_risk_le {δ : ℝ → ℝ} (hδ : Measurable δ)
    (hrisk : ∀ᵐ θ : ℝ, sqRisk δ θ ≤ sqRisk id θ) : δ =ᵐ[volume] id := by
  have h1 : δ =ᵐ[gaussianReal 0 1] id :=
    ae_eq_of_sq_risk_le measurable_id Measure.map_id hδ (by
      filter_upwards [hrisk] with θ hθ
      rwa [sqRisk_id, sqRisk, ← shiftLaw_id] at hθ)
  exact (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h1



theorem normal_observation_admissible {δ : ℝ → ℝ} (hδ : Measurable δ)
    (hrisk : ∀ θ : ℝ, sqRisk δ θ ≤ sqRisk id θ) (θ : ℝ) : sqRisk δ θ = sqRisk id θ := by
  have h1 := ae_eq_id_of_sq_risk_le hδ (ae_of_all _ hrisk)
  refine lintegral_congr_ae ?_
  filter_upwards [(gaussianReal_absolutelyContinuous θ one_ne_zero).ae_le h1] with x hx
  rw [hx]

end CovarianceLoss.NormalMean
