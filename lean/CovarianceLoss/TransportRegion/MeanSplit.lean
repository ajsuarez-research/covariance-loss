import CovarianceLoss.FeatureCovariance
import CovarianceLoss.Intervention.CovarianceConsistency
import CovarianceLoss.TransportRegion.MonotonePairs
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Support





















open MeasureTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace MonotonePairs

variable {Γ : Set (H × H)} {y₀ y₁ : H}




theorem exists_inner_eq (hΓ : MonotonePairs Γ) {C : Set H} (hC : Convex ℝ C) (hy₀ : y₀ ∈ C)
    (hG : ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ C,
      ∃ u, (w • c + (1 - w) • y₀, u) ∈ Γ ∧ (w • c + (1 - w) • y₁, u) ∈ Γ) :
    ∃ p : ℝ, ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ C, ∀ u, (w • c + (1 - w) • y₀, u) ∈ Γ →
      (w • c + (1 - w) • y₁, u) ∈ Γ → ⟪y₁ - y₀, u⟫ = p := by
  have hhalf : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨u₀, h₀⟩ := hG (1 / 2) hhalf.1 hhalf.2 y₀ hy₀
  refine ⟨⟪y₁ - y₀, u₀⟫, fun w hw0 hw1 c hc u h₁ h₂ ↦ ?_⟩
  obtain ⟨uw, hw⟩ := hG w hw0 hw1 y₀ hy₀
  have e₁ : ⟪y₁ - y₀, u⟫ = ⟪y₁ - y₀, uw⟫ :=
    hΓ.inner_eq_of_convex hw1 hC (hG w hw0 hw1) hc hy₀ ⟨h₁, h₂⟩ hw
  have key (t : ℝ) : t • y₀ + (1 - t) • y₀ = y₀ := by
    rw [← add_smul, add_sub_cancel, one_smul]
  have a₁ := hw.1
  have a₂ := h₀.1
  rw [key] at a₁ a₂
  rw [e₁]
  exact hΓ.inner_eq_of_weights hw1 hhalf.2 a₁ hw.2 a₂ h₀.2

end MonotonePairs

section Measure

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]





theorem exists_split_mean {μ : Measure H} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {C : Set H} (hC : Convex ℝ C) (hCc : IsClosed C) (hμC : ∀ᵐ y ∂μ, y ∈ C) {y₀ : H} {δ : ℝ}
    (hpos : 0 < μ (Metric.ball y₀ δ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∃ c ∈ C, ∃ z, ‖z - y₀‖ ≤ δ ∧
      ∫ y, y ∂μ = (1 - ε) • c + ε • z := by
  have hBm : MeasurableSet (Metric.ball y₀ δ) := Metric.isOpen_ball.measurableSet
  set b : ℝ := μ.real (Metric.ball y₀ δ) with hb
  have hb0 : 0 < b := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  have hb1 : b ≤ 1 := measureReal_le_one
  set z : H := ⨍ y in Metric.ball y₀ δ, y ∂μ with hz
  have hzC : z ∈ C :=
    hC.set_average_mem hCc hpos.ne' (measure_ne_top μ _) (ae_restrict_of_ae hμC)
      hint.integrableOn
  have hzB : z ∈ Metric.closedBall y₀ δ :=
    (convex_closedBall y₀ δ).set_average_mem Metric.isClosed_closedBall hpos.ne'
      (measure_ne_top μ _)
      ((ae_restrict_mem hBm).mono fun y hy ↦ Metric.ball_subset_closedBall hy) hint.integrableOn
  have hzint : ∫ y in Metric.ball y₀ δ, y ∂μ = b • z := by
    rw [hz, setAverage_eq, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]
  have hsum : ∫ y in Metric.ball y₀ δ, y ∂μ + ∫ y in (Metric.ball y₀ δ)ᶜ, y ∂μ = ∫ y, y ∂μ :=
    integral_add_compl hBm hint
  refine ⟨b / 2, by positivity, by linarith, ?_⟩
  by_cases h0 : μ (Metric.ball y₀ δ)ᶜ = 0
  · have hc0 : ∫ y in (Metric.ball y₀ δ)ᶜ, y ∂μ = 0 := setIntegral_measure_zero _ h0
    have hb1' : b = 1 := by
      rw [hb, measureReal_def, (prob_compl_eq_zero_iff hBm).1 h0, ENNReal.toReal_one]
    refine ⟨z, hzC, z, mem_closedBall_iff_norm.1 hzB, ?_⟩
    rw [← hsum, hzint, hc0, add_zero, hb1', ← add_smul]
    congr 1
    ring
  · set m₁ : H := ⨍ y in (Metric.ball y₀ δ)ᶜ, y ∂μ with hm₁
    have hm₁C : m₁ ∈ C :=
      hC.set_average_mem hCc h0 (measure_ne_top μ _) (ae_restrict_of_ae hμC) hint.integrableOn
    have hbc : μ.real (Metric.ball y₀ δ)ᶜ = 1 - b := probReal_compl_eq_one_sub hBm
    have hbc0 : 0 < 1 - b := by
      rw [← hbc]
      exact ENNReal.toReal_pos h0 (measure_ne_top μ _)
    have hcint : ∫ y in (Metric.ball y₀ δ)ᶜ, y ∂μ = (1 - b) • m₁ := by
      rw [hm₁, setAverage_eq, hbc, smul_smul, mul_inv_cancel₀ hbc0.ne', one_smul]
    have hden : 0 < 1 - b / 2 := by linarith
    refine ⟨((1 - b) / (1 - b / 2)) • m₁ + ((b / 2) / (1 - b / 2)) • z,
      hC hm₁C hzC (div_nonneg hbc0.le hden.le) (div_nonneg (by positivity) hden.le) ?_, z,
      mem_closedBall_iff_norm.1 hzB, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hden.ne']
      ring
    · have e₁ : (1 - b / 2) * ((1 - b) / (1 - b / 2)) = 1 - b := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden.ne']
      have e₂ : (1 - b / 2) * (b / 2 / (1 - b / 2)) = b / 2 := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden.ne']
      rw [← hsum, hzint, hcint, smul_add, smul_smul, smul_smul, e₁, e₂, add_assoc, ← add_smul,
        add_halves, add_comm]

namespace MonotonePairs

variable {Γ : Set (H × H)} {y₀ y₁ : H}





theorem inner_le_of_mean (hΓ : MonotonePairs Γ) {μ : Measure H} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {C : Set H} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hμC : ∀ᵐ y ∂μ, y ∈ C) (hy₀ : y₀ ∈ μ.support) {U : H} {B₀ p : ℝ}
    (hV : (∫ y, y ∂μ, U) ∈ Γ) (hU : ‖U‖ ≤ B₀)
    (hG : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ c ∈ C,
      ∃ u', ‖u'‖ ≤ B₀ ∧ ((1 - ε) • c + ε • y₁, u') ∈ Γ ∧ ⟪y₁ - y₀, u'⟫ = p) :
    ⟪y₁ - y₀, U⟫ ≤ p := by
  have hB₀ : 0 ≤ B₀ := (norm_nonneg U).trans hU
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hden : 0 < 2 * B₀ + 1 := by positivity
  have hδ0 : 0 < η / (2 * B₀ + 1) := by positivity
  have hpos : 0 < μ (Metric.ball y₀ (η / (2 * B₀ + 1))) :=
    (Measure.mem_support_iff_forall y₀).1 hy₀ _ (Metric.ball_mem_nhds y₀ hδ0)
  obtain ⟨ε, hε0, hε1, c, hc, z, hz, hmean⟩ := exists_split_mean hint hC hCc hμC hpos
  obtain ⟨u', hu', hmem, hp⟩ := hG ε hε0 (by linarith) c hc
  rw [hmean] at hV
  have h := hΓ.inner_le_of_split hε0 hV hmem hz hU hu'
  rw [hp] at h
  have hsmall : 2 * B₀ * (η / (2 * B₀ + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  linarith





theorem exists_inner_eq_of_mean (hΓ : MonotonePairs Γ) {C : Set H} (hC : Convex ℝ C)
    (hCc : IsClosed C) (hy₀ : y₀ ∈ C) {B₀ : ℝ}
    (hG : ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ C,
      ∃ u, ‖u‖ ≤ B₀ ∧ (w • c + (1 - w) • y₀, u) ∈ Γ ∧ (w • c + (1 - w) • y₁, u) ∈ Γ) :
    ∃ p : ℝ, ∀ (μ : Measure H) [IsProbabilityMeasure μ], Integrable id μ →
      (∀ᵐ y ∂μ, y ∈ C) → y₀ ∈ μ.support → y₁ ∈ μ.support → ∀ U, (∫ y, y ∂μ, U) ∈ Γ →
      ‖U‖ ≤ B₀ → ⟪y₁ - y₀, U⟫ = p := by
  have hG' : ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ C,
      ∃ u, (w • c + (1 - w) • y₀, u) ∈ Γ ∧ (w • c + (1 - w) • y₁, u) ∈ Γ := by
    intro w hw0 hw1 c hc
    obtain ⟨u, -, h⟩ := hG w hw0 hw1 c hc
    exact ⟨u, h⟩
  obtain ⟨p, hp⟩ := hΓ.exists_inner_eq hC hy₀ hG'
  refine ⟨p, fun μ _ hint hμC hs₀ hs₁ U hV hU ↦ le_antisymm ?_ ?_⟩
  · refine hΓ.inner_le_of_mean hint hC hCc hμC hs₀ hV hU fun ε hε0 hε1 c hc ↦ ?_
    obtain ⟨u, hu, h₀, h₁⟩ := hG (1 - ε) (by linarith) (by linarith) c hc
    have hpu := hp (1 - ε) (by linarith) (by linarith) c hc u h₀ h₁
    rw [sub_sub_cancel] at h₁
    exact ⟨u, hu, h₁, hpu⟩
  · have h : ⟪y₀ - y₁, U⟫ ≤ -p := by
      refine hΓ.inner_le_of_mean hint hC hCc hμC hs₁ hV hU fun ε hε0 hε1 c hc ↦ ?_
      obtain ⟨u, hu, h₀, h₁⟩ := hG (1 - ε) (by linarith) (by linarith) c hc
      have hpu := hp (1 - ε) (by linarith) (by linarith) c hc u h₀ h₁
      rw [sub_sub_cancel] at h₀
      refine ⟨u, hu, h₀, ?_⟩
      rw [← neg_sub y₁ y₀, inner_neg_left, hpu]
    rw [← neg_sub y₁ y₀, inner_neg_left] at h
    linarith

end MonotonePairs

end Measure

section Covariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem featureCovariance_apply_eq_zero_of_ae_const {U : Ω → H} (hU : MemLp U 2 P) {d : H}
    {p : ℝ} (h : ∀ᵐ ω ∂P, ⟪d, U ω⟫ = p) : featureCovariance P U d = 0 := by
  have hint : Integrable U P := hU.integrable (by norm_num)
  refine ext_inner_right ℝ fun z ↦ ?_
  have e₁ : (fun ω ↦ ⟪U ω, d⟫ * ⟪U ω, z⟫) =ᵐ[P] fun ω ↦ p * ⟪U ω, z⟫ := by
    filter_upwards [h] with ω hω
    rw [real_inner_comm, hω]
  have e₂ (x : H) : (∫ ω, ⟪U ω, x⟫ ∂P) = ⟪∫ ω, U ω ∂P, x⟫ := by
    rw [real_inner_comm x (∫ ω, U ω ∂P), ← integral_inner hint x]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm x (U ω))
  have e₃ : ⟪∫ ω, U ω ∂P, d⟫ = p := by
    rw [← e₂]
    have : (fun ω ↦ ⟪U ω, d⟫) =ᵐ[P] fun _ ↦ p := by
      filter_upwards [h] with ω hω
      rw [real_inner_comm, hω]
    rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
  rw [inner_zero_left, Intervention.inner_featureCovariance hU, integral_congr_ae e₁,
    integral_const_mul, e₂, e₃, sub_self]

end Covariance

end CovarianceLoss.TransportRegion
