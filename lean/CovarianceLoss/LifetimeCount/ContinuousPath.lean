import CovarianceLoss.BergerCorollary.HilbertBrownian
import CovarianceLoss.ExceedanceLimit.HalfLine
import BrownianMotion.Gaussian.BrownianMotion

















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.LocalizedSampling CovarianceLoss.BergerCorollary
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace IsBrownianPath

variable {Ω' H : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H}
  (hB : IsBrownianPath ν S B)

include hB

 
theorem lintegral_enorm_pow_four_lt_top : ∫⁻ ω, ‖B 1 ω‖ₑ ^ (4 : ℝ) ∂ν < ∞ := by
  have hm := hB.measurable_eval 1
  have h1 := centered_of_inner_gaussian (G := (ν.map (B 1)).toProbabilityMeasure)
    (v := fun u => (((1 : ℝ≥0) : ℝ) * ⟪S u, u⟫).toNNReal) fun u => by
      rw [Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) hm]
      exact hB.map_inner_eval 1 u
  rw [Measure.coe_toProbabilityMeasure] at h1
  have h2 : IsGaussian (ν.map (B 1)) := h1.1
  have h3 : MemLp (B 1) 4 ν := (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1
    (IsGaussian.memLp_id _ 4 (by norm_num))
  have h4 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 4) (by norm_num) (by norm_num)
    h3.eLpNorm_lt_top
  simpa using h4

 
theorem lintegral_edist_pow_four (s t : ℝ≥0) : ∫⁻ ω, edist (B s ω) (B t ω) ^ (4 : ℝ) ∂ν =
    (∫⁻ ω, ‖B 1 ω‖ₑ ^ (4 : ℝ) ∂ν) * edist s t ^ (2 : ℝ) := by
  wlog h : s ≤ t generalizing s t
  · rw [edist_comm s t, ← this t s (le_of_not_ge h)]
    simp only [edist_comm]
  have hδ : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast h)
  have hm1 : Measurable fun ω => B t ω - B s ω := (hB.measurable_eval t).sub (hB.measurable_eval s)
  have hm2 : Measurable fun ω => √((t : ℝ) - s) • B 1 ω := (hB.measurable_eval 1).const_smul _
  have hF : Measurable fun z : H => ‖z‖ₑ ^ (4 : ℝ) := by fun_prop
  have h1 := lintegral_map (μ := ν) hF hm1
  rw [hB.map_increment h, lintegral_map hF hm2] at h1
  have h2 : ‖√((t : ℝ) - s)‖ₑ ^ (4 : ℝ) = edist s t ^ (2 : ℝ) := by
    have h3 : edist s t = ENNReal.ofReal ((t : ℝ) - s) := by
      rw [edist_comm, edist_dist, NNReal.dist_eq, abs_of_nonneg hδ]
    rw [h3, Real.eNorm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hδ (by norm_num), Real.rpow_two]
    congr 1
    rw [show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, Real.sq_sqrt hδ]
  calc ∫⁻ ω, edist (B s ω) (B t ω) ^ (4 : ℝ) ∂ν = ∫⁻ ω, ‖B t ω - B s ω‖ₑ ^ (4 : ℝ) ∂ν := by
        simp only [edist_comm (B s _), eDist_eq_eNorm_sub]
    _ = ∫⁻ ω, ‖√((t : ℝ) - s) • B 1 ω‖ₑ ^ (4 : ℝ) ∂ν := h1.symm
    _ = ∫⁻ ω, ‖B 1 ω‖ₑ ^ (4 : ℝ) * edist s t ^ (2 : ℝ) ∂ν := by
        refine lintegral_congr fun ω => ?_
        rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2, mul_comm]
    _ = _ := lintegral_mul_const _ (hF.comp (hB.measurable_eval 1))

omit [IsProbabilityMeasure ν] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem congr {B' : ℝ≥0 → Ω' → H} (hm : Measurable (Function.uncurry B'))
    (h : ∀ t, B' t =ᵐ[ν] B t) : IsBrownianPath ν S B' where
  measurable := hm
  zero := by
    filter_upwards [h 0, hB.zero] with ω h1 h2
    rw [h1, h2]
  indep n τ hτ := (hB.indep n τ hτ).congr fun i => by
    filter_upwards [h (τ i.succ), h (τ i.castSucc)] with ω h1 h2
    rw [h1, h2]
  increment s t hst u := by
    rw [← hB.increment s t hst u]
    refine Measure.map_congr ?_
    filter_upwards [h s, h t] with ω h1 h2
    rw [h1, h2]



theorem exists_continuous : ∃ B' : ℝ≥0 → Ω' → H, IsBrownianPath ν S B' ∧
    (∀ t, B' t =ᵐ[ν] B t) ∧ ∀ ω, Continuous fun t => B' t ω := by
  set M := (∫⁻ ω, ‖B 1 ω‖ₑ ^ (4 : ℝ) ∂ν).toNNReal with hM
  have hM' : (M : ℝ≥0∞) = ∫⁻ ω, ‖B 1 ω‖ₑ ^ (4 : ℝ) ∂ν :=
    ENNReal.coe_toNNReal hB.lintegral_enorm_pow_four_lt_top.ne
  have hK : IsKolmogorovProcess B ν 4 2 M :=
    .mk_of_secondCountableTopology hB.measurable_eval
      (fun s t => by rw [hB.lintegral_edist_pow_four, hM']) (by norm_num) (by norm_num)
  obtain ⟨Y, hY, hYB, hYc⟩ := exists_modification_holder'
    isCoverWithBoundedCoveringNumber_Ico_nnreal hK.IsAEKolmogorovProcess (fun n => by finiteness)
    zero_lt_one (by norm_num)
  have hc (ω : Ω') : Continuous fun t => Y t ω := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨U, hU, h1⟩ := hYc ω t
    obtain ⟨C, hC⟩ := h1 (1 / 8) (by positivity) (by norm_num)
    exact (hC.continuousOn (by positivity)).continuousAt hU
  exact ⟨Y, hB.congr (measurable_uncurry_of_continuous_of_measurable hc hY) hYB, hYB, hc⟩

end IsBrownianPath

section Existence

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]




theorem exists_continuous_isBrownianPath {S : H →L[ℝ] H} {τ : ℝ} {ι : Type*} (hS : S.IsPositive)
    (b : HilbertBasis ι ℝ H) (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) :
    ∃ B : ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → H, IsBrownianPath brownianSeqLaw S B ∧
      ∀ ω, Continuous fun t => B t ω := by
  obtain ⟨W, hW, hG⟩ := exists_hilbertBrownian hS b hτ
  obtain ⟨B, hB, -, hc⟩ := (isBrownianPath_halfLinePath hW hG).exists_continuous
  exact ⟨B, hB, hc⟩




theorem exists_continuous_isBrownianPath_featureCovariance {E : Type*} [MeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {Φ : E → H} (hi : MemLp Φ 2 P) :
    ∃ B : ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → H, IsBrownianPath brownianSeqLaw (featureCovariance P Φ) B ∧
      ∀ ω, Continuous fun t => B t ω := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal e.orthonormal
  exact exists_continuous_isBrownianPath (featureCovariance_positive P Φ) e
    (featureCovariance_trace e hi)

end Existence

end CovarianceLoss.ExceedanceLimit
