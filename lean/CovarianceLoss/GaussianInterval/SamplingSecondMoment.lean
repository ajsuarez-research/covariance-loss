import CovarianceLoss.FixedPartition.BinaryEndpoint
import CovarianceLoss.Intervention.DeficitTrace
import CovarianceLoss.Intervention.HilbertBudget
import CovarianceLoss.SpectralCollapse.StepSampling

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open CovarianceLoss.SpectralCollapse (StepWeights)
open CovarianceLoss.FixedPartition (signFeature fairCoin abs_signFeature_le variance_signFeature)
open scoped Topology

section Perturbation

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]
  {A D : ℕ → Ω → H} {v : ℝ}

 
theorem tendsto_integral_sq_norm_add (hA : ∀ n, MemLp (A n) 2 μ) (hD : ∀ n, MemLp (D n) 2 μ)
    (h1 : Tendsto (fun n => ∫ ω, ‖A n ω‖ ^ 2 ∂μ) atTop (𝓝 v))
    (h2 : Tendsto (fun n => ∫ ω, ‖D n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖A n ω + D n ω‖ ^ 2 ∂μ) atTop (𝓝 v) := by
  have h3 := ((h1.sqrt.mul h2.sqrt).const_mul 2).add h2
  rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero] at h3
  have h4 (n : ℕ) : |∫ ω, ‖A n ω + D n ω‖ ^ 2 ∂μ - ∫ ω, ‖A n ω‖ ^ 2 ∂μ| ≤
      2 * (√(∫ ω, ‖A n ω‖ ^ 2 ∂μ) * √(∫ ω, ‖D n ω‖ ^ 2 ∂μ)) + ∫ ω, ‖D n ω‖ ^ 2 ∂μ := by
    have i1 : Integrable (fun ω => ‖A n ω + D n ω‖ ^ 2) μ :=
      ((hA n).add (hD n)).norm.integrable_sq
    have i2 : Integrable (fun ω => ‖A n ω‖ ^ 2) μ := (hA n).norm.integrable_sq
    have i3 : Integrable (fun ω => ‖D n ω‖ ^ 2) μ := (hD n).norm.integrable_sq
    have i4 : Integrable (fun ω => ‖A n ω‖ * ‖D n ω‖) μ := (hA n).norm.integrable_mul (hD n).norm
    have i5 : Integrable (fun ω => 2 * (‖A n ω‖ * ‖D n ω‖) + ‖D n ω‖ ^ 2) μ :=
      (i4.const_mul 2).add i3
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans ((integral_mono (i1.sub i2).abs i5 fun ω => ?_).trans
      ?_)
    · have h5 := abs_norm_sub_norm_le (A n ω + D n ω) (A n ω)
      rw [add_sub_cancel_left, abs_le] at h5
      have h6 := norm_nonneg (A n ω)
      have h7 := norm_nonneg (A n ω + D n ω)
      change |‖A n ω + D n ω‖ ^ 2 - ‖A n ω‖ ^ 2| ≤ 2 * (‖A n ω‖ * ‖D n ω‖) + ‖D n ω‖ ^ 2
      rw [abs_le]
      constructor <;> nlinarith [h5.1, h5.2]
    · rw [integral_add (i4.const_mul 2) i3, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le (hA n) (hD n))
        zero_le_two) le_rfl
  have h5 := squeeze_zero (fun n => abs_nonneg _) h4 h3
  simpa using ((tendsto_zero_iff_abs_tendsto_zero _).2 h5).add h1

end Perturbation

universe u v w

section Budget

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {a : ℝ} {R : HarmonicRule E a} {M : Mixture R} {Ψ : E → H₀} {B L : ℝ} {m : ℕ → ℝ}




theorem tendsto_integral_sq_norm_opinion_sub (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H) (P : Measure E)
    [IsProbabilityMeasure P] :
    Tendsto (fun n : ℕ => ∫ ω, ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
      ∫ y, (c₀ + T (Ψ y)) ∂P)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 (featureVariance P fun y => c₀ + T (Ψ y))) := by
  set Φ : E → H := fun y => c₀ + T (Ψ y) with hΦd
  have hΦ : StronglyMeasurable Φ := Mixture.stronglyMeasurable_affine c₀ T hΨ
  have hΦB := Mixture.norm_affine_le c₀ T hB
  have hi : MemLp Φ 2 P := memLp_two_of_norm_le hΦ hΦB P
  obtain ⟨C, -, hC, h⟩ := exists_uniform_bound_and_calibrated.{u, v, w} ha B L ‖T‖ hmn
  have h1 := (h E H₀ H R M Ψ c₀ T P hm S hΨ hB le_rfl).1
  have h2 : Tendsto (fun n : ℕ => ∫ ω, ‖√n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 0) := by
    have h3 := hC.pow 2
    rw [zero_pow two_ne_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans (h1 n hn))).1 (h1 n hn)
  have h3 : Tendsto (fun n : ℕ => ∫ ω, ‖√n • (empiricalMean Φ n (samplePrefix n ω) -
      ∫ y, Φ y ∂P)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 (featureVariance P Φ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (integral_sq_norm_empiricalMean_sub hΦ hi hn).symm)
  refine (tendsto_integral_sq_norm_add (memLp_empiricalMean_sub hi)
    (Mixture.memLp_centering R hΦ hΦB) h3 h2).congr fun n => ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [← smul_add, add_comm, sub_add_sub_cancel]

end Budget

section Refresh

variable {a : ℝ} {u : ℕ → ℝ}




theorem tendsto_mul_sampleFactor_of_centering (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n * (StepWeights.ofRefresh ha.le u h0 h1).sampleFactor n) atTop
      (𝓝 1) := by
  have hΦ : StronglyMeasurable signFeature := StronglyMeasurable.of_discrete
  have hB (b : Bool) : ‖signFeature b‖ ≤ 1 := abs_signFeature_le b
  have hi : MemLp signFeature 2 fairCoin := memLp_two_of_norm_le hΦ hB _
  have hv : featureVariance fairCoin signFeature = 1 := by
    rw [featureVariance_eq_variance hi, variance_signFeature]
  have hbud : (Policy.mixture (Weights.const u h0 h1) Policy.refresh fairCoin ha.le).WithinBudget
      fun n => ∑ i ∈ range n, u i := fun n x => by
    exact (Fin.sum_univ_eq_sum_range u n).le
  have h2 := tendsto_integral_sq_norm_opinion_sub
    (Policy.refresh_boundedOperators (Weights.const u h0 h1) fairCoin ha.le hΦ hB) ha hbud hu hΦ hB
    (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) fairCoin
  simp only [zero_add, ContinuousLinearMap.id_apply] at h2
  rw [hv] at h2
  refine h2.congr fun n => ?_
  have h3 := (StepWeights.ofRefresh ha.le u h0 h1).integral_sampleMean_sub_sq fairCoin fairCoin hΦ
    (hi.integrable one_le_two) hi n
  rw [hv, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, mul_one] at h3
  rw [← h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [StepWeights.opinion_ofRefresh, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt n.cast_nonneg]
  rfl

end Refresh

end CovarianceLoss.GaussianInterval
