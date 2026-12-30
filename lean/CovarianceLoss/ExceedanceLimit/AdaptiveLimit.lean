import CovarianceLoss.ExceedanceCounts.AdaptiveRules
import CovarianceLoss.ExceedanceLimit.HjortFenstad

















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a₀ : ℝ}
  {R : HarmonicRule E a₀} {P : Measure E} [IsProbabilityMeasure P] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {Ω' : Type*} {m' : MeasurableSpace Ω'}
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω' → H} {p : Seminorm ℝ H}
  {r : ℝ → ℝ → Prop} {a C₀ : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in




theorem tendstoInDistribution_count_opinion (R : HarmonicRule E a₀)
    (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hp : Continuous p)
    (hr : IsLevelRelation r) (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ C₀)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    (hN : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖meanError R Φ P n ω‖) ε ω
        ∂(Measure.infinitePi fun _ : ℕ => P)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (featureVariance P Φ)))) (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (ε : ℝ) ω => ε ^ 2 * ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧
        r ε (p (meanError R Φ P n ω))}.ncard : ℝ)) (𝓝[>] 0)
      (timeOutside p B a) (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have hi : MemLp Φ 2 P := memLp_two_of_norm_le hΦ hb P
  have hcm (n : ℕ) : Measurable fun ω : ℕ → E =>
      ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω) :=
    (((hΦ.integral_kernel (κ := R.opinion n)).sub
      (stronglyMeasurable_empiricalMean hΦ n)).comp_measurable
        (measurable_samplePrefix n)).measurable
  have hsm (n : ℕ) : Measurable (sampleError P Φ n) :=
    (stronglyMeasurable_sampleError hΦ n).measurable
  have he : (fun n ω => sampleError P Φ n ω + (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))) = meanError R Φ P := by
    funext n ω
    rw [meanError, sampleError]
    abel
  have hm (n : ℕ) : Measurable (meanError R Φ P n) := by
    rw [← he]
    exact (hsm n).add (hcm n)
  have hF : HasPathLimit (Measure.infinitePi fun _ : ℕ => P) (meanError R Φ P) ν B := by
    rw [← he]
    exact (hasPathLimit_sampleError (X := fun ω => ω) hB hΦ hi
      (MeasurePreserving.id _)).add hsm hcm hc
  refine tendstoInDistribution_count hB hp hr hm hF (hasSmallTail_of_tendsto_mean hB hm hF ?_) ha
  rw [lintegral_sq_norm_eval_one hB hi]
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      (Measure.infinitePi fun _ : ℕ => P) {ω | ε < ‖meanError R Φ P 0 ω‖}) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal (tendsto_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
    rw [ENNReal.ofReal_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun ε => zero_le)
      fun ε => mul_le_of_le_one_right' prob_le_one
  have h3 := ENNReal.Tendsto.sub hN h1 (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at h3
  refine h3.congr fun ε => ?_
  rw [lintegral_exceedances fun n => (hm n).norm, tsum_eq_zero_add'
    (f := fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ε < ‖meanError R Φ P n ω‖})
    CompleteLattice.summable, mul_add, ENNReal.add_sub_cancel_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

variable {M : Mixture R} {m : ℕ → ℝ}



theorem _root_.CovarianceLoss.Intervention.Mixture.BoundedOperators.tendstoInDistribution_count
    {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {Ψ : E → H₀}
    {L : ℝ} (S : M.BoundedOperators Ψ L) (ha₀ : 0 < a₀) (hbud : M.WithinBudget m)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΨ : StronglyMeasurable Ψ)
    (hb : ∀ y, ‖Ψ y‖ ≤ C₀) (c₀ : H) (T : H₀ →L[ℝ] H)
    (hB : IsBrownianPath ν (featureCovariance P fun y => c₀ + T (Ψ y)) B) (hp : Continuous p)
    (hr : IsLevelRelation r) (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (ε : ℝ) ω => ε ^ 2 * ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧
        r ε (p (meanError R (fun y => c₀ + T (Ψ y)) P n ω))}.ncard : ℝ)) (𝓝[>] 0)
      (timeOutside p B a) (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  tendstoInDistribution_count_opinion R hB hp hr (Mixture.stronglyMeasurable_affine c₀ T hΨ)
    (Mixture.norm_affine_le c₀ T hb) (S.tendstoInMeasure_centering ha₀ hbud hm hΨ hb c₀ T)
    (S.tendsto_sq_mul_lintegral_exceedances ha₀ hbud hm hΨ hb c₀ T) ha



theorem _root_.CovarianceLoss.Intervention.Mixture.tendstoInDistribution_count_of_sqrt_budget
    (M : Mixture R) (ha₀ : 0 < a₀) (hbud : M.WithinBudget m)
    (hm : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ C₀) (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hp : Continuous p)
    (hr : IsLevelRelation r) (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (ε : ℝ) ω => ε ^ 2 * ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧
        r ε (p (meanError R Φ P n ω))}.ncard : ℝ)) (𝓝[>] 0)
      (timeOutside p B a) (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  tendstoInDistribution_count_opinion R hB hp hr hΦ hb
    (tendstoInMeasure_of_tendsto_ae
      (fun n => (Mixture.memLp_centering R hΦ hb n).aestronglyMeasurable)
      (ae_of_all _ (M.tendsto_sqrt_centering_zero ha₀.le hbud hm hΦ hb)))
    (M.tendsto_sq_mul_lintegral_exceedances_of_sqrt_budget ha₀ hbud hm hΦ hb) ha

end CovarianceLoss.ExceedanceLimit
