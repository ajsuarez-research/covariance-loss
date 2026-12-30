import CovarianceLoss.GaussianInterval.VectorMixture
import CovarianceLoss.Interior.BallCoverage
import CovarianceLoss.Interior.VectorLimit
import CovarianceLoss.Intervention.HilbertCoverage













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Residual

variable {E H ι : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def residualMap (b : ι → H) (s : Finset ι) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ∑ j ∈ s, (innerSL ℝ (b j)).smulRight (b j)

theorem residualMap_apply (b : ι → H) (s : Finset ι) (z : H) :
    residualMap b s z = z - ∑ j ∈ s, ⟪b j, z⟫ • b j := by
  simp [residualMap]



theorem featureVariance_residualMap [CompleteSpace H] {Φ : E → H} {q : Measure E}
    [IsProbabilityMeasure q] (hi : MemLp Φ 2 q) {b : ι → H} (hb : Orthonormal ℝ b) (s : Finset ι) :
    featureVariance q (fun y => residualMap b s (Φ y)) =
      featureVariance q Φ - ∑ j ∈ s, featureVariance q fun y => ⟪b j, Φ y⟫ := by
  have h1 (j : ι) (_ : j ∈ s) : Integrable (fun y => ‖⟪b j, Φ y⟫‖ ^ 2) q :=
    (hi.const_inner (𝕜 := ℝ) (b j)).norm.integrable_sq
  have h2 : ∫ y, residualMap b s (Φ y) ∂q = residualMap b s (∫ y, Φ y ∂q) :=
    (residualMap b s).integral_comp_comm (hi.integrable one_le_two)
  simp only [featureVariance]
  rw [h2]
  simp only [residualMap_apply, projection_residual hb]
  rw [integral_sub hi.norm.integrable_sq (integrable_finsetSum s h1), integral_finsetSum s h1,
    Finset.sum_sub_distrib]
  simp only [integral_inner (hi.integrable one_le_two)]
  ring

end Residual

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a B : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

section Measurability

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem stronglyMeasurable_terminalFeature_prod (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable fun p : (Fin n → E) × (ℕ → E) => R.terminalFeature Φ n p.1 p.2 := by
  refine StronglyMeasurable.limUnder fun k => ?_
  have h1 : Measurable fun p : (Fin n → E) × (ℕ → E) => withStart p.1 k p.2 :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply i.val).comp measurable_snd)
  exact (hΦ.integral_kernel (κ := R.future n k)).comp_measurable h1

variable [StandardBorelSpace E] [Nonempty E]

omit [SecondCountableTopology H] in
 
theorem measurable_scaledFeatureLaw (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    Measurable (R.scaledFeatureLaw Φ n) := by
  have hg : Measurable fun p : (Fin n → E) × (ℕ → E) =>
      √n • (R.terminalFeature Φ n p.1 p.2 - ∫ z, Φ z ∂R.opinion n p.1) :=
    (((R.stronglyMeasurable_terminalFeature_prod hΦ n).sub
      ((hΦ.integral_kernel (κ := R.opinion n)).comp_measurable measurable_fst)).const_smul
        √(n : ℝ)).measurable
  refine Measurable.subtype_mk ?_
  have h1 (x : Fin n → E) : (continuation (R.future n) x).map
      ((fun u : H => √n • (u - ∫ z, Φ z ∂R.opinion n x)) ∘ R.terminalFeature Φ n x) =
      ((Kernel.id ×ₖ continuationKernel (R.future n)).map fun p : (Fin n → E) × (ℕ → E) =>
        √n • (R.terminalFeature Φ n p.1 p.2 - ∫ z, Φ z ∂R.opinion n p.1)) x := by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left, continuationKernel_apply]
    rfl
  simp only [h1]
  exact Kernel.measurable _

omit [SecondCountableTopology H] in
 
theorem measurable_normQuantile_scaledFeatureLaw (hΦ : StronglyMeasurable Φ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    Measurable fun x : Fin n → E => normQuantile (R.scaledFeatureLaw Φ n x : Measure H) α := by
  have hm : Measurable fun z : H => ‖z‖ := by fun_prop
  have hiff (x : Fin n → E) (t : ℝ) : normQuantile (R.scaledFeatureLaw Φ n x : Measure H) α ≤ t ↔
      1 - α ≤ normCDF (R.scaledFeatureLaw Φ n x : Measure H) t := normQuantile_le_iff hα t
  refine measurable_of_Iic fun t => ?_
  have h1 : (fun x : Fin n → E => normQuantile (R.scaledFeatureLaw Φ n x : Measure H) α) ⁻¹' Iic t =
      {x | 1 - α ≤ normCDF (R.scaledFeatureLaw Φ n x : Measure H) t} := by
    ext x
    exact hiff x t
  rw [h1]
  refine measurableSet_le measurable_const ?_
  exact ((Measure.measurable_coe (measurableSet_le hm measurable_const)).comp
    (measurable_subtypeVal.comp (R.measurable_scaledFeatureLaw hΦ n))).ennreal_toReal

end Measurability

variable [StandardBorelSpace E] [Nonempty E] (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
  (hB : ∀ y, ‖Φ y‖ ≤ B)

include ha hΦ hB

section Image

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
 
theorem ae_terminalFeature_clm (S : H →L[ℝ] K) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂(continuation (R.future n) x),
      R.terminalFeature (fun z => S (Φ z)) n x y = S (R.terminalFeature Φ n x y) := by
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ (integrable_of_norm_le hΦ hB _)] with y hy
  have h1 := (S.continuous.tendsto _).comp hy
  refine Tendsto.limUnder_eq (h1.congr fun k => ?_)
  exact (S.integral_comp_comm (integrable_of_norm_le hΦ hB _)).symm

omit [SecondCountableTopology K] in


theorem map_clm_scaledFeatureLaw (S : H →L[ℝ] K) (n : ℕ) (x : Fin n → E) :
    (R.scaledFeatureLaw Φ n x : Measure H).map S =
      (R.scaledFeatureLaw (fun y => S (Φ y)) n x : Measure K) := by
  have hSΦ : StronglyMeasurable fun y => S (Φ y) := S.continuous.comp_stronglyMeasurable hΦ
  have hF : Measurable fun u : H => √n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [scaledFeatureLaw, scaledFeatureLaw, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure, Measure.map_map S.measurable
      (hF.comp (R.stronglyMeasurable_terminalFeature hΦ n x).measurable)]
  refine Measure.map_congr ?_
  filter_upwards [R.ae_terminalFeature_clm ha hΦ hB S n x] with y hy
  simp only [Function.comp_apply]
  rw [hy, S.integral_comp_comm (integrable_of_norm_le hΦ hB _), map_smul, map_sub]

end Image

 
theorem integral_norm_sq_scaledFeatureLaw_le (n : ℕ) (x : Fin n → E) :
    ∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ n x : Measure H) ≤ featureVariance (R.opinion n x) Φ := by
  have hi := memLp_two_of_norm_le hΦ hB (R.opinion n x)
  rw [(R.scaledFeature_second ha n x hΦ hi).1]
  have h1 := R.featureLoss_nonneg ha hΦ n x hi
  have h2 : 0 ≤ featureVariance (R.opinion n x) Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  have h3 : (n : ℝ) / (a + n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  nlinarith



theorem integral_norm_sq_residual_le {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b) (s : Finset ι)
    (n : ℕ) (x : Fin n → E) :
    ∫ z, ‖z - ∑ j ∈ s, ⟪b j, z⟫ • b j‖ ^ 2 ∂(R.scaledFeatureLaw Φ n x : Measure H) ≤
      featureVariance (R.opinion n x) Φ -
        ∑ j ∈ s, featureVariance (R.opinion n x) fun y => ⟪b j, Φ y⟫ := by
  have hSΦ : StronglyMeasurable fun y => residualMap b s (Φ y) :=
    (residualMap b s).continuous.comp_stronglyMeasurable hΦ
  have hSB (y : E) : ‖residualMap b s (Φ y)‖ ≤ ‖residualMap b s‖ * B :=
    ((residualMap b s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _))
  rw [← featureVariance_residualMap (memLp_two_of_norm_le hΦ hB _) hb s]
  refine le_trans (le_of_eq ?_) (R.integral_norm_sq_scaledFeatureLaw_le ha hSΦ hSB n x)
  rw [← R.map_clm_scaledFeatureLaw ha hΦ hB, integral_map (residualMap b s).measurable.aemeasurable
    (by fun_prop : Measurable fun z : H => ‖z‖ ^ 2).aestronglyMeasurable]
  simp only [residualMap_apply]

variable {P : Measure E} [IsProbabilityMeasure P] {x : ∀ n, Fin n → E}
  (hC : Tendsto (fun n => traceNorm
    (featureCovariance (R.opinion n (x n)) Φ - featureCovariance P Φ)) atTop (𝓝 0))

include hC



theorem isTightMeasureSet_scaledFeatureLaw :
    IsTightMeasureSet (range fun n => (R.scaledFeatureLaw Φ n (x n) : Measure H)) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] := memLp_two_of_norm_le hΦ hB q
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_orthonormal b.orthonormal
  obtain ⟨hV, hv⟩ := tendsto_featureVariance_of_trace (fun n => hi (R.opinion n (x n))) (hi P) hC
  refine tight_of_projection_tails b.orthonormal
    (fun n => memLp_two_of_fourth (R.scaledFeature_fourth ha n (x n) hΦ hB).1)
    ⟨B ^ 2, Eventually.of_forall fun n => (R.integral_norm_sq_scaledFeatureLaw_le ha hΦ hB n
      (x n)).trans (featureVariance_le_sq hB)⟩ fun c hc => ?_
  obtain ⟨s, hs⟩ := ((featureVariance_trace b (hi P)).eventually
    (lt_mem_nhds (sub_lt_self (featureVariance P Φ) hc))).exists
  have h1 := hV.sub (tendsto_finsetSum s fun j _ => hv (b j))
  refine ⟨s, ?_⟩
  filter_upwards [h1.eventually (gt_mem_nhds (by linarith : featureVariance P Φ -
    ∑ j ∈ s, featureVariance P (fun y => ⟪b j, Φ y⟫) < c))] with n hn
  exact (R.integral_norm_sq_residual_le ha hΦ hB b.orthonormal s n (x n)).trans hn.le






theorem tendsto_scaledFeatureLaw_of_projections {ν : ProbabilityMeasure H}
    (h : ∀ t : H, Tendsto (fun n => (R.scaledFeatureLaw Φ n (x n)).map fun z => ⟪t, z⟫) atTop
      (𝓝 (ν.map fun z => ⟪t, z⟫))) :
    Tendsto (fun n => R.scaledFeatureLaw Φ n (x n)) atTop (𝓝 ν) ∧
      Tendsto (fun n => wassersteinTwo (R.scaledFeatureLaw Φ n (x n) : Measure H) (ν : Measure H))
        atTop (𝓝 0) ∧
      Tendsto (fun n => R.featureLoss Φ n (x n)) atTop
        (𝓝 (featureVariance P Φ - ∫ z, ‖z‖ ^ 2 ∂(ν : Measure H))) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] := memLp_two_of_norm_le hΦ hB q
  obtain ⟨ν', hν', hlim⟩ := limit_of_tight_inner_laws
    (R.isTightMeasureSet_scaledFeatureLaw ha hΦ hB hC) h
  obtain rfl : ν' = ν := eq_of_inner_laws hν'
  have h4 (n : ℕ) := (R.scaledFeature_fourth ha n (x n) hΦ hB).1
  refine ⟨hlim, tendsto_wassersteinTwo_of_fourth hlim h4, ?_⟩
  have hV := (tendsto_featureVariance_of_trace (fun n => hi (R.opinion n (x n))) (hi P) hC).1
  have h5 := ((tendsto_nat_div_add ha).mul hV).sub (tendsto_second_of_fourth hlim h4)
  rw [one_mul] at h5
  refine h5.congr fun n => ?_
  rw [(R.scaledFeature_second ha n (x n) hΦ (hi _)).1]
  ring

omit hC

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology H] ha hB in
 
theorem sqrt_mul_credibleRadius (α : ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    √n * R.credibleRadius Φ α n x = normQuantile (R.scaledFeatureLaw Φ n x : Measure H) α := by
  have h1 : IsProbabilityMeasure ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (R.stronglyMeasurable_terminalFeature hΦ n x).measurable.aemeasurable).2 inferInstance
  rw [credibleRadius_eq_ballRadius hΦ, scaledFeatureLaw_eq_map hΦ,
    normQuantile_map (Real.sqrt_pos.2 (by exact_mod_cast hn))]

omit ha hB in






theorem tendsto_credibleBall_of_ae_tendsto {ν : ProbabilityMeasure H} {γ : Measure H} [IsGaussian γ]
    (hγ : ∫ z, z ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (lawQuantile ((ν : Measure H).map fun z => ‖z‖)) (1 - α))
    (hL : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      R.scaledFeatureLaw Φ n (samplePrefix n ω)) atTop (𝓝 ν))
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) γ) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile (ν : Measure H) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (ENNReal.ofReal (normCDF γ (normQuantile (ν : Measure H) α)))) := by
  have h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => normQuantile (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) α)
        atTop fun _ => normQuantile (ν : Measure H) α :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((R.measurable_normQuantile_scaledFeatureLaw hΦ hα
      n).comp (measurable_samplePrefix n)).aestronglyMeasurable)
      (hL.mono fun ω hω => tendsto_normQuantile hα hc hω)
  have h2 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        fun _ => normQuantile (ν : Measure H) α := by
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    intro ε hε
    refine (h1 ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [R.sqrt_mul_credibleRadius hΦ α hn]
  refine ⟨h2, ((ENNReal.tendsto_ofReal
    (tendsto_measure_norm_le_radius hγ hγ0 hZ h2)).congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ofReal_measureReal]
  congr 1
  ext ω
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [mem_ofPred_eq, credibleBall, norm_smul, Real.norm_of_nonneg hs.le]
  rw [norm_sub_rev]
  exact mul_le_mul_iff_right₀ hs

end HarmonicRule

end CovarianceLoss.GaussianInterval
