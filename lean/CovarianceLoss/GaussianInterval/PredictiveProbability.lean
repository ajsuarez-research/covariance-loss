import CovarianceLoss.GaussianInterval.CrimaldiTheorem
import CovarianceLoss.GaussianInterval.PolishPrediction
import CovarianceLoss.GaussianInterval.Quantile
import CovarianceLoss.GaussianInterval.TailAverages
import CovarianceLoss.GaussianInterval.VectorMartingaleLimit
import CovarianceLoss.GeneralGains.AdaptedTails
































namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology



theorem tail_of_tendsto_succ {d : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∑' k, d (n + k) ^ 2) atTop (𝓝 u)) :
    Summable (fun k => d k ^ 2) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ∑' k, d (n + k) ^ 2) atTop (𝓝 u) := by
  have hs : Summable fun k => d k ^ 2 := by
    obtain ⟨n, hn⟩ := (h.eventually_const_lt hu).exists
    refine (summable_nat_add_iff n).1 ?_
    by_contra h1
    have h2 : ¬Summable fun k => d (n + k) ^ 2 := by simpa only [add_comm n] using h1
    rw [tsum_eq_zero_of_not_summable h2, mul_zero] at hn
    exact lt_irrefl _ hn
  refine ⟨hs, ?_⟩
  have h1 : Tendsto (fun n : ℕ => ∑' k, d (n + k) ^ 2) atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun k => d k ^ 2).congr fun n => tsum_congr fun k => by rw [add_comm]
  have h2 := h.sub h1
  rw [sub_zero] at h2
  exact h2.congr fun n => by ring

section NormalCDF

variable {κ : ℕ → ProbabilityMeasure ℝ}

 
theorem tendsto_real_Iic_of_normal {u : ℝ} (hu : 0 < u)
    (h : Tendsto κ atTop (𝓝 ⟨gaussianReal 0 u.toNNReal, inferInstance⟩)) (z : ℝ) :
    Tendsto (fun n => (κ n : Measure ℝ).real (Set.Iic z)) atTop (𝓝 (stdCDF ((√u)⁻¹ * z))) := by
  have hv : u.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hu).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : (gaussianReal 0 u.toNNReal).real (Set.Iic z) = stdCDF ((√u)⁻¹ * z) := by
    have h2 : (gaussianReal 0 1).map (fun x => √u * x) = gaussianReal 0 u.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.sq_sqrt hu.le, hu.le]
    rw [← h2, map_measureReal_apply (by fun_prop) measurableSet_Iic, stdCDF, cdf_eq_real]
    congr 1
    ext x
    rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Iic, inv_mul_eq_div,
      le_div_iff₀ (Real.sqrt_pos.2 hu), mul_comm]
  rw [← h1]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
      (by rw [frontier_Iic]; exact measure_singleton (μ := gaussianReal 0 u.toNNReal) z))

 
theorem tendsto_real_Icc_of_normal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : Tendsto κ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) :
    Tendsto (fun n => (κ n : Measure ℝ).real
      (Set.Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2)))) atTop
        (𝓝 (1 - α)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := ℝ≥0))
  obtain ⟨z, hz⟩ : ∃ z, z = normalQuantile (1 - α / 2) := ⟨_, rfl⟩
  have h1 : stdCDF z = 1 - α / 2 := hz ▸ stdCDF_normalQuantile (by linarith) (by linarith)
  have hz0 : 0 ≤ z := by
    by_contra! h2
    have h3 := strictMono_stdCDF h2
    have h4 := stdCDF_neg 0
    rw [neg_zero] at h4
    linarith
  have h2 : (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α := by
    rw [gaussianReal_real_Icc 0 one_ne_zero (show -z ≤ z by linarith), NNReal.coe_one,
      Real.sqrt_one, div_one, div_one, sub_zero, sub_zero, stdCDF_neg, h1]
    ring
  rw [← hz, ← h2]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h ?_)
  rw [frontier_Icc (by linarith)]
  exact (Set.toFinite _).measure_zero (gaussianReal 0 1)

end NormalCDF

section Martingale

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m₀} {M V : ℕ → Ω → ℝ} {M' U : Ω → ℝ}





theorem convergesConditionally_of_tail (hM : Martingale M 𝒢 μ) (hM' : Integrable M' μ)
    (hlim : Tendsto (fun n => eLpNorm (M n - M') 1 μ) atTop (𝓝 0))
    (ha : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |M (k + 1) ω - M k ω|) ∂μ ≠ ∞)
    (hU : ∀ᵐ ω ∂μ, 0 < U ω)
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      ∑' k, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (U ω))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) * (M' ω - M n ω))
      (randomNormal 0 U) := by
  have h1 := crimaldi_martingale (U := U) hM.neg hM'.neg ?_ ?_ (hU.mono fun ω h => h.le) ?_
  · refine (congrArg (fun Y => ConvergesConditionally μ (fun n => 𝒢 n) Y (randomNormal 0 U))
      (funext fun n => funext fun ω => ?_)).mp h1
    simp only [Pi.neg_apply]
    ring
  · refine hlim.congr fun n => ?_
    rw [← eLpNorm_neg (f := M n - M')]
    congr 1
    funext ω
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  · refine ne_top_of_le_ne_top ha (lintegral_mono fun ω => iSup_mono fun k =>
      ENNReal.ofReal_le_ofReal ?_)
    simp only [Pi.neg_apply]
    rw [show -M k ω - -M (k + 1) ω = M (k + 1) ω - M k ω by ring]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg _)
  · filter_upwards [hU, hb] with ω h2 h3
    obtain ⟨h4, h5⟩ := tail_of_tendsto_succ (d := fun k => M (k + 1) ω - M k ω) h2 h3
    refine (ENNReal.tendsto_ofReal h5).congr fun n => ?_
    have h6 : Summable fun k => (M (n + k + 1) ω - M (n + k) ω) ^ 2 :=
      ((summable_nat_add_iff n).2 h4).congr fun k => by rw [add_comm k n]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h6]
    congr 1
    refine tsum_congr fun k => ?_
    congr 1
    simp only [Pi.neg_apply]
    ring




theorem convergesConditionally_studentized_of_tail (hM : Martingale M 𝒢 μ) (hM' : Integrable M' μ)
    (hlim : Tendsto (fun n => eLpNorm (M n - M') 1 μ) atTop (𝓝 0))
    (ha : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |M (k + 1) ω - M k ω|) ∂μ ≠ ∞)
    (hU : ∀ᵐ ω ∂μ, 0 < U ω)
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      ∑' k, (M (n + k + 1) ω - M (n + k) ω) ^ 2) atTop (𝓝 (U ω)))
    (hV : ∀ n, StronglyMeasurable[𝒢 n] (V n))
    (hVU : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 (U ω))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) * (M' ω - M n ω) / √(V n ω))
      fun _ => ⟨gaussianReal 0 1, inferInstance⟩ := by
  have h1 := (vectorConditionalLimit_real.2 (convergesConditionally_of_tail hM hM' hlim ha hU
    hb)).known_linear (fun n => 𝒢.le n) (fun n => ((hM'.aestronglyMeasurable.sub
      (hM.integrable n).aestronglyMeasurable).const_mul (√(n : ℝ))).aemeasurable)
    (A := fun n ω => (√(V n ω))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (A' := fun ω => (√(U ω))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (K' := fun _ => ⟨gaussianReal 0 1, inferInstance⟩) (fun n => ?_) ?_ measurable_const ?_
  · refine (congrArg (fun Y => ConvergesConditionally μ (fun n => 𝒢 n) Y _)
      (funext fun n => funext fun ω => ?_)).mp (vectorConditionalLimit_real.1 h1)
    change (√(V n ω))⁻¹ * (√(n : ℝ) * (M' ω - M n ω)) = _
    rw [inv_mul_eq_div]
  · exact ((Real.continuous_sqrt.measurable.comp
      (hV n).measurable).inv.stronglyMeasurable).smul_const _
  · filter_upwards [hU, hVU] with ω h2 h3
    exact (((Real.continuous_sqrt.tendsto _).comp h3).inv₀ (Real.sqrt_pos.2 h2).ne').smul_const _
  · filter_upwards [hU] with ω h2
    refine ProbabilityMeasure.toMeasure_injective ?_
    have h3 : (gaussianReal 0 (U ω).toNNReal).map (fun x => (√(U ω))⁻¹ * x) =
        gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      have h4 : √(U ω) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h2.le, NNReal.coe_one]
      rw [inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']
    rw [ProbabilityMeasure.toMeasure_map]
    exact h3.symm

end Martingale

section Prediction

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E]

 
noncomputable def setUpdate (Q : ℕ → Ω → ProbabilityMeasure E) (A : Set E) (k : ℕ) (ω : Ω) : ℝ :=
  (Q (k + 1) ω : Measure E).real A - (Q k ω : Measure E).real A

 
noncomputable def updateVariance (Q : ℕ → Ω → ProbabilityMeasure E) (A : Set E) (n : ℕ) (ω : Ω) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 * setUpdate Q A k ω ^ 2




structure TailConditions (μ : Measure Ω) (Q : ℕ → Ω → ProbabilityMeasure E) (A : Set E)
    (U : Ω → ℝ) : Prop where
  envelope : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |setUpdate Q A k ω|) ∂μ ≠ ∞
  pos : ∀ᵐ ω ∂μ, 0 < U ω
  tail : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∑' k, setUpdate Q A (n + k) ω ^ 2) atTop
    (𝓝 (U ω))



structure MomentConditions (μ : Measure Ω) (𝒢 : Filtration ℕ m₀)
    (Q : ℕ → Ω → ProbabilityMeasure E) (A : Set E) (U : Ω → ℝ) : Prop where
  envelope : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |setUpdate Q A k ω|) ∂μ ≠ ∞
  pos : ∀ᵐ ω ∂μ, 0 < U ω
  fourth_moments : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ∫ ω, setUpdate Q A k ω ^ 4 ∂μ
  variance : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ =>
    (μ[fun ω => ((k : ℝ) + 1) ^ 2 * setUpdate Q A k ω ^ 2 | 𝒢 k]) ω) atTop (𝓝 (U ω))

variable {μ : Measure Ω} {𝒢 : Filtration ℕ m₀} {Q : ℕ → Ω → ProbabilityMeasure E} {A : Set E}
  {U : Ω → ℝ}

 
theorem TailConditions.tendsto_updateVariance (h : TailConditions μ Q A U) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => updateVariance Q A n ω) atTop (𝓝 (U ω)) := by
  filter_upwards [h.pos, h.tail] with ω h1 h2
  obtain ⟨h3, h4⟩ := tail_of_tendsto_succ (d := fun k => setUpdate Q A k ω) h1 h2
  exact tendsto_average_of_tail h3 h4

theorem stronglyMeasurable_setUpdate (hQ : ∀ n, Measurable[𝒢 n] (Q n)) (hA : MeasurableSet A)
    (k : ℕ) : StronglyMeasurable[𝒢 (k + 1)] (setUpdate Q A k) := by
  have h1 (n : ℕ) : Measurable[𝒢 n] fun ω => (Q n ω : Measure E).real A :=
    ((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp (hQ n))).ennreal_toReal
  exact ((h1 (k + 1)).sub ((h1 k).mono (𝒢.mono k.le_succ) le_rfl)).stronglyMeasurable

theorem abs_setUpdate_le (Q : ℕ → Ω → ProbabilityMeasure E) (A : Set E) (k : ℕ) (ω : Ω) :
    |setUpdate Q A k ω| ≤ 1 :=
  abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

 
theorem MomentConditions.tailConditions [IsProbabilityMeasure μ] (h : MomentConditions μ 𝒢 Q A U)
    (hQ : ∀ n, Measurable[𝒢 n] (Q n)) (hA : MeasurableSet A) : TailConditions μ Q A U := by
  refine ⟨h.envelope, h.pos, ?_⟩
  have hm := stronglyMeasurable_setUpdate hQ hA
  have h1 := GeneralGains.ae_tendsto_tail_and_average_succ (μ := μ) (ℱ := 𝒢) (V := U)
    (Y := fun k ω => ((k : ℝ) + 1) ^ 2 * setUpdate Q A k ω ^ 2)
    (fun k => ((hm k).pow 2).const_mul _) (fun k => ?_) ?_ h.variance
  · filter_upwards [h1] with ω h2
    obtain ⟨h3, h4, -⟩ := h2
    have h5 (k : ℕ) (x : ℝ) : ((k : ℝ) + 1) ^ 2 * x / ((k : ℝ) + 1) ^ 2 = x :=
      mul_div_cancel_left₀ x (by positivity)
    simp only [h5] at h3 h4
    have h6 : Tendsto (fun n : ℕ => ∑' k, setUpdate Q A (n + k) ω ^ 2) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun k => setUpdate Q A k ω ^ 2).congr fun n =>
        tsum_congr fun k => by rw [add_comm]
    have h7 := h4.add h6
    rw [add_zero] at h7
    exact h7.congr fun n => by ring
  · refine MemLp.of_bound (((hm k).pow 2).const_mul _ |>.mono (𝒢.le _)).aestronglyMeasurable
      (((k : ℝ) + 1) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_setUpdate_le Q A k ω)
  · refine h.fourth_moments.congr fun k => ?_
    have h2 : (fun ω => (((k : ℝ) + 1) ^ 2 * setUpdate Q A k ω ^ 2) ^ 2) =
        fun ω => ((k : ℝ) + 1) ^ 4 * setUpdate Q A k ω ^ 4 := by
      funext ω
      ring
    rw [h2, integral_const_mul]
    field_simp

 
theorem stronglyMeasurable_updateVariance (hQ : ∀ n, Measurable[𝒢 n] (Q n)) (hA : MeasurableSet A)
    (n : ℕ) : StronglyMeasurable[𝒢 n] (updateVariance Q A n) :=
  (Finset.stronglyMeasurable_fun_sum (range n) fun k hk => (((stronglyMeasurable_setUpdate hQ hA
    k).mono (𝒢.mono (mem_range.1 hk))).pow 2).const_mul _).const_mul _

end Prediction

section Polish

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → E} {Q : ℕ → Ω → ProbabilityMeasure E} {T : Ω → ProbabilityMeasure E} {A : Set E}
  {U : Ω → ℝ}



theorem predictiveProbability_facts
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A) :
    Martingale (fun n ω => (Q n ω : Measure E).real A) 𝒢 μ ∧
      Integrable (fun ω => (T ω : Measure E).real A) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (Q n ω : Measure E).real A) atTop
        (𝓝 ((T ω : Measure E).real A))) ∧
      Tendsto (fun n => eLpNorm ((fun ω => (Q n ω : Measure E).real A) -
        fun ω => (T ω : Measure E).real A) 1 μ) atTop (𝓝 0) := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hB (x : E) : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hi (ν : ProbabilityMeasure E) :
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂(ν : Measure E) = (ν : Measure E).real A := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have h1 := martingale_predictive_integral_of_polish h hQ hf hB
  have h2 := tendsto_predictive_integral_of_polish h hQ hT hf hB
  simp only [hi] at h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1⟩

namespace TailConditions

 
theorem convergesConditionally (hU : TailConditions μ Q A U)
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A)) (randomNormal 0 U) := by
  obtain ⟨h1, h2, -, h3⟩ := predictiveProbability_facts h hQ hT hA
  exact convergesConditionally_of_tail h1 h2 h3 hU.envelope hU.pos hU.tail




theorem tendsto_cdf (hU : TailConditions μ Q A U)
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A)
    {κ : ℕ → Ω → ProbabilityMeasure ℝ} (hκ : ∀ n, IsCondLaw μ (𝒢 n) (fun ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A)) (κ n)) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, Tendsto (fun n => (κ n ω : Measure ℝ).real (Set.Iic z)) atTop
      (𝓝 (stdCDF ((√(U ω))⁻¹ * z))) := by
  filter_upwards [hU.convergesConditionally h hQ hT hA κ hκ, hU.pos] with ω h1 h2 z
  exact tendsto_real_Iic_of_normal h2 h1 z

variable {V : ℕ → Ω → ℝ}

 
theorem convergesConditionally_studentized (hU : TailConditions μ Q A U)
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A)
    (hV : ∀ n, StronglyMeasurable[𝒢 n] (V n))
    (hVU : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 (U ω))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A) / √(V n ω))
        fun _ => ⟨gaussianReal 0 1, inferInstance⟩ := by
  obtain ⟨h1, h2, -, h3⟩ := predictiveProbability_facts h hQ hT hA
  exact convergesConditionally_studentized_of_tail h1 h2 h3 hU.envelope hU.pos hU.tail hV hVU





theorem tendsto_cdf_studentized (hU : TailConditions μ Q A U)
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A)
    (hV : ∀ n, StronglyMeasurable[𝒢 n] (V n))
    (hVU : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 (U ω)))
    {κ : ℕ → Ω → ProbabilityMeasure ℝ} (hκ : ∀ n, IsCondLaw μ (𝒢 n) (fun ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A) / √(V n ω)) (κ n)) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, Tendsto (fun n => (κ n ω : Measure ℝ).real (Set.Iic z)) atTop
      (𝓝 (stdCDF z)) := by
  filter_upwards [hU.convergesConditionally_studentized h hQ hT hA hV hVU κ hκ] with ω h1 z
  have h2 := tendsto_real_Iic_of_normal (κ := fun n => κ n ω) one_pos
    (by simpa only [Real.toNNReal_one] using h1) z
  rwa [Real.sqrt_one, inv_one, one_mul] at h2




theorem tendsto_credible_interval (hU : TailConditions μ Q A U)
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A)
    (hV : ∀ n, StronglyMeasurable[𝒢 n] (V n))
    (hVU : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 (U ω))) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[{ω | (T ω : Measure E).real A ∈
      Set.Icc ((Q n ω : Measure E).real A - normalQuantile (1 - α / 2) * √(V n ω / n))
        ((Q n ω : Measure E).real A + normalQuantile (1 - α / 2) * √(V n ω / n))}.indicator
          fun _ => (1 : ℝ) | 𝒢 n]) ω) atTop (𝓝 (1 - α)) := by
  obtain ⟨h1, h2, -, -⟩ := predictiveProbability_facts h hQ hT hA
  obtain ⟨z, hz⟩ : ∃ z, z = normalQuantile (1 - α / 2) := ⟨_, rfl⟩
  have hTm : AEMeasurable (fun ω => (T ω : Measure E).real A) μ :=
    h2.aestronglyMeasurable.aemeasurable
  have hQm (n : ℕ) : AEMeasurable (fun ω => (Q n ω : Measure E).real A) μ :=
    (h1.integrable n).aestronglyMeasurable.aemeasurable
  have hVm (n : ℕ) : AEMeasurable (V n) μ := ((hV n).mono (𝒢.le n)).measurable.aemeasurable
  have hSm (n : ℕ) : AEMeasurable (fun ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A) / √(V n ω)) μ :=
    ((hTm.sub (hQm n)).const_mul _).div (Real.continuous_sqrt.measurable.comp_aemeasurable (hVm n))
  choose κ hκ using fun n => exists_isCondLaw (μ := μ) (𝒢.le n) (hSm n)
  have h3 := hU.convergesConditionally_studentized h hQ hT hA hV hVU κ hκ
  have h4 (n : ℕ) (hn : 0 < n) : ∀ᵐ ω ∂μ, 0 < V n ω →
      (μ[{ω | (T ω : Measure E).real A ∈ Set.Icc ((Q n ω : Measure E).real A - z * √(V n ω / n))
        ((Q n ω : Measure E).real A + z * √(V n ω / n))}.indicator fun _ => (1 : ℝ) | 𝒢 n]) ω =
          (κ n ω : Measure ℝ).real (Set.Icc (-z) z) := by
    have hs : MeasurableSet[𝒢 n] {ω | 0 < V n ω} :=
      measurableSet_lt measurable_const (hV n).measurable
    have hc : AEMeasurable (fun ω => z * √(V n ω / n)) μ :=
      (Real.continuous_sqrt.measurable.comp_aemeasurable ((hVm n).div_const _)).const_mul _
    have hE1 : Integrable ({ω | (T ω : Measure E).real A ∈
        Set.Icc ((Q n ω : Measure E).real A - z * √(V n ω / n))
          ((Q n ω : Measure E).real A + z * √(V n ω / n))}.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const _).indicator₀ ((nullMeasurableSet_le ((hQm n).sub hc) hTm).inter
        (nullMeasurableSet_le hTm ((hQm n).add hc)))
    have hE2 : Integrable (((fun ω => √(n : ℝ) *
        ((T ω : Measure E).real A - (Q n ω : Measure E).real A) / √(V n ω)) ⁻¹'
          Set.Icc (-z) z).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const _).indicator₀ ((hSm n).nullMeasurable measurableSet_Icc)
    have h5 := (condExp_indicator hE1 hs).symm.trans ((condExp_congr_ae
      (ae_of_all μ fun ω => ?_)).trans (condExp_indicator hE2 hs))
    · filter_upwards [h5, (hκ n).condExp _ (measurableSet_Icc (a := -z) (b := z))] with ω h6 h7 h8
      rw [Set.indicator_of_mem (show ω ∈ {ω | 0 < V n ω} from h8),
        Set.indicator_of_mem (show ω ∈ {ω | 0 < V n ω} from h8)] at h6
      rw [h6, h7]
    · by_cases h8 : ω ∈ {ω | 0 < V n ω}
      · rw [Set.indicator_of_mem h8, Set.indicator_of_mem h8]
        have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
        have hV' : (0 : ℝ) < √(V n ω) := Real.sqrt_pos.2 h8
        refine Set.indicator_eq_indicator ?_ rfl
        rw [Set.mem_ofPred_eq, ← Set.mem_Icc_iff_abs_le, Set.mem_preimage, Set.mem_Icc, ← abs_le,
          abs_div, abs_mul, abs_of_pos hn', abs_of_pos hV', div_le_iff₀ hV', abs_sub_comm,
          Real.sqrt_div (le_of_lt h8), ← mul_div_assoc, le_div_iff₀ hn', mul_comm]
      · rw [Set.indicator_of_notMem h8, Set.indicator_of_notMem h8]
  rw [← hz]
  filter_upwards [h3, hU.pos, hVU, ae_all_iff.2 fun n => ae_all_iff.2 fun hn : 0 < n => h4 n hn]
    with ω h5 h6 h7 h8
  have h9 := tendsto_real_Icc_of_normal hα0 hα1 h5
  rw [← hz] at h9
  refine h9.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h7.eventually_const_lt h6] with n h10 h11
  exact (h8 n h10 h11).symm





theorem tendsto_cdf_updateVariance (hU : TailConditions μ Q A U)
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : MeasurableSet A)
    {κ : ℕ → Ω → ProbabilityMeasure ℝ} (hκ : ∀ n, IsCondLaw μ (𝒢 n) (fun ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A) / √(updateVariance Q A n ω)) (κ n)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => updateVariance Q A n ω) atTop (𝓝 (U ω))) ∧
      ∀ᵐ ω ∂μ, ∀ z : ℝ, Tendsto (fun n => (κ n ω : Measure ℝ).real (Set.Iic z)) atTop
        (𝓝 (stdCDF z)) :=
  ⟨hU.tendsto_updateVariance, hU.tendsto_cdf_studentized h hQ hT hA
    (stronglyMeasurable_updateVariance (fun n => (hQ n).measurable) hA)
      hU.tendsto_updateVariance hκ⟩

end TailConditions

section SeveralSets

variable {ι : Type*} [Fintype ι] {A : ι → Set E} {U : Ω → Matrix ι ι ℝ}

 
noncomputable def setVector (A : ι → Set E) (ν : ProbabilityMeasure E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => (ν : Measure E).real (A i)

 
theorem setVector_facts
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : ∀ i, MeasurableSet (A i)) :
    Martingale (fun n ω => setVector A (Q n ω)) 𝒢 μ ∧
      Integrable (fun ω => setVector A (T ω)) μ ∧
      Tendsto (fun n => eLpNorm ((fun ω => setVector A (Q n ω)) - fun ω => setVector A (T ω)) 1 μ)
        atTop (𝓝 0) := by
  have h1 (i : ι) := predictiveProbability_facts h hQ hT (hA i)
  exact ⟨martingale_toLp (M := fun i n ω => (Q n ω : Measure E).real (A i)) fun i => (h1 i).1,
    integrable_toLp fun i => (h1 i).2.1, tendsto_eLpNorm_toLp
      (M := fun i n ω => (Q n ω : Measure E).real (A i))
      (fun i n => ((h1 i).1.integrable n).aestronglyMeasurable)
      (fun i => (h1 i).2.1.aestronglyMeasurable) fun i => (h1 i).2.2.2⟩

variable [DecidableEq ι]






theorem vectorConditionalLimit_sets
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : ∀ i, MeasurableSet (A i))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |setUpdate Q (A i) k ω|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance (fun n ω => setVector A (Q n ω)) n ω)
      atTop (𝓝 (U ω))) :
    VectorConditionalLimit μ (fun n => 𝒢 n)
      (fun n ω => √(n : ℝ) • (setVector A (T ω) - setVector A (Q n ω))) (randomVectorNormal U) :=
  vectorConditionalLimit_of_realizedCovariance (setVector_facts h hQ hT hA).1
    (setVector_facts h hQ hT hA).2.1 (setVector_facts h hQ hT hA).2.2 ha hV




theorem ae_tendsto_studentized_sets
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hA : ∀ i, MeasurableSet (A i))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |setUpdate Q (A i) k ω|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance (fun n ω => setVector A (Q n ω)) n ω)
      atTop (𝓝 (U ω))) {κ : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hκ : ∀ n, IsVectorCondLaw μ (𝒢 n) (fun ω => √(n : ℝ) •
      whitening (realizedCovariance (fun n ω => setVector A (Q n ω)) n ω)
        (setVector A (T ω) - setVector A (Q n ω))) (κ n)) :
    ∀ᵐ ω ∂μ, (U ω).PosDef → Tendsto (fun n => κ n ω) atTop
      (𝓝 ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩) :=
  ae_tendsto_studentized_of_posDef (setVector_facts h hQ hT hA).1 (setVector_facts h hQ hT hA).2.1
    (setVector_facts h hQ hT hA).2.2 ha hV hκ

end SeveralSets

end Polish

end CovarianceLoss.GaussianInterval
