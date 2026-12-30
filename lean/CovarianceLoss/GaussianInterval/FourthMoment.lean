import CovarianceLoss.GaussianInterval.QuantileConvergence
import CovarianceLoss.GaussianInterval.Wasserstein
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
def fourthMomentBall (K : ℝ≥0) : Set (ProbabilityMeasure ℝ) :=
  {ν | ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(ν : Measure ℝ) ≤ K}

theorem isClosed_fourthMomentBall (K : ℝ≥0) : IsClosed (fourthMomentBall K) := by
  refine IsSeqClosed.isClosed fun νs ν hνs hν => ?_
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure ℝ)) (μs := fun n => (νs n : Measure ℝ)) (f := fun x : ℝ => x ^ 4)
    (by fun_prop) (fun x => by positivity)
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG
  exact h.trans (liminf_le_of_frequently_le' (Frequently.of_forall hνs))

theorem isCompact_fourthMomentBall (K : ℝ≥0) : IsCompact (fourthMomentBall K) := by
  have hu : Tendsto (fun n : ℕ => K / ((n : ℝ≥0) + 1) ^ 4) atTop (𝓝 0) := by
    refine NNReal.tendsto_coe.mp ?_
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using h1.const_div_atTop (K : ℝ)
  refine (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu
    (fun n => isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) (Or.inl inferInstance)
    ).of_isClosed_subset (isClosed_fourthMomentBall K) fun ν hν n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsub : (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ ⊆
      {x : ℝ | ENNReal.ofReal (((n : ℝ) + 1) ^ 4) ≤ ENNReal.ofReal (x ^ 4)} := by
    intro x hx
    have hlt : (n : ℝ) + 1 < |x| := by
      by_contra hc
      exact hx (abs_le.mp (not_lt.mp hc))
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((n : ℝ) + 1) ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hn.le hlt.le 4
      _ = x ^ 4 := by
        rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
        ring
  have hmarkov := mul_meas_ge_le_lintegral (μ := (ν : Measure ℝ))
    (f := fun x : ℝ => ENNReal.ofReal (x ^ 4)) (by fun_prop) (ENNReal.ofReal (((n : ℝ) + 1) ^ 4))
  have hle : ENNReal.ofReal (((n : ℝ) + 1) ^ 4) *
      (ν : Measure ℝ) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ ≤ K :=
    ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans hν
  rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_div (by positivity)]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), mul_comm]
  convert hle using 2
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1

instance (K : ℝ≥0) : CompactSpace (fourthMomentBall K) :=
  isCompact_iff_compactSpace.mp (isCompact_fourthMomentBall K)

instance (K : ℝ≥0) : SecondCountableTopology (fourthMomentBall K) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (fourthMomentBall K)
  exact inferInstance

theorem upperSemicontinuous_measure_Iic (c : ℝ) :
    UpperSemicontinuous fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ) (Iic c) := by
  intro ν y hy
  exact eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id isClosed_Iic).trans_lt hy)

 
private noncomputable def separating (K : ℝ≥0) (ν : fourthMomentBall K) (j : ℚ × ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ((isClosed_Iic (a := (j.1 : ℝ))).apprSeq j.2 x : ℝ≥0∞)
    ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)

private theorem continuous_separating (K : ℝ≥0) : Continuous (separating K) :=
  continuous_pi fun j => (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
    ((isClosed_Iic (a := (j.1 : ℝ))).apprSeq j.2)).comp continuous_subtypeVal

private theorem measurable_separating (K : ℝ≥0) : Measurable (separating K) := by
  refine Measurable.of_eval fun j => ?_
  have h1 : Measurable fun x : ℝ => ((isClosed_Iic (a := (j.1 : ℝ))).apprSeq j.2 x : ℝ≥0∞) :=
    (((isClosed_Iic (a := (j.1 : ℝ))).apprSeq j.2).continuous.measurable).coe_nnreal_ennreal
  exact (Measure.measurable_lintegral h1).comp (measurable_subtypeVal.comp measurable_subtypeVal)

private theorem injective_separating (K : ℝ≥0) : Function.Injective (separating K) := by
  intro ν ν' h
  have hIic : ∀ q : ℚ, ((ν : ProbabilityMeasure ℝ) : Measure ℝ) (Iic (q : ℝ)) =
      ((ν' : ProbabilityMeasure ℝ) : Measure ℝ) (Iic (q : ℝ)) := by
    intro q
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (isClosed_Iic (a := (q : ℝ)))
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
    have h2 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (isClosed_Iic (a := (q : ℝ)))
      ((ν' : ProbabilityMeasure ℝ) : Measure ℝ)
    have h3 : ∀ n, ∫⁻ x, ((isClosed_Iic (a := (q : ℝ))).apprSeq n x : ℝ≥0∞)
        ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
        ∫⁻ x, ((isClosed_Iic (a := (q : ℝ))).apprSeq n x : ℝ≥0∞)
          ∂((ν' : ProbabilityMeasure ℝ) : Measure ℝ) := fun n => congrFun h (q, n)
    simp only [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have hmeas : ((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((ν' : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine ext_of_generate_finite (⋃ a : ℚ, {Iic (a : ℝ)})
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
      Real.isPiSystem_Iic_rat (fun s hs => ?_) (by simp)
    simp only [mem_iUnion, mem_singleton_iff] at hs
    obtain ⟨q, rfl⟩ := hs
    exact hIic q
  exact Subtype.ext (Subtype.ext hmeas)



instance (K : ℝ≥0) : BorelSpace (fourthMomentBall K) := by
  constructor
  apply le_antisymm
  · have h : Measurable[borel (fourthMomentBall K)]
        fun ν : fourthMomentBall K => ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
      let _ : MeasurableSpace (fourthMomentBall K) := borel _
      have _ : BorelSpace (fourthMomentBall K) := ⟨rfl⟩
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (S := range Iic) (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ))
        isPiSystem_Iic ?_
      rintro _ ⟨c, rfl⟩
      have husc : UpperSemicontinuous fun ν : fourthMomentBall K =>
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ) (Iic c) := fun ν y hy =>
        (continuous_subtypeVal.tendsto ν).eventually (upperSemicontinuous_measure_Iic c ν y hy)
      exact husc.measurable
    intro s hs
    obtain ⟨t, ⟨u, hu, rfl⟩, rfl⟩ := hs
    exact h hu
  · refine MeasurableSpace.generateFrom_le fun U hU => ?_
    have hemb := (continuous_separating K).isClosedEmbedding (injective_separating K)
    obtain ⟨V, hV, rfl⟩ := hemb.isInducing.isOpen_iff.mp hU
    exact measurable_separating K hV.measurableSet

end CovarianceLoss.GaussianInterval
