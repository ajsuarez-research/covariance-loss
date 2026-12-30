import CovarianceLoss.NormalCompletion.TailWidth
import CovarianceLoss.GaussianInterval.HighLevelLimit
import CovarianceLoss.GaussianInterval.PairedQuantile












namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Fill

variable {Ω : Type*} {T Y : Ω → ℝ} {μ : Ω → ProbabilityMeasure ℝ} {u₀ : ℝ}

 
noncomputable def filledCentre (T Y : Ω → ℝ) (μ : Ω → ProbabilityMeasure ℝ) (u₀ : ℝ) (ω : Ω)
    (u : ℝ) : ℝ :=
  if u ≤ u₀ then T ω else Y ω + lawMidpoint (μ ω : Measure ℝ) u



noncomputable def filledRadius (μ : Ω → ProbabilityMeasure ℝ) (u₀ : ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  if u ≤ u₀ then |centralQuantile u| else |lawHalfWidth (μ ω : Measure ℝ) u|

variable [MeasurableSpace Ω]

theorem measurable_filledCentre (hT : Measurable T) (hY : Measurable Y) (hμ : Measurable μ)
    (u₀ : ℝ) : Measurable (Function.uncurry (filledCentre T Y μ u₀)) := by
  have h1 : Measurable fun x : Ω × ℝ => lawMidpoint (μ x.1 : Measure ℝ) x.2 :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2)
      (f := fun x : Ω × ℝ => (μ x.1, x.2)) measurable_lawMidpoint
      ((hμ.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) (hT.comp measurable_fst)
    ((hY.comp measurable_fst).add h1)

theorem measurable_filledRadius (hμ : Measurable μ) (u₀ : ℝ) :
    Measurable (Function.uncurry (filledRadius μ u₀)) := by
  have h1 : Measurable fun x : Ω × ℝ => lawHalfWidth (μ x.1 : Measure ℝ) x.2 :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2)
      (f := fun x : Ω × ℝ => (μ x.1, x.2)) measurable_lawHalfWidth
      ((hμ.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (continuous_abs.measurable.comp (measurable_centralQuantile.comp measurable_snd))
    (continuous_abs.measurable.comp h1)

omit [MeasurableSpace Ω] in
 
theorem lintegral_sq_filledRadius_le (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) {ω : Ω}
    (hω : μ ω ∈ completable) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (filledRadius μ u₀ ω u ^ 2) ≤ 1 := by
  have hd : Disjoint (Ioc 0 u₀) (Ioo u₀ 1) := disjoint_left.2
    fun u (h1 : u ∈ Ioc 0 u₀) (h2 : u ∈ Ioo u₀ 1) => absurd h1.2 (not_le.2 h2.1)
  rw [← lintegral_sq_centralQuantile, ← Ioc_union_Ioo_eq_Ioo hu₀.1.le hu₀.2,
    lintegral_union measurableSet_Ioo hd, lintegral_union measurableSet_Ioo hd]
  refine add_le_add (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_)) ?_
  · rw [filledRadius, ite_eq_left hu.2, sq_abs]
  · refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_))
      (lintegral_sq_lawHalfWidth_le_normal hω hu₀)
    rw [filledRadius, ite_eq_right (not_le.2 hu.1), sq_abs]

end Fill

section RandomLaw

variable {Ω : Type*} [MeasurableSpace Ω] {R₀ : Measure Ω} [IsProbabilityMeasure R₀] {T Y : Ω → ℝ}
  {μ : Ω → ProbabilityMeasure ℝ} {u₀ : ℝ}

omit [IsProbabilityMeasure R₀] in
 
theorem le_shiftLaw_filled (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {h : ℝ}
    (hcov : ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)), ENNReal.ofReal u ≤ shiftLaw R₀ T h
      {ω | |Y ω + lawMidpoint (μ ω : Measure ℝ) u - h| ≤ lawHalfWidth (μ ω : Measure ℝ) u}) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ENNReal.ofReal u ≤ shiftLaw R₀ T h
      {ω | |filledCentre T Y μ u₀ ω u - h| ≤ filledRadius μ u₀ ω u} := by
  rw [← Ioc_union_Ioo_eq_Ioo hu₀.1.le hu₀.2, ae_restrict_union_iff]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hu₀.2⟩
    refine (shiftLaw_central_interval hT hlaw hu' h).ge.trans (measure_mono fun ω hω => ?_)
    change |filledCentre T Y μ u₀ ω u - h| ≤ filledRadius μ u₀ ω u
    rw [filledCentre, ite_eq_left hu.2, filledRadius, ite_eq_left hu.2]
    exact le_trans hω (le_abs_self _)
  · filter_upwards [hcov, ae_restrict_mem measurableSet_Ioo] with u h1 hu
    refine h1.trans (measure_mono fun ω hω => ?_)
    change |filledCentre T Y μ u₀ ω u - h| ≤ filledRadius μ u₀ ω u
    rw [filledCentre, ite_eq_right (not_le.2 hu.1), filledRadius, ite_eq_right (not_le.2 hu.1)]
    exact le_trans hω (le_abs_self _)



theorem random_law_of_mem_completable (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hT : Measurable T)
    (hY : Measurable Y) (hμ : Measurable μ) (hlaw : R₀.map T = gaussianReal 0 1)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)), ENNReal.ofReal u ≤ shiftLaw R₀ T h
      {ω | |Y ω + lawMidpoint (μ ω : Measure ℝ) u - h| ≤ lawHalfWidth (μ ω : Measure ℝ) u})
    (hG : ∀ᵐ ω ∂R₀, μ ω ∈ completable) :
    ∀ᵐ ω ∂R₀, Y ω = T ω ∧ (μ ω : Measure ℝ) = gaussianReal 0 1 := by
  have hmain := interval_uniqueness (R₀ := R₀) (T := T) (C := filledCentre T Y μ u₀)
    (r := filledRadius μ u₀) hT hlaw (measurable_filledCentre hT hY hμ u₀)
    (measurable_filledRadius hμ u₀)
    (fun ω u => by
      rw [filledRadius]
      split_ifs <;> exact abs_nonneg _)
    (fun h => le_shiftLaw_filled hu₀ hT hlaw (hcov h))
    (fun h => by
      have hp : IsProbabilityMeasure (shiftLaw R₀ T h) := isProbabilityMeasure_shiftLaw hT hlaw h
      have h1 : ∀ᵐ ω ∂(shiftLaw R₀ T h),
          ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (filledRadius μ u₀ ω u ^ 2) ≤ 1 :=
        (withDensity_absolutelyContinuous R₀ _).ae_le
          (hG.mono fun ω hω => lintegral_sq_filledRadius_le hu₀ hω)
      refine (lintegral_mono_ae h1).trans ?_
      rw [lintegral_one, measure_univ])
  filter_upwards [hmain, hG] with ω h1 h2
  have h3 : ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)), Y ω + lawMidpoint (μ ω : Measure ℝ) u = T ω ∧
      lawHalfWidth (μ ω : Measure ℝ) u = centralQuantile u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hu₀.1.le) h1,
      ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
    rw [filledCentre, ite_eq_right (not_le.2 hu2.1), filledRadius, ite_eq_right (not_le.2 hu2.1),
      abs_of_nonneg (lawHalfWidth_nonneg _ ⟨hu₀.1.trans hu2.1, hu2.2⟩)] at hu1
    exact hu1
  have h4 : μ ω = stdNormal := by
    refine eq_stdNormal_of_lintegral_eq h2 hu₀ (lintegral_congr_ae ?_)
    filter_upwards [h3] with u hu
    rw [hu.2]
  have h5 : (μ ω : Measure ℝ) = gaussianReal 0 1 := congrArg _ h4
  refine ⟨?_, h5⟩
  have h6 : ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)), Y ω = T ω := by
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
    have h7 := hu1.1
    rwa [h5, lawMidpoint_gaussianReal ⟨hu₀.1.trans hu2.1, hu2.2⟩, add_zero] at h7
  have h8 : (volume.restrict (Ioo u₀ 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith [hu₀.2]
  have : NeBot (ae (volume.restrict (Ioo u₀ 1))) := ae_neBot.2 h8
  exact h6.exists.choose_spec

end RandomLaw

end CovarianceLoss.NormalCompletion
