import CovarianceLoss.GaussianInterval.NormalTail
import CovarianceLoss.QuantilePosterior.IndicatorLimit
import CovarianceLoss.SpectralCollapse.GaussianCopula















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.HilbertCoupling CovarianceLoss.HilbertCoupling.QuantileProcess
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology unitInterval

section Path

variable {ρ : ℝ}

theorem continuous_cdf_unifLaw : Continuous (cdf unifLaw) :=
  continuous_cdf_of_nullSingletonClass unifLaw

theorem cdf_unifLaw {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cdf unifLaw x = x := by
  rw [cdf_eq_real, measureReal_def, unifLaw_Iic h1, ENNReal.toReal_ofReal h0]

theorem normalScore_unifLaw {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    normalScore unifLaw x = normalQuantile x := by
  rw [normalScore, cdf_unifLaw h0 h1]

theorem continuous_cdf_row (hρ : |ρ| < 1) (v : ℝ) :
    Continuous (cdf (copulaKernel ρ unifLaw v)) := by
  have := isMarkovKernel_copulaKernel continuous_cdf_unifLaw hρ
  have : NullSingletonClass (copulaKernel ρ unifLaw v) :=
    ⟨fun x => (copulaKernel_equivalent hρ v).2 (measure_singleton x)⟩
  exact continuous_cdf_of_nullSingletonClass _



noncomputable def copulaPath (ρ v : ℝ) : Path :=
  if h : |ρ| < 1 then ⟨fun u => cdf (copulaKernel ρ unifLaw v) u,
    (continuous_cdf_row h v).comp continuous_subtypeVal⟩ else identityPath

theorem copulaPath_apply (hρ : |ρ| < 1) (v : ℝ) (u : I) :
    copulaPath ρ v u = (copulaKernel ρ unifLaw v).real (Iic (u : ℝ)) := by
  have := isMarkovKernel_copulaKernel continuous_cdf_unifLaw hρ
  rw [copulaPath, dite_eq_left hρ, ← cdf_eq_real]
  rfl

theorem copulaPath_of_not (hρ : ¬|ρ| < 1) (v : ℝ) : copulaPath ρ v = identityPath := by
  rw [copulaPath, dite_eq_right hρ]

 
theorem copulaPath_eq (hρ : |ρ| < 1) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {u : I}
    (hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1) : copulaPath ρ v u =
      stdCDF ((normalQuantile u - ρ * normalQuantile v) / √(1 - ρ ^ 2)) := by
  rw [copulaPath_apply hρ, measureReal_def, copulaKernel_Iic continuous_cdf_unifLaw hρ
    (by rwa [cdf_unifLaw hv.1.le hv.2.le]) (by rwa [cdf_unifLaw hu.1.le hu.2.le]),
    normalScore_unifLaw hv.1.le hv.2.le, normalScore_unifLaw hu.1.le hu.2.le,
    ENNReal.toReal_ofReal (stdCDF_pos _).le]

theorem copulaPath_zero (ρ v : ℝ) : copulaPath ρ v 0 = 0 := by
  by_cases hρ : |ρ| < 1
  · have h1 : unifLaw (Iic (0 : ℝ)) = 0 := by rw [unifLaw_Iic zero_le_one, ENNReal.ofReal_zero]
    rw [copulaPath_apply hρ, Set.Icc.coe_zero, measureReal_def,
      (copulaKernel_equivalent hρ v).2 h1, ENNReal.toReal_zero]
  · rw [copulaPath_of_not hρ]
    rfl

theorem copulaPath_one (ρ v : ℝ) : copulaPath ρ v 1 = 1 := by
  by_cases hρ : |ρ| < 1
  · have := isMarkovKernel_copulaKernel continuous_cdf_unifLaw hρ
    have h1 : unifLaw (Iic (1 : ℝ))ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff measurableSet_Iic, unifLaw_Iic le_rfl,
        ENNReal.ofReal_one]
    have h2 : copulaKernel ρ unifLaw v (Iic (1 : ℝ)) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Iic).1 ((copulaKernel_equivalent hρ v).2 h1)
    rw [copulaPath_apply hρ, Set.Icc.coe_one, measureReal_def, h2, ENNReal.toReal_one]
  · rw [copulaPath_of_not hρ]
    rfl

theorem monotone_copulaPath (ρ v : ℝ) : Monotone (copulaPath ρ v) := by
  by_cases hρ : |ρ| < 1
  · have := isMarkovKernel_copulaKernel continuous_cdf_unifLaw hρ
    intro a b hab
    rw [copulaPath_apply hρ, copulaPath_apply hρ]
    exact measureReal_mono (Iic_subset_Iic.2 hab)
  · rw [copulaPath_of_not hρ]
    exact fun a b hab => hab

theorem measurable_copulaPath (ρ : ℝ) : Measurable (copulaPath ρ) := by
  by_cases hρ : |ρ| < 1
  · refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    simp only [copulaPath_apply hρ]
    exact ((copulaKernel ρ unifLaw).measurable_coe measurableSet_Iic).ennreal_toReal
  · have h1 : copulaPath ρ = fun _ => identityPath := funext fun v => copulaPath_of_not hρ v
    rw [h1]
    exact measurable_const

 
theorem integral_copulaPath (ρ : ℝ) (u : I) : ∫ v, copulaPath ρ v u ∂unifLaw = u := by
  by_cases hρ : |ρ| < 1
  · have := isMarkovKernel_copulaKernel continuous_cdf_unifLaw hρ
    simp only [copulaPath_apply hρ, measureReal_def]
    rw [integral_toReal ((copulaKernel ρ unifLaw).measurable_coe measurableSet_Iic).aemeasurable
      (ae_of_all _ fun v => measure_lt_top _ _),
      ← Measure.bind_apply measurableSet_Iic (copulaKernel ρ unifLaw).aemeasurable,
      copulaKernel_invariant continuous_cdf_unifLaw hρ, unifLaw_Iic u.2.2,
      ENNReal.toReal_ofReal u.2.1]
  · simp only [copulaPath_of_not hρ]
    rw [integral_const, probReal_univ, one_smul]
    rfl

end Path

section Limit

theorem normalQuantile_lt {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : p < q) : normalQuantile p < normalQuantile q := by
  by_contra hc
  have h1 := (normalQuantile_le_iff hq.1 hq.2).1 (not_lt.1 hc)
  rw [stdCDF_normalQuantile hp.1 hp.2] at h1
  exact absurd h1 (not_le.2 h)

variable {ρ : ℕ → ℝ}

 
theorem tendsto_copulaPath (hρ : ∀ᶠ i in atTop, |ρ i| < 1) (h1 : Tendsto ρ atTop (𝓝 1)) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (u : I) (hu : v ≠ u) :
    Tendsto (fun i => copulaPath (ρ i) v u) atTop (𝓝 (if v < u then 1 else 0)) := by
  rcases eq_or_lt_of_le u.2.1 with h0 | h0
  · have h2 : u = 0 := Subtype.ext h0.symm
    rw [h2]
    simp only [copulaPath_zero]
    rw [ite_eq_right (not_lt.2 (by simpa using hv.1.le))]
    exact tendsto_const_nhds
  rcases eq_or_lt_of_le u.2.2 with h2 | h2
  · have h3 : u = 1 := Subtype.ext h2
    rw [h3]
    simp only [copulaPath_one]
    rw [ite_eq_left (by simpa using hv.2)]
    exact tendsto_const_nhds
  have hu' : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h0, h2⟩
  have h3 : Tendsto (fun i => normalQuantile u - ρ i * normalQuantile v) atTop
      (𝓝 (normalQuantile u - normalQuantile v)) := by
    simpa using (h1.mul_const (normalQuantile v)).const_sub (normalQuantile u)
  have h4 : Tendsto (fun i => (√(1 - ρ i ^ 2))⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h5 := (Real.continuous_sqrt.tendsto _).comp ((h1.pow 2).const_sub 1)
      simpa [Function.comp_def] using h5
    · exact hρ.mono fun i hi => Real.sqrt_pos.2 (one_sub_sq_pos hi)
  have h5 : ∀ᶠ i in atTop, copulaPath (ρ i) v u =
      stdCDF ((normalQuantile u - ρ i * normalQuantile v) * (√(1 - ρ i ^ 2))⁻¹) :=
    hρ.mono fun i hi => by rw [copulaPath_eq hi hv hu', div_eq_mul_inv]
  refine Tendsto.congr' (h5.mono fun i hi => hi.symm) ?_
  rcases lt_or_gt_of_ne hu with h6 | h6
  · rw [ite_eq_left h6]
    exact tendsto_stdCDF_atTop.comp
      (h3.pos_mul_atTop (sub_pos.2 (normalQuantile_lt hv hu' h6)) h4)
  · rw [ite_eq_right (not_lt.2 h6.le)]
    exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp
      (h3.neg_mul_atTop (sub_neg.2 (normalQuantile_lt hu' hv h6)) h4)

 
theorem indicatorFamily_copulaPath (hρ : ∀ᶠ i in atTop, |ρ i| < 1) (h1 : Tendsto ρ atTop (𝓝 1)) :
    IndicatorFamily fun i => copulaPath (ρ i) where
  measurable i := measurable_copulaPath (ρ i)
  monotone i := monotone_copulaPath (ρ i)
  map_zero i := copulaPath_zero (ρ i)
  map_one i := copulaPath_one (ρ i)
  integral_eq i := integral_copulaPath (ρ i)
  tendsto _ hv u hu := tendsto_copulaPath hρ h1 hv u hu

 
noncomputable def bandwidth (c k : ℝ) (i : ℕ) : ℝ := √(1 - c * (i : ℝ) ^ (-k))

theorem bandwidth_lt_one {c k : ℝ} (hc : 0 < c) {i : ℕ} (hi : 0 < i) : |bandwidth c k i| < 1 := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  rw [bandwidth, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos, one_pow]
  linarith [mul_pos hc (Real.rpow_pos_of_pos hi' (-k))]

theorem tendsto_bandwidth (c : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (bandwidth c k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i : ℕ => (i : ℝ) ^ (-k)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hk).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun i : ℕ => √(1 - c * (i : ℝ) ^ (-k))) atTop (𝓝 √(1 - c * 0)) :=
    (Real.continuous_sqrt.tendsto _).comp ((h1.const_mul c).const_sub 1)
  rwa [mul_zero, sub_zero, Real.sqrt_one] at h2

end Limit

end CovarianceLoss.QuantilePosterior
