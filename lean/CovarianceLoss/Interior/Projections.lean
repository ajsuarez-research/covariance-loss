import CovarianceLoss.WeakTransport
import CovarianceLoss.GaussianInterval.WassersteinLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology RealInnerProductSpace

section Line

theorem norm_exp_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

 
theorem enorm_charFun_sub_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ‖charFun μ 1 - charFun ν 1‖ₑ ≤ wassersteinTwo μ ν := by
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor
    simp
  have hc : Continuous fun x : ℝ => Complex.exp (x * Complex.I) := by fun_prop
  have hE (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : charFun ρ 1 =
      ∫ p in Ioo (0 : ℝ) 1, Complex.exp (lawQuantile ρ p * Complex.I) := by
    rw [charFun_apply_real]
    conv_lhs => rw [← map_lawQuantile ρ]
    rw [integral_map (measurable_lawQuantile_right ρ).aemeasurable (by fun_prop)]
    simp
  have hI (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable
      (fun p => Complex.exp (lawQuantile ρ p * Complex.I)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Integrable.of_bound
      (hc.measurable.comp (measurable_lawQuantile_right ρ)).aestronglyMeasurable 1
      (ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  have hd : AEStronglyMeasurable (fun p => lawQuantile μ p - lawQuantile ν p)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((measurable_lawQuantile_right μ).sub (measurable_lawQuantile_right ν)).aestronglyMeasurable
  rw [hE μ, hE ν, ← integral_sub (hI μ) (hI ν), wassersteinTwo_eq_eLpNorm]
  calc ‖∫ p in Ioo (0 : ℝ) 1, (Complex.exp (lawQuantile μ p * Complex.I) -
          Complex.exp (lawQuantile ν p * Complex.I))‖ₑ
      ≤ ∫⁻ p in Ioo (0 : ℝ) 1, ‖Complex.exp (lawQuantile μ p * Complex.I) -
          Complex.exp (lawQuantile ν p * Complex.I)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ p in Ioo (0 : ℝ) 1, ‖lawQuantile μ p - lawQuantile ν p‖ₑ := by
        refine lintegral_mono fun p => ?_
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_exp_mul_I_sub_le _ _)
    _ = eLpNorm (fun p => lawQuantile μ p - lawQuantile ν p) 1
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hd]
    _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

end Line

section Vector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H]

 
theorem dist_charFun_le [SecondCountableTopology H] (μ : Measure H) [IsProbabilityMeasure μ]
    {K : ℝ≥0} (hK : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂μ) ≤ K) (s t : H) :
    dist (charFun μ s) (charFun μ t) ≤ (1 + K) * dist s t := by
  have hI (t : H) : Integrable (fun z : H => Complex.exp (⟪z, t⟫ * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 : ‖charFun μ s - charFun μ t‖ₑ ≤ (1 + K) * ‖s - t‖ₑ := by
    rw [charFun_apply, charFun_apply, ← integral_sub (hI s) (hI t)]
    calc ‖∫ z, (Complex.exp (⟪z, s⟫ * Complex.I) - Complex.exp (⟪z, t⟫ * Complex.I)) ∂μ‖ₑ
        ≤ ∫⁻ z, ‖Complex.exp (⟪z, s⟫ * Complex.I) - Complex.exp (⟪z, t⟫ * Complex.I)‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z, (1 + ENNReal.ofReal (‖z‖ ^ 4)) * ‖s - t‖ₑ ∂μ := by
          refine lintegral_mono fun z => ?_
          have h2 : ‖z‖ ≤ 1 + ‖z‖ ^ 4 := by
            nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2 - 1), sq_nonneg ‖z‖, norm_nonneg z]
          have h3 : ‖Complex.exp (⟪z, s⟫ * Complex.I) - Complex.exp (⟪z, t⟫ * Complex.I)‖ ≤
              (1 + ‖z‖ ^ 4) * ‖s - t‖ := by
            refine (norm_exp_mul_I_sub_le _ _).trans ?_
            rw [← inner_sub_right]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h3
      _ = (1 + ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂μ) * ‖s - t‖ₑ := by
          rw [lintegral_mul_const' _ _ (by simp), lintegral_add_left measurable_const]
          simp
      _ ≤ (1 + K) * ‖s - t‖ₑ := by gcongr
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one,
    ENNReal.coe_toReal, toReal_eNorm, toReal_eNorm, ← dist_eq_norm, ← dist_eq_norm] at h2



theorem exists_finset_wassersteinTwo_lt [FiniteDimensional ℝ H] (ν : Measure H)
    [IsProbabilityMeasure ν] (K : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : Finset H, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ μ : Measure H, IsProbabilityMeasure μ →
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂μ) ≤ K →
      (∀ t ∈ T, wassersteinTwo (μ.map fun z => ⟪t, z⟫) (ν.map fun z => ⟪t, z⟫) < δ) →
      wassersteinTwo μ ν < ε := by
  classical
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  by_contra hcon
  push Not at hcon
  set d : ℕ → H := TopologicalSpace.denseSeq H with hd
  have h1 (n : ℕ) := hcon ((Finset.range (n + 1)).image d) ((n : ℝ≥0∞) + 1)⁻¹ (by simp)
  choose μ hμ hK hT hW using h1
  have hone : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h2 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun n => ?_
    simp
  have hproj (ρ : Measure H) (t : H) : charFun ρ t = charFun (ρ.map fun z => ⟪t, z⟫) 1 := by
    have h2 := charFun_map_eq_charFun_map_inner_one (μ := ρ) (Y := id) aemeasurable_id t
    rw [Measure.map_id] at h2
    rw [h2]
    simp only [id_eq, real_inner_comm]
  have hdense (k : ℕ) : Tendsto (fun n => charFun (μ n) (d k)) atTop (𝓝 (charFun ν (d k))) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hone
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have := hμ n
    have hm : Measurable fun z : H => ⟪d k, z⟫ := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ n) hm.aemeasurable).2 inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hm.aemeasurable).2 inferInstance
    rw [eDist_eq_eNorm_sub, hproj (μ n), hproj ν]
    exact (enorm_charFun_sub_le _ _).trans
      (hT n _ (Finset.mem_image_of_mem d (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))).le
  have hequi : Equicontinuous fun n => charFun (μ n) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => (1 + K) * r) ?_ _ fun s t n => ?_
    · have h2 : Continuous fun r : ℝ => (1 + K) * r := by fun_prop
      simpa using h2.tendsto 0
    · have := hμ n
      exact dist_charFun_le (μ n) (hK n) s t
  have hall (t : H) : Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun ν t)) := by
    have h2 : IsClosed {t | Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun ν t))} :=
      hequi.isClosed_setOfPred_tendsto continuous_charFun
    have h3 : range d ⊆ {t | Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun ν t))} := by
      rintro _ ⟨k, rfl⟩
      exact hdense k
    exact h2.closure_subset_iff.2 h3 (TopologicalSpace.denseRange_denseSeq H t)
  let Q : ℕ → ProbabilityMeasure H := fun n => ⟨μ n, hμ n⟩
  let P : ProbabilityMeasure H := ⟨ν, inferInstance⟩
  have hQ : Tendsto Q atTop (𝓝 P) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 hall
  exact absurd (ge_of_tendsto' (tendsto_wassersteinTwo_of_fourth hQ hK) hW) (not_le.2 hε)

end Vector

end CovarianceLoss.Interior
