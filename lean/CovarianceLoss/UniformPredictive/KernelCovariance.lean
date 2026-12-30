import CovarianceLoss.FixedKernel.Rows
import CovarianceLoss.GeneralGains.DirectingMean
import CovarianceLoss.UniformLoss.ThresholdLoss
import CovarianceLoss.UniformPredictive.ContinuousGaussian
import CovarianceLoss.UniformPredictive.LevelIndicator


















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.FixedKernel CovarianceLoss.StationaryPrediction CovarianceLoss.GeneralGains
open CovarianceLoss.DistributionLimit
open scoped ENNReal Topology unitInterval RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {m : Measure E} {α : Kernel E E} {f : E → ℝ} {c : ℝ}

section Levels

 
noncomputable def levelFeature (m : Measure E) (f : E → ℝ) (u : ℝ) (z : E) : ℝ :=
  levelIndicator (m.map f) u (f z)

theorem measurable_levelFeature (hf : Measurable f) (u : ℝ) : Measurable (levelFeature m f u) :=
  (measurable_levelIndicator _ _).comp hf

variable [IsProbabilityMeasure m]

theorem isProbabilityMeasure_map (hf : Measurable f) : IsProbabilityMeasure (m.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

theorem levelFeature_nonneg (hf : Measurable f) (u : ℝ) (z : E) : 0 ≤ levelFeature m f u z :=
  have := isProbabilityMeasure_map (m := m) hf
  levelIndicator_nonneg _ _ _

theorem levelFeature_le_one (hf : Measurable f) (u : ℝ) (z : E) : levelFeature m f u z ≤ 1 :=
  have := isProbabilityMeasure_map (m := m) hf
  levelIndicator_le_one _ _ _

theorem abs_levelFeature_le (hf : Measurable f) (u : ℝ) (z : E) : |levelFeature m f u z| ≤ 1 :=
  abs_le.2 ⟨by linarith [levelFeature_nonneg (m := m) hf u z], levelFeature_le_one hf u z⟩

theorem levelFeature_mono (hf : Measurable f) {u v : ℝ} (h : u ≤ v) (z : E) :
    levelFeature m f u z ≤ levelFeature m f v z :=
  have := isProbabilityMeasure_map (m := m) hf
  levelIndicator_mono _ _ h

theorem integral_levelFeature (hf : Measurable f) (u : I) : ∫ z, levelFeature m f u z ∂m = u := by
  have := isProbabilityMeasure_map (m := m) hf
  have h1 := integral_map (μ := m) hf.aemeasurable
    (measurable_levelIndicator (m.map f) (u : ℝ)).aestronglyMeasurable
  rw [integral_levelIndicator _ u.2.1 u.2.2] at h1
  exact h1.symm

 
theorem levelFeature_ae_eq (hf : Measurable f) (t : ℝ) :
    levelFeature m f (featureLevel m f t) =ᵐ[m] thresholdFeature f t := by
  have := isProbabilityMeasure_map (m := m) hf
  have hi1 : Integrable (levelFeature m f (featureLevel m f t)) m :=
    integrable_of_abs_le (measurable_levelFeature hf _) (abs_levelFeature_le hf _)
  have hm : Measurable (thresholdFeature f t) :=
    (stronglyMeasurable_thresholdFeature hf t).measurable
  have hi2 : Integrable (thresholdFeature f t) m :=
    integrable_of_abs_le hm (norm_thresholdFeature_le f t)
  have h1 : ∫ z, thresholdFeature f t z ∂m = featureLevel m f t :=
    integral_indicator_eq_real (measurableSet_le hf measurable_const) m
  have h2 : ∫ z, levelFeature m f (featureLevel m f t) z ∂m = ∫ z, thresholdFeature f t z ∂m := by
    rw [integral_levelFeature hf, h1]
  rcases (featureLevel m f t).2.2.lt_or_eq with h3 | h3
  · refine (integral_eq_iff_of_ae_le hi1 hi2 (ae_of_all _ fun z => ?_)).1 h2
    refine levelIndicator_le_indicator (m.map f) (t := t) h3 (le_of_eq ?_) (f z)
    exact (map_measureReal_apply hf measurableSet_Iic).symm
  · refine ((integral_eq_iff_of_ae_le hi2 hi1 (ae_of_all _ fun z => ?_)).1 h2.symm).symm
    have h4 : levelFeature m f (featureLevel m f t) z = 1 := levelIndicator_of_one_le _ h3.ge _
    change thresholdFeature f t z ≤ levelFeature m f (featureLevel m f t) z
    rw [h4]
    exact (le_abs_self _).trans (norm_thresholdFeature_le f t z)

end Levels

section Covariance

 
noncomputable def levelCovariance (c : ℝ) (α : Kernel E E) (m : Measure E) (f : E → ℝ)
    (u v : I) : ℝ :=
  c * (∫ y, cellMean α (levelFeature m f u) y * cellMean α (levelFeature m f v) y ∂m - u * v)

 
theorem cellMean_congr (hα : α ∘ₘ m = m) {g g' : E → ℝ} (h : g =ᵐ[m] g') :
    cellMean α g =ᵐ[m] cellMean α g' := by
  rw [← hα] at h
  filter_upwards [Measure.ae_ae_of_ae_comp h] with y hy
  exact integral_congr_ae hy

variable [IsProbabilityMeasure m]

 
theorem levelCovariance_featureLevel (hα : α ∘ₘ m = m) (hf : Measurable f) (s t : ℝ) :
    levelCovariance c α m f (featureLevel m f s) (featureLevel m f t) =
      c * (∫ y, cellMean α (thresholdFeature f s) y * cellMean α (thresholdFeature f t) y ∂m -
        (∫ y, thresholdFeature f s y ∂m) * ∫ y, thresholdFeature f t y ∂m) := by
  have h1 (t : ℝ) : ∫ y, thresholdFeature f t y ∂m = featureLevel m f t :=
    integral_indicator_eq_real (measurableSet_le hf measurable_const) m
  rw [levelCovariance, h1, h1]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [cellMean_congr hα (levelFeature_ae_eq hf s),
    cellMean_congr hα (levelFeature_ae_eq hf t)] with y h2 h3
  rw [h2, h3]

variable [IsMarkovKernel α]



theorem exists_levelGaussian (hα : α ∘ₘ m = m) (hf : Measurable f) (hc : 0 ≤ c) :
    ∃ (P : Measure (I → ℝ)) (Y : I → (I → ℝ) → ℝ),
      IsContinuousGaussian (levelCovariance c α m f) Y P := by
  obtain ⟨a, ha⟩ : ∃ a : I → E → ℝ, a = fun u : I => cellMean α (levelFeature m f u) := ⟨_, rfl⟩
  have hcov (u v : I) : levelCovariance c α m f u v = c * (∫ y, a u y * a v y ∂m - u * v) := by
    rw [levelCovariance, ha]
  have ham (u : I) : Measurable (a u) := by
    rw [ha]
    exact measurable_cellMean (measurable_levelFeature hf _)
  have hab (u : I) (y : E) : |a u y| ≤ 1 := by
    rw [ha]
    exact abs_cellMean_le (abs_levelFeature_le hf _) y
  have hai (u : I) : Integrable (a u) m := integrable_of_abs_le (ham u) (hab u)
  have hmean (u : I) : ∫ y, a u y ∂m = u := by
    rw [ha]
    exact (integral_cellMean hα (measurable_levelFeature hf _) (abs_levelFeature_le hf _)).trans
      (integral_levelFeature hf u)
  have hmul (u v : I) : Integrable (fun y => a u y * a v y) m :=
    integrable_of_abs_le (C := 1) ((ham u).mul (ham v)) fun y => by
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (hab u y) (hab v y) (abs_nonneg _) zero_le_one
  have hmono {u v : I} (h : u ≤ v) (y : E) : a u y ≤ a v y := by
    rw [ha]
    exact integral_mono (integrable_of_abs_le (measurable_levelFeature hf _)
      (abs_levelFeature_le hf _)) (integrable_of_abs_le (measurable_levelFeature hf _)
        (abs_levelFeature_le hf _)) fun z => levelFeature_mono hf h z
  have ha01 (u : I) (y : E) : 0 ≤ a u y := by
    rw [ha]
    exact integral_nonneg fun z => levelFeature_nonneg hf _ z
  have hL (u : I) : MemLp (fun y => a u y - u) 2 m :=
    (memLp_two_of_abs_le (ham u) (hab u)).sub (memLp_const _)
  let φ : I → Lp ℝ 2 m := fun u => √c • (hL u).toLp _
  have hin (u v : I) : ⟪φ u, φ v⟫ = levelCovariance c α m f u v := by
    have h1 : ⟪(hL u).toLp _, (hL v).toLp _⟫ = ∫ y, (a u y - u) * (a v y - v) ∂m := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hL u).coeFn_toLp, (hL v).coeFn_toLp] with y h2 h3
      rw [h2, h3]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have h2 : ∫ y, (a u y - u) * (a v y - v) ∂m = ∫ y, a u y * a v y ∂m - u * v := by
      have h3 (y : E) : (a u y - u) * (a v y - v) =
          a u y * a v y - u * a v y - v * a u y + u * v := by ring
      have h4 : Integrable (fun y => a u y * a v y - u * a v y) m :=
        (hmul u v).sub ((hai v).const_mul _)
      have h5 : Integrable (fun y => a u y * a v y - u * a v y - v * a u y) m :=
        h4.sub ((hai u).const_mul _)
      simp only [h3]
      rw [integral_add h5 (integrable_const _), integral_sub h4 ((hai u).const_mul _),
        integral_sub (hmul u v) ((hai v).const_mul _), integral_const_mul, integral_const_mul,
        hmean, hmean, integral_const, probReal_univ, one_smul]
      ring
    simp only [φ]
    rw [real_inner_smul_left, real_inner_smul_right, h1, h2, ← mul_assoc, Real.mul_self_sqrt hc,
      hcov]
  have hφ (u v : I) : ‖φ u - φ v‖ ^ 2 ≤ c * |(u : ℝ) - v| := by
    have h1 {u v : I} (h : v ≤ u) : ‖φ u - φ v‖ ^ 2 ≤ c * |(u : ℝ) - v| := by
      have h2 : ‖φ u - φ v‖ ^ 2 =
          c * (∫ y, (a u y - a v y) ^ 2 ∂m - ((u : ℝ) - v) ^ 2) := by
        have h3 : ∫ y, (a u y - a v y) ^ 2 ∂m =
            ∫ y, a u y * a u y ∂m - 2 * ∫ y, a u y * a v y ∂m + ∫ y, a v y * a v y ∂m := by
          have h4 (y : E) : (a u y - a v y) ^ 2 =
              a u y * a u y - 2 * (a u y * a v y) + a v y * a v y := by ring
          have h5 : Integrable (fun y => a u y * a u y - 2 * (a u y * a v y)) m :=
            (hmul u u).sub ((hmul u v).const_mul 2)
          simp only [h4]
          rw [integral_add h5 (hmul v v), integral_sub (hmul u u) ((hmul u v).const_mul 2),
            integral_const_mul]
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hin, hin,
          hin, hcov, hcov, hcov, h3]
        ring
      have h4 : ∫ y, (a u y - a v y) ^ 2 ∂m ≤ (u : ℝ) - v := by
        rw [← hmean u, ← hmean v, ← integral_sub (hai u) (hai v)]
        refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) ((hai u).sub (hai v))
          (ae_of_all _ fun y => ?_)
        have h5 : 0 ≤ a u y - a v y := sub_nonneg.2 (hmono h y)
        have h6 : a u y - a v y ≤ 1 := by linarith [ha01 v y, (le_abs_self _).trans (hab u y)]
        change (a u y - a v y) ^ 2 ≤ a u y - a v y
        nlinarith
      rw [h2, abs_of_nonneg (sub_nonneg.2 (show (v : ℝ) ≤ u from h))]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((u : ℝ) - v)]) hc
    rcases le_total v u with h | h
    · exact h1 h
    · rw [norm_sub_rev, abs_sub_comm]
      exact h1 h
  obtain ⟨P, Y, hY⟩ := exists_isContinuousGaussian hφ
  exact ⟨P, Y, (funext fun u => funext fun v => hin u v : (fun u v => ⟪φ u, φ v⟫) =
    levelCovariance c α m f) ▸ hY⟩

end Covariance

section Directing

variable [StandardBorelSpace E] {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {Q : ∀ n, Kernel (Fin n → E) E} {M : Kernel (ℕ → E) E} [∀ n, IsMarkovKernel (Q n)]
  [IsMarkovKernel M] [IsMarkovKernel α]

 
theorem ae_comp_directing (hM : IsDirectingMeasure P Q M)
    (h : ∀ n, ∀ᵐ ω ∂P, α ∘ₘ Q n (samplePrefix n ω) = Q n (samplePrefix n ω)) :
    ∀ᵐ ω ∂P, α ∘ₘ M ω = M ω := by
  obtain ⟨C, hC⟩ : ∃ C, C = generateSetAlgebra (MeasurableSpace.countableGeneratingSet E) :=
    ⟨_, rfl⟩
  have hCc : C.Countable :=
    hC ▸ countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hCg : MeasurableSpace.generateFrom C = ‹MeasurableSpace E› := by
    rw [hC, generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hCm (A : Set E) (hA : A ∈ C) : MeasurableSet A :=
    hCg ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hCp : IsPiSystem C := hC ▸ isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
  have h1 : ∀ A ∈ C, ∀ᵐ ω ∂P, (α ∘ₘ M ω) A = M ω A := by
    intro A hA
    obtain ⟨φ, hφ⟩ : ∃ φ : E → ℝ, φ = A.indicator fun _ => 1 := ⟨_, rfl⟩
    have hφm : Measurable φ := by
      rw [hφ]
      exact measurable_const.indicator (hCm A hA)
    have hφb (y : E) : |φ y| ≤ 1 := by
      rw [hφ]
      exact norm_indicator_one_le A y
    filter_upwards [ae_tendsto_forecast hM hφm hφb,
      ae_tendsto_forecast hM (measurable_cellMean (K := α) hφm) (abs_cellMean_le hφb),
      ae_all_iff.2 h] with ω h2 h3 h4
    have h5 : ∫ y, cellMean α φ y ∂M ω = ∫ y, φ y ∂M ω :=
      tendsto_nhds_unique (h3.congr fun n => integral_cellMean (h4 n) hφm hφb) h2
    have h6 (y : E) : cellMean α φ y = (α y).real A := by
      rw [cellMean, hφ]
      exact integral_indicator_eq_real (hCm A hA) _
    have h7 : ∫ y, φ y ∂M ω = (M ω).real A := by
      rw [hφ]
      exact integral_indicator_eq_real (hCm A hA) _
    simp only [h6, h7] at h5
    have h8 : ∫ y, (α y).real A ∂M ω = ((α ∘ₘ M ω) A).toReal := by
      rw [Measure.bind_apply (hCm A hA) α.aemeasurable]
      exact integral_toReal (α.measurable_coe (hCm A hA)).aemeasurable
        (ae_of_all _ fun y => measure_lt_top _ _)
    rw [h8] at h5
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h5
  filter_upwards [(ae_ball_iff hCc).2 h1] with ω hω
  exact ext_of_generate_finite C hCg.symm hCp hω (by rw [measure_univ, measure_univ])

end Directing

end CovarianceLoss.UniformPredictive
