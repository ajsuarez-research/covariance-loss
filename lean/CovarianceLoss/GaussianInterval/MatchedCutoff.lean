import CovarianceLoss.GaussianInterval.ScaleCrossing
import CovarianceLoss.GaussianInterval.TriggerVector
import CovarianceLoss.GaussianInterval.UrnHazard
import CovarianceLoss.SpectralCollapse.GaussianCopula












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval.SingleLevel
open scoped ENNReal NNReal Topology

section General

variable {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, 0 < u) {w : ℝ≥0} (hw : 0 < w)

include hw in
theorem gaussianReal_real_Iic_sqrt_mul (b : ℝ) :
    (gaussianReal 0 w).real (Iic (√w * b)) = stdCDF b := by
  have h : (0 : ℝ) < √w := Real.sqrt_pos.2 hw
  rw [measureReal_def, SpectralCollapse.gaussianReal_Iic 0 hw.ne', sub_zero,
    mul_div_cancel_left₀ _ h.ne', ENNReal.toReal_ofReal (stdCDF_pos _).le]

include hβ hw in



theorem exists_matched_level (hne : ¬ ∀ᵐ u ∂β, u = (w : ℝ))
    (hmean : ∫⁻ u, ENNReal.ofReal u ∂β = w) :
    ∃ α₀ ∈ Ioo (0 : ℝ) 1, ∀ α ∈ Ioo (0 : ℝ) 1, ∀ c : ℝ,
      (rootMixture β (gaussianReal 0 1)).real (Iic c) = 1 - α / 2 →
        (α < α₀ → √w * barrier α < c) ∧ (α = α₀ → c = √w * barrier α) ∧
          (α₀ < α → c < √w * barrier α) := by
  obtain ⟨x₀, hx0, heq, hbelow, habove⟩ := exists_scale_crossing hβ hw hne hmean
  have hw0 : (0 : ℝ) < √w := Real.sqrt_pos.2 hw
  have hF : StrictMono fun x => (rootMixture β (gaussianReal 0 1)).real (Iic x) :=
    strictMono_real_Iic fun x y h => rootMixture_Ioo_pos hβ one_ne_zero h
  have hx₀ : (gaussianReal 0 w).real (Iic x₀) = stdCDF (x₀ / √w) := by
    rw [← gaussianReal_real_Iic_sqrt_mul hw, mul_div_cancel₀ _ hw0.ne']
  have hhalf : 1 / 2 < stdCDF (x₀ / √w) := by
    rw [← stdCDF_zero]
    exact strictMono_stdCDF (div_pos hx0 hw0)
  have hone : stdCDF (x₀ / √w) < 1 := stdCDF_lt_one _
  refine ⟨2 * (1 - stdCDF (x₀ / √w)), ⟨by linarith, by linarith⟩, fun α hα c hc => ?_⟩
  have hG : (gaussianReal 0 w).real (Iic (√w * barrier α)) = 1 - α / 2 := by
    rw [gaussianReal_real_Iic_sqrt_mul hw, stdCDF_barrier hα]
  have hb0 : 0 < √w * barrier α := mul_pos hw0 (barrier_pos hα)
  have hGlt : barrier α < x₀ / √w ↔ 1 - α / 2 < stdCDF (x₀ / √w) := by
    rw [← stdCDF_barrier hα, strictMono_stdCDF.lt_iff_lt]
  have hGgt : x₀ / √w < barrier α ↔ stdCDF (x₀ / √w) < 1 - α / 2 := by
    rw [← stdCDF_barrier hα, strictMono_stdCDF.lt_iff_lt]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : x₀ < √w * barrier α := by
      have h2 := hGgt.2 (by linarith)
      rwa [div_lt_iff₀ hw0, mul_comm] at h2
    refine hF.lt_iff_lt.1 ?_
    rw [hc, ← hG]
    exact habove _ h1
  · have h1 : barrier α = x₀ / √w := by
      refine strictMono_stdCDF.injective ?_
      rw [stdCDF_barrier hα]
      linarith
    rw [h1, mul_div_cancel₀ _ hw0.ne']
    refine hF.injective ?_
    rw [hc, heq, hx₀]
    linarith
  · have h1 : √w * barrier α < x₀ := by
      have h2 := hGlt.2 (by linarith)
      rwa [lt_div_iff₀ hw0, mul_comm] at h2
    refine hF.lt_iff_lt.1 ?_
    rw [hc, ← hG]
    exact hbelow _ hb0 h1

end General

section Trigger

variable {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η)

include hκ hη

theorem not_ae_eq_betaMeasure (w : ℝ) : ¬ ∀ᵐ u ∂(betaMeasure κ η), u = w := by
  intro h
  have := isProbabilityMeasureBeta hκ hη
  have h1 : betaMeasure κ η {w} = 0 :=
    betaMeasure_absolutelyContinuous κ η Real.volume_singleton
  have h2 : ∀ᵐ u ∂(betaMeasure κ η), u ∉ ({w} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 h1
  have h3 : ∀ᵐ u ∂(betaMeasure κ η), False := by
    filter_upwards [h, h2] with u h4 h5
    exact h5 h4
  exact (IsProbabilityMeasure.ne_zero (betaMeasure κ η))
    (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h3))

 
theorem exists_matched_level_triggerLaw : ∃ α₀ ∈ Ioo (0 : ℝ) 1, ∀ α ∈ Ioo (0 : ℝ) 1, ∀ c : ℝ,
    (triggerLaw κ η 1).real (Iic c) = 1 - α / 2 →
      (α < α₀ → √(κ / (κ + η)) * barrier α < c) ∧ (α = α₀ → c = √(κ / (κ + η)) * barrier α) ∧
        (α₀ < α → c < √(κ / (κ + η)) * barrier α) := by
  have := isProbabilityMeasureBeta hκ hη
  have h0 : 0 < κ / (κ + η) := by positivity
  have h1 : (((κ / (κ + η)).toNNReal : ℝ≥0) : ℝ) = κ / (κ + η) := Real.coe_toNNReal _ h0.le
  have h2 := lintegral_pow_betaMeasure hκ hη 1
  simp only [pow_one, ascPochhammer_one, Polynomial.eval_X] at h2
  have h3 := exists_matched_level ((Dirichlet.beta_open_interval κ η).mono fun _ h => h.1)
    (Real.toNNReal_pos.2 h0) (not_ae_eq_betaMeasure hκ hη _) h2
  rw [h1] at h3
  exact h3

omit hκ in




theorem exists_matched_level_printed : ∃ α₀ ∈ Ioo (0 : ℝ) 1, ∀ α ∈ Ioo (0 : ℝ) 1, ∀ c : ℝ,
    η * (∫ v in (0 : ℝ)..1, stdCDF (c / √v) * (1 - v) ^ (η - 1)) = 1 - α / 2 →
      (α < α₀ → barrier α / √(1 + η) < c ∧
        2 * stdCDF (barrier α / √(1 + η)) - 1 < 2 * stdCDF c - 1) ∧
      (α = α₀ → c = barrier α / √(1 + η)) ∧
      (α₀ < α → c < barrier α / √(1 + η) ∧
        2 * stdCDF c - 1 < 2 * stdCDF (barrier α / √(1 + η)) - 1) := by
  obtain ⟨α₀, hα₀, h⟩ := exists_matched_level_triggerLaw one_pos hη
  refine ⟨α₀, hα₀, fun α hα c hc => ?_⟩
  rw [← real_Iic_triggerLaw_one hη] at hc
  have h1 : √(1 / (1 + η)) * barrier α = barrier α / √(1 + η) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_mul_eq_div]
  obtain ⟨h2, h3, h4⟩ := h α hα c hc
  rw [h1] at h2 h3 h4
  exact ⟨fun h5 => ⟨h2 h5, by linarith [strictMono_stdCDF (h2 h5)]⟩, h3,
    fun h5 => ⟨h4 h5, by linarith [strictMono_stdCDF (h4 h5)]⟩⟩

omit hκ hη in


theorem matched_cutoff_lt_of_le {α c : ℝ} (h : η = 1 / 4 ∨ η = 1 / 2 ∨ η = 1 ∨ η = 2)
    (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hc : (triggerLaw 1 η 1).real (Iic c) = 1 - α / 2) :
    barrier α / √(1 + η) < c := by
  have hη : 0 < η := by rcases h with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨α₀, hα₀, h1⟩ := exists_matched_level_triggerLaw one_pos hη
  have h2 (α : ℝ) : √(1 / (1 + η)) * barrier α = barrier α / √(1 + η) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_mul_eq_div]
  have := isProbabilityMeasureBeta one_pos hη
  obtain ⟨c', ⟨-, hc'⟩, -⟩ := existsUnique_rootMixture_cutoff
    (Dirichlet.beta_open_interval 1 η) (α := 1 / 20) (by norm_num)
  have h3 := matched_cutoff_lt_95 h hc'
  obtain ⟨-, h4, h5⟩ := h1 (1 / 20) (by norm_num) c' hc'
  rw [h2] at h4 h5
  have h6 : 1 / 20 < α₀ := by
    rcases lt_trichotomy (1 / 20) α₀ with h7 | h7 | h7
    · exact h7
    · exact absurd (h4 h7) h3.ne'
    · exact absurd (h5 h7) (not_lt.2 h3.le)
  rw [← h2]
  exact (h1 α ⟨hα0, by linarith⟩ c hc).1 (hα.trans_lt h6)

end Trigger

end CovarianceLoss.GaussianInterval
