import CovarianceLoss.Intervention.DirectingMeasure
import CovarianceLoss.StationaryPrediction.PredictionMartingale











namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.StationaryPrediction
open CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E]



abbrev IsDirectingMeasure (P : Measure (ℕ → E)) (Q : ∀ n, Kernel (Fin n → E) E)
    (M : Kernel (ℕ → E) E) : Prop :=
  PredictiveLimit P (prefixFiltration E) (fun n ω => Q n (samplePrefix n ω)) M

variable {P : Measure (ℕ → E)} [IsProbabilityMeasure P] {Q : ∀ n, Kernel (Fin n → E) E}
  [∀ n, IsMarkovKernel (Q n)] {M : Kernel (ℕ → E) E} [IsMarkovKernel M] {f : E → ℝ} {C : ℝ}

omit [IsMarkovKernel M] in
theorem stronglyMeasurable_integral_directing (hf : Measurable f) :
    StronglyMeasurable fun ω => ∫ y, f y ∂M ω :=
  hf.stronglyMeasurable.integral_kernel (κ := M)

theorem integrable_integral_directing (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
    Integrable (fun ω => ∫ y, f y ∂M ω) P :=
  integrable_of_abs_le (stronglyMeasurable_integral_directing hf).measurable
    fun _ => abs_integral_le_of_abs_le hC

 
theorem forecast_ae_eq_condExp (h : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) :
    forecast Q f n =ᵐ[P] P[fun ω => ∫ y, f y ∂M ω | prefixFiltration E n] := by
  have hle := (prefixFiltration E).le n
  refine ae_eq_condExp_of_forall_setIntegral_eq hle (integrable_integral_directing hf hC)
    (fun _ _ _ => (integrable_forecast hf hC n).integrableOn) (fun A hA _ => ?_)
      (stronglyMeasurable_forecast hf n).aestronglyMeasurable
  have hreal {κ : Kernel (ℕ → E) E} [IsMarkovKernel κ] {B : Set E} (hB : MeasurableSet B) :
      ((κ ∘ₘ P.restrict A) B).toReal = ∫ ω in A, (κ ω).real B ∂P := by
    rw [Measure.bind_apply hB κ.aemeasurable]
    exact (integral_toReal (κ.measurable_coe hB).aemeasurable
      (ae_of_all _ fun ω => measure_lt_top _ _)).symm
  have h1 : (Q n).comap (samplePrefix n) (measurable_samplePrefix n) ∘ₘ P.restrict A =
      M ∘ₘ P.restrict A := by
    refine Measure.ext fun B hB => ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    rw [hreal hB, hreal hB]
    have h2 := setIntegral_condExp hle (integrable_kernel_real (P := P) (α := M) hB) hA
    rw [← h2]
    exact setIntegral_congr_ae (hle _ hA) ((h.condExp n hB).mono fun ω hω _ => hω)
  have hi {κ : Kernel (ℕ → E) E} [IsMarkovKernel κ] : Integrable f (κ ∘ₘ P.restrict A) :=
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h2 := DirectPosterior.integral_mixture
    (κ := (Q n).comap (samplePrefix n) (measurable_samplePrefix n)) (p := P.restrict A) hi
  have h3 := DirectPosterior.integral_mixture (κ := M) (p := P.restrict A) hi
  exact h2.symm.trans ((congrArg (fun m => ∫ y, f y ∂m) h1).trans h3)

 
theorem ae_tendsto_forecast (h : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q f n ω) atTop (𝓝 (∫ y, f y ∂M ω)) := by
  have h0 : ⨆ n, prefixFiltration E n = (inferInstance : MeasurableSpace (ℕ → E)) :=
    Agreement.Probability.iSup_prefixFiltration E
  have h1 : P[fun ω => ∫ y, f y ∂M ω | ⨆ n, prefixFiltration E n] = fun ω => ∫ y, f y ∂M ω := by
    rw [h0]
    exact condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_integral_directing hf)
      (integrable_integral_directing hf hC)
  filter_upwards [tendsto_ae_condExp (μ := P) (ℱ := prefixFiltration E) fun ω => ∫ y, f y ∂M ω,
    ae_all_iff.2 fun n => forecast_ae_eq_condExp h hf hC n] with ω h2 h3
  rw [h1] at h2
  exact h2.congr fun n => (h3 n).symm

end CovarianceLoss.GeneralGains
