import CovarianceLoss.EmpiricalWeak
import CovarianceLoss.GeneralGains.AdaptedTails
import CovarianceLoss.GeneralGains.DirectingMean
















namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GeneralGains CovarianceLoss.Intervention
open CovarianceLoss.StationaryPrediction
open scoped Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {Q : ∀ n, Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)] {P : Measure (ℕ → E)}
  [IsProbabilityMeasure P] {M : Kernel (ℕ → E) E} [IsMarkovKernel M]



theorem ae_tendsto_average (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (ω i)) atTop
      (𝓝 (∫ y, f y ∂M ω)) := by
  have h1 : ∀ᵐ ω ∂P, Tendsto (fun n => (P[fun ω => f (ω n) | prefixFiltration E n]) ω) atTop
      (𝓝 (∫ y, f y ∂M ω)) := by
    filter_upwards [ae_tendsto_forecast hM hf hC, ae_all_iff.2 fun n => condExp_draw hf hC (hP n)]
      with ω h2 h3
    exact h2.congr fun n => (h3 n).symm
  have h2 (n : ℕ) : StronglyMeasurable[prefixFiltration E (n + 1)] fun ω : ℕ → E => f (ω n) :=
    (hf.comp ((measurable_pi_apply (Fin.last n)).comp
      (comap_measurable (samplePrefix (n + 1))))).stronglyMeasurable
  have h3 (n : ℕ) : MemLp (fun ω : ℕ → E => f (ω n)) 2 P :=
    .of_bound (hf.comp (measurable_pi_apply n)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  have h4 (n : ℕ) : ∫ ω, f (ω n) ^ 2 ∂P ≤ C ^ 2 := by
    have h5 := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun ω => sq_nonneg (f (ω n)))
      (integrable_const (C ^ 2)) (ae_of_all _ fun ω => sq_le_sq' (abs_le.1 (hC (ω n))).1
        (abs_le.1 (hC (ω n))).2)
    simpa using h5
  have h5 : Summable fun n : ℕ => (∫ ω, f (ω n) ^ 2 ∂P) / ((n : ℝ) + 1) ^ 2 := by
    refine .of_nonneg_of_le (fun n => div_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)) (fun n => ?_) (FixedKernel.summable_one_div_succ_sq.mul_left (C ^ 2))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (h4 n) (sq_nonneg _)
  exact (ae_tendsto_tail_and_average_succ h2 h3 h5 h1).mono fun ω hω => hω.2.2



theorem ae_tendsto_empiricalProbability [TopologicalSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) :
    ∀ᵐ ω ∂P, Tendsto (fun n => empiricalProbability n ω) atTop
      (𝓝 (⟨M ω, inferInstance⟩ : ProbabilityMeasure E)) := by
  refine ae_weak_of_ae_mass fun A hA => ?_
  have h1 (y : E) : |A.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [hy]
  filter_upwards [ae_tendsto_average hP hM (measurable_const.indicator hA.measurableSet) h1]
    with ω hω
  have h2 : ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂M ω = (M ω).real A :=
    integral_indicator_one hA.measurableSet
  rw [h2] at hω
  simp_rw [empiricalProbability_mass _ _ hA.measurableSet]
  exact hω.comp (tendsto_add_atTop_nat 1)

end CovarianceLoss.RefiningStrategies
