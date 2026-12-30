import CovarianceLoss.MeasureValuedUrn.Directing
import CovarianceLoss.MeasureValuedUrn.Limits













namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open CovarianceLoss.FixedKernel (normalKernel)
open scoped ENNReal NNReal Topology

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {X : ℕ → Ω → E} {θ : ℝ} {ν : Measure E}
  [IsProbabilityMeasure ν] {R : Kernel E E} {A : Set E} {T : Ω → ProbabilityMeasure E}






theorem IsMeasureValuedUrn.limits (h : IsMeasureValuedUrn μ X θ ν R) (hc : IsCanonical R)
    (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hT : IsDirectedBy μ X T)
    (hp : 0 < ν.real (zeroSet R)ᶜ) (hA : MeasurableSet A) :
    ConvergesConditionally μ (fun n => observedFiltration X hX n)
      (fun n ω => √(n : ℝ) * (predictive θ ν R X A n ω - (T ω : Measure E).real A))
        (randomNormal 0 fun ω => limitVariance ν R A (T ω)) ∧
    ConvergesStably μ (fun n ω => √(n : ℝ) * ((n : ℝ)⁻¹ *
      ∑ i ∈ range n, A.indicator (fun _ => (1 : ℝ)) (X i ω) - predictive θ ν R X A n ω))
        (normalKernel ((measurable_averageVariance ν R hA).comp hT.measurable)) ∧
    ConvergesStably μ (fun n ω => √(n : ℝ) * ((n : ℝ)⁻¹ *
      ∑ i ∈ range n, A.indicator (fun _ => (1 : ℝ)) (X i ω) - (T ω : Measure E).real A))
        (normalKernel ((measurable_binomialVariance hA).comp hT.measurable)) := by
  let := upgradeStandardBorel E
  have h1 := hT.ae_tendsto_empirical hX
  have h2 := hT.isExchangeable hX
  exact ⟨h.convergesConditionally_predictive hc hθ hX h2 hp hT.measurable h1 hA,
    h.convergesStably_average hc hθ hX h2 hp hT.measurable h1 hA,
    h.convergesStably_total hc hθ hX h2 hp hT.measurable h1 hA⟩

 
theorem IsMeasureValuedUrn.ae_directing_zeroSet (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hT : IsDirectedBy μ X T)
    (hν : ν (zeroSet R) = 0) : ∀ᵐ ω ∂μ, (T ω : Measure E) (zeroSet R) = 0 := by
  have hZ := measurableSet_zeroSet R
  have h1 := h.map_eq hc.isFiniteMeasure hθ hX (hT.isExchangeable hX) 0
  rw [hT.map_observation hX 0] at h1
  have h2 := congrArg (fun ρ : Measure E => ρ (zeroSet R)) h1
  simp only [hν] at h2
  rw [Measure.bind_apply hZ (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hZ) hT.measurable] at h2
  exact (lintegral_eq_zero_iff (f := fun ω => Dirichlet.evaluation E (T ω) (zeroSet R))
    ((Kernel.measurable_coe _ hZ).comp hT.measurable)).1 h2

 
theorem IsMeasureValuedUrn.ae_limitVariance_eq (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hT : IsDirectedBy μ X T)
    (hν : ν (zeroSet R) = 0) (A : Set E) : ∀ᵐ ω ∂μ, limitVariance ν R A (T ω) =
      ∫ x in A, (R x).real A ∂(T ω : Measure E) -
        (T ω : Measure E).real A * (T ω : Measure E).real A := by
  filter_upwards [h.ae_directing_zeroSet hc hθ hX hT hν] with ω hω
  have h1 : (T ω : Measure E).real (A ∩ (zeroSet R)ᶜ) = (T ω : Measure E).real A := by
    refine measureReal_congr ?_
    have h2 : ∀ᵐ x ∂(T ω : Measure E), x ∉ zeroSet R := measure_eq_zero_iff_ae_notMem.1 hω
    filter_upwards [h2] with x hx
    exact ⟨fun h3 => h3.1, fun h3 => ⟨h3, hx⟩⟩
  have h3 : ν.real (zeroSet R)ᶜ = 1 := by
    rw [probReal_compl_eq_one_sub (measurableSet_zeroSet R), measureReal_def, hν,
      ENNReal.toReal_zero, sub_zero]
  rw [limitVariance, h1, h3, div_one]



theorem IsMeasureValuedUrn.ae_limitVariance_eq_variance (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hT : IsDirectedBy μ X T)
    (hν : ν (zeroSet R) = 0) (hA : MeasurableSet A) : ∀ᵐ ω ∂μ, limitVariance ν R A (T ω) =
      Var[fun x => (R x).real A; (T ω : Measure E)] := by
  let := upgradeStandardBorel E
  have hR := hc.isFiniteMeasure
  have hex := hT.isExchangeable hX
  have hTe := hT.ae_tendsto_empirical hX
  have hm := measurable_kernel_real R hA
  have hb (x : E) : |(R x).real A| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact hc.real_le_one x A
  have hb2 (x : E) : |(R x).real A ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb x)
  have hb3 (x : E) : |A.indicator (fun x => (R x).real A) x| ≤ 1 := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact hb x
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact zero_le_one
  have hp : activeMass ν R = 1 := by
    rw [activeMass_eq, measureReal_def, hν, ENNReal.toReal_zero, sub_zero]
  have hz : ν.real (A ∩ zeroSet R) = 0 :=
    (measureReal_eq_zero_iff).2 (measure_mono_null Set.inter_subset_right hν)
  filter_upwards [h.ae_limitVariance_eq hc hθ hX hT hν A,
    h.ae_tendsto_integral hR hθ hX hex hTe hm hb,
    h.ae_tendsto_integral hR hθ hX hex hTe (hm.pow_const 2) hb2,
    h.ae_tendsto_integral hR hθ hX hex hTe (hm.indicator hA) hb3,
    h.ae_tendsto_predictive hR hθ hX hex hTe hA,
    h.ae_integral_kernel hc hθ hX hex hA,
    ae_all_iff.2 fun n => h.ae_integral_kernel_sq hc hθ hX hex hA n] with ω h1 h2 h3 h4 h5 h6 h7
  have h8 : ∫ x, (R x).real A ∂(T ω : Measure E) = (T ω : Measure E).real A := by
    refine tendsto_nhds_unique h2 (h5.congr fun n => ?_)
    rw [h6 n, hp, one_mul]
  have h9 : ∫ x, (R x).real A ^ 2 ∂(T ω : Measure E) =
      ∫ x in A, (R x).real A ∂(T ω : Measure E) := by
    rw [← integral_indicator hA]
    refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
    rw [h7 n, hp, one_mul, hz, mul_zero, add_zero, integral_indicator hA]
  have h10 : MemLp (fun x => (R x).real A) 2 (T ω : Measure E) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
  have h11 : ∫ x, ((fun x => (R x).real A) ^ 2) x ∂(T ω : Measure E) =
      ∫ x, (R x).real A ^ 2 ∂(T ω : Measure E) := rfl
  rw [h1, variance_eq_sub h10, h11, h8, h9, sq]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem limitVariance_id (ν : Measure E) [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    (P : ProbabilityMeasure E) : limitVariance ν Kernel.id A P =
      (P : Measure E).real A * (1 - (P : Measure E).real A) := by
  have h1 : zeroSet (Kernel.id : Kernel E E) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h2 : (Kernel.id : Kernel E E) x Set.univ = 0 := hx
    rw [Kernel.id_apply, measure_univ] at h2
    exact one_ne_zero h2
  have h3 : ∫ x in A, ((Kernel.id : Kernel E E) x).real A ∂(P : Measure E) =
      (P : Measure E).real A := by
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) hA fun x hx => ?_, setIntegral_const,
      smul_eq_mul, mul_one]
    simp only [Kernel.id_apply, measureReal_def, Measure.dirac_apply' x hA,
      Set.indicator_of_mem hx, Pi.one_apply, ENNReal.toReal_one]
  rw [limitVariance, h1, h3, Set.compl_empty, Set.inter_univ, probReal_univ, div_one]
  ring

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem averageVariance_id (ν : Measure E) [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    (P : ProbabilityMeasure E) : averageVariance ν Kernel.id A P = 0 := by
  rw [averageVariance, limitVariance_id ν hA, sub_self]

end CovarianceLoss.MeasureValuedUrn
