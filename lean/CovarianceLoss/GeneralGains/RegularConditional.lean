import CovarianceLoss.DirectPosterior.IdenticallyDistributed
import CovarianceLoss.FixedKernel.Exchangeability












namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel
open scoped ENNReal Topology

universe u

section Given

variable {E : Type u} {𝒢 : MeasurableSpace E} [mE : MeasurableSpace E] {ν : Measure E}
  {α : Kernel E E} [IsProbabilityMeasure ν] [IsMarkovKernel α]

 
theorem comp_eq_of_condExp (h𝒢 : 𝒢 ≤ mE) (h : ∀ A, MeasurableSet A →
    (fun x => (α x).real A) =ᵐ[ν] ν[A.indicator fun _ => (1 : ℝ) | 𝒢]) : α ∘ₘ ν = ν := by
  refine Measure.ext fun A hA => ?_
  have h2 : ∫ x, (α x).real A ∂ν = ν.real A := by
    rw [integral_congr_ae (h A hA), integral_condExp h𝒢, integral_indicator_const _ hA,
      smul_eq_mul, mul_one]
  have h3 : ∫ x, (α x).real A ∂ν = (∫⁻ x, α x A ∂ν).toReal :=
    integral_toReal (α.measurable_coe hA).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)
  have h4 : ∫⁻ x, α x A ∂ν ≠ ∞ :=
    ((lintegral_mono fun x => prob_le_one).trans_lt (by simp : ∫⁻ _, 1 ∂ν < ∞)).ne
  rw [Measure.bind_apply hA α.aemeasurable]
  exact (ENNReal.toReal_eq_toReal_iff' h4 (measure_ne_top _ _)).1 (h3.symm.trans h2)



theorem ae_ae_eq_of_measurable (h𝒢 : 𝒢 ≤ mE) (h : ∀ A, MeasurableSet A →
    (fun x => (α x).real A) =ᵐ[ν] ν[A.indicator fun _ => (1 : ℝ) | 𝒢])
    {g : E → ℝ} (hg : Measurable[𝒢] g) : ∀ᵐ x ∂ν, ∀ᵐ y ∂(α x), g y = g x := by
  have hA (r : ℚ) : MeasurableSet[𝒢] (g ⁻¹' Set.Iic (r : ℝ)) := hg measurableSet_Iic
  have h1 (r : ℚ) : ∀ᵐ x ∂ν, (α x).real (g ⁻¹' Set.Iic (r : ℝ)) =
      (g ⁻¹' Set.Iic (r : ℝ)).indicator (fun _ => (1 : ℝ)) x := by
    have h2 : ν[(g ⁻¹' Set.Iic (r : ℝ)).indicator fun _ => (1 : ℝ) | 𝒢] =
        (g ⁻¹' Set.Iic (r : ℝ)).indicator fun _ => 1 :=
      condExp_of_stronglyMeasurable h𝒢 (stronglyMeasurable_const.indicator (hA r))
        ((integrable_const _).indicator (h𝒢 _ (hA r)))
    filter_upwards [h _ (h𝒢 _ (hA r))] with x hx
    rw [hx, h2]
  filter_upwards [ae_all_iff.2 h1] with x hx
  have h2 (r : ℚ) : ∀ᵐ y ∂(α x), g y ≤ r ↔ g x ≤ r := by
    by_cases h3 : g x ≤ r
    · have h4 : (α x).real (g ⁻¹' Set.Iic (r : ℝ)) = 1 := by
        rw [hx r, Set.indicator_of_mem (show x ∈ g ⁻¹' Set.Iic (r : ℝ) from h3)]
      have h5 : α x (g ⁻¹' Set.Iic (r : ℝ)) = 1 := by
        rw [← ofReal_measureReal, h4, ENNReal.ofReal_one]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        ((prob_compl_eq_zero_iff (h𝒢 _ (hA r))).2 h5)] with y hy
      exact ⟨fun _ => h3, fun _ => not_not.1 hy⟩
    · have h4 : (α x).real (g ⁻¹' Set.Iic (r : ℝ)) = 0 := by
        rw [hx r, Set.indicator_of_notMem (show x ∉ g ⁻¹' Set.Iic (r : ℝ) from h3)]
      have h5 : α x (g ⁻¹' Set.Iic (r : ℝ)) = 0 := by
        rw [← ofReal_measureReal, h4, ENNReal.ofReal_zero]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with y hy
      exact ⟨fun h6 => absurd h6 hy, fun h6 => absurd h6 h3⟩
  filter_upwards [ae_all_iff.2 h2] with y hy
  exact eq_of_forall_rat_lt_iff_lt fun r => by rw [← not_le, ← not_le, hy r]

 
theorem ae_comp_row_of_condExp [StandardBorelSpace E] (h𝒢 : 𝒢 ≤ mE) (h : ∀ A, MeasurableSet A →
    (fun x => (α x).real A) =ᵐ[ν] ν[A.indicator fun _ => (1 : ℝ) | 𝒢]) :
    ∀ᵐ x ∂ν, α ∘ₘ α x = α x := by
  have hν := comp_eq_of_condExp h𝒢 h
  have h2 {A : Set E} (hA : MeasurableSet A) : ∀ᵐ x ∂ν, (α ∘ₘ α x) A = α x A := by
    have hgm : Measurable[𝒢] (ν[A.indicator fun _ => (1 : ℝ) | 𝒢]) :=
      stronglyMeasurable_condExp.measurable
    have h3 : ∀ᵐ x ∂ν, ∀ᵐ y ∂(α x),
        (α y).real A = (ν[A.indicator fun _ => (1 : ℝ) | 𝒢]) y := by
      refine Measure.ae_ae_of_ae_comp ?_
      rw [hν]
      exact h A hA
    filter_upwards [h3, ae_ae_eq_of_measurable h𝒢 h hgm, h A hA] with x h5 h6 h7
    rw [Measure.bind_apply hA α.aemeasurable]
    have h8 : (fun y => α y A) =ᵐ[α x] fun _ => α x A := by
      filter_upwards [h5, h6] with y h9 h10
      rw [← ofReal_measureReal (μ := α y), h9, h10, ← h7, ofReal_measureReal]
    rw [lintegral_congr_ae h8, lintegral_const, measure_univ, mul_one]
  have he := measurableEmbedding_embeddingReal E
  filter_upwards [ae_all_iff.2 fun r : ℚ => h2 (he.measurable (measurableSet_Iic (a := (r : ℝ))))]
    with x hx
  exact eq_of_forall_rat hx

end Given

variable {E : Type u} [mE : MeasurableSpace E] {ν : Measure E} {α : Kernel E E}

 
def IsRegularConditional (ν : Measure E) (α : Kernel E E) : Prop :=
  ∃ 𝒢 : MeasurableSpace E, 𝒢 ≤ mE ∧ ∀ A, MeasurableSet[mE] A →
    (fun x => (α x).real A) =ᵐ[ν] ν[A.indicator fun _ => (1 : ℝ) | 𝒢]



theorem isRegularConditional_iff [IsProbabilityMeasure ν] [IsMarkovKernel α]
    [StandardBorelSpace E] :
    IsRegularConditional ν α ↔ α ∘ₘ ν = ν ∧ ∀ᵐ x ∂ν, α ∘ₘ α x = α x := by
  refine ⟨fun ⟨𝒢, h𝒢, h⟩ => ⟨@comp_eq_of_condExp E 𝒢 mE ν α _ _ h𝒢 h,
    @ae_comp_row_of_condExp E 𝒢 mE ν α _ _ _ h𝒢 h⟩, fun ⟨h1, h2⟩ => ?_⟩
  have : Nonempty E := nonempty_of_isProbabilityMeasure ν
  obtain ⟨α', hM, h3, h4, h5⟩ := exists_kernel_comp_row h1 h2
  have h6 (A : Set E) (hA : MeasurableSet A) :=
    DirectPosterior.condExp_of_condDistrib (measurable_row (K := α')) measurable_id
      (hasCondDistrib_row h4 h5) (g := fun p => A.indicator (fun _ => (1 : ℝ)) p.2)
      ((stronglyMeasurable_const.indicator hA).comp_measurable measurable_snd)
      ((integrable_const _).indicator hA)
  refine ⟨MeasurableSpace.comap (row α') inferInstance, (measurable_row (K := α')).comap_le,
    fun A hA => ?_⟩
  filter_upwards [h3, h6 A hA] with x h7 h8
  refine Eq.trans ?_ h8.symm
  change (α x).real A = ∫ e, A.indicator (fun _ => (1 : ℝ)) e ∂(α' x)
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, h7]

end CovarianceLoss.GeneralGains
