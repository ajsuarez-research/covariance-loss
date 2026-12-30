import CovarianceLoss.SequenceTransfer.FiniteClasses


















namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open CovarianceLoss.Dirichlet CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology

universe u

section Sampling

variable {S : Type u} [MeasurableSpace S] {A : Set S} (P₀ : Measure S) [IsProbabilityMeasure P₀]

 
theorem variance_indicator_one (hA : MeasurableSet A) :
    Var[A.indicator (1 : S → ℝ); P₀] = P₀.real A * (1 - P₀.real A) := by
  have hf : Measurable (A.indicator (1 : S → ℝ)) := measurable_one.indicator hA
  have h1 : (A.indicator (1 : S → ℝ)) ^ 2 = A.indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [variance_eq_sub (MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])), h1, integral_indicator_one hA]
  ring

 
theorem not_tendstoInMeasure_frequency (hA : MeasurableSet A) (h0 : 0 < P₀.real A)
    (h1 : P₀.real A < 1) : ¬ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P₀)
      (fun (n : ℕ) ω => √n * (frequency A n ω - P₀.real A)) atTop fun _ => 0 := by
  intro h
  have hf : Measurable (A.indicator (1 : S → ℝ)) := measurable_one.indicator hA
  have hi : MemLp (A.indicator (1 : S → ℝ)) 2 P₀ :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      by_cases hx : x ∈ A <;> simp [hx])
  have hv : 0 < Var[A.indicator (1 : S → ℝ); P₀] := by
    rw [variance_indicator_one P₀ hA]
    exact mul_pos h0 (sub_pos.2 h1)
  have h2 := tendstoInDistribution_empMean (P := P₀) hf hi
    (Z := id) (ν := gaussianReal 0 Var[A.indicator (1 : S → ℝ); P₀].toNNReal) HasLaw.id
  rw [integral_indicator_one hA] at h2
  have h3 := h.tendstoInDistribution fun n =>
    (((measurable_frequency hA n).sub_const (P₀.real A)).const_mul (√n)).aemeasurable
  have h4 := tendstoInDistribution_unique _ h2 h3
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h4
  have h5 : gaussianReal 0 Var[A.indicator (1 : S → ℝ); P₀].toNNReal {0} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 hv).ne'
    exact measure_singleton 0
  rw [h4, Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at h5
  exact one_ne_zero h5

end Sampling

section Rates

variable {S : Type u} [MeasurableSpace S] {P : Measure (ℕ → S)} [IsProbabilityMeasure P]
  {D D₀ : Set (Set S)} {a : ∀ n, Kernel (Fin n → S) S} [∀ n, IsMarkovKernel (a n)]

 
theorem tendstoInMeasure_predictiveError_of_ae_tendsto (hD : Determines D₀ D)
    (h : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n : ℕ => n * classNorm D fun B =>
      (empiricalLaw (samplePrefix n ω)).real B - (a n (samplePrefix n ω)).real B) atTop (𝓝 l)) :
    TendstoInMeasure P (predictiveError a D) atTop fun _ => 0 := by
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_predictiveError hD a n).aestronglyMeasurable) ?_
  filter_upwards [h] with ω hω
  obtain ⟨l, hl⟩ := hω
  have h1 := tendsto_inv_sqrt_natCast.mul hl
  rw [zero_mul] at h1
  refine h1.congr fun n => ?_
  rw [predictiveError, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

end Rates

section Example

variable {S : Type u} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {A : Set S}








theorem transfer_fails_without_absolutelyContinuous (P₀ ν₀ : Measure S) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure ν₀] {α : ℝ} (hα : 0 < α) (hA : MeasurableSet A) (h0 : 0 < P₀.real A)
    (h1 : P₀.real A < 1) :
    IsCid (Measure.infinitePi fun _ : ℕ => P₀) ∧
    IsCid (HarmonicRule.polyaRule ν₀ hα).workingLaw ∧
    Determines ({A} : Set (Set S)) {A} ∧
    (∀ n, HasCondDistrib (fun ω : ℕ → S => ω n) (samplePrefix n) (Kernel.const (Fin n → S) P₀)
      (Measure.infinitePi fun _ : ℕ => P₀)) ∧
    UniformIntegrable (errorNorm {A}) 1 (Measure.infinitePi fun _ : ℕ => P₀) ∧
    UniformIntegrable (errorNorm {A}) 1 (HarmonicRule.polyaRule ν₀ hα).workingLaw ∧
    TendstoInMeasure (HarmonicRule.polyaRule ν₀ hα).workingLaw
      (meanErrorNorm (HarmonicRule.polyaRule ν₀ hα).workingLaw {A}) atTop (fun _ => 0) ∧
    BddAbove (Set.range fun n =>
      ∫ ω, errorNorm {A} n ω ^ 2 ∂(HarmonicRule.polyaRule ν₀ hα).workingLaw) ∧
    ¬ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P₀)
      (predictiveError (fun n => Kernel.const (Fin n → S) P₀) {A}) atTop (fun _ => 0) ∧
    ¬ ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P₀), ∃ l : ℝ, Tendsto (fun n : ℕ =>
      n * classNorm {A} fun B => (empiricalLaw (samplePrefix n ω)).real B -
        (Kernel.const (Fin n → S) P₀ (samplePrefix n ω)).real B) atTop (𝓝 l) := by
  have hm : ∀ B ∈ ({A} : Set (Set S)), MeasurableSet B := by
    rintro B rfl
    exact hA
  have hfin : ({A} : Set (Set S)).Finite := Set.finite_singleton A
  have hD : Determines ({A} : Set (Set S)) {A} := determines_self hfin.countable hm
  have hU := isUrnLaw_polyaRule (S := S) (ν₀ := ν₀) hα
  have hW : ∀ B ∈ ({A} : Set (Set S)), ∀ n, ∫⁻ ω, ENNReal.ofReal (samplingError B n ω ^ 2)
      ∂(HarmonicRule.polyaRule ν₀ hα).workingLaw ≤ 1 := fun B hB n => by
    rw [HarmonicRule.workingLaw_polyaRule]
    exact lintegral_sq_samplingError_drawSequence_le (hm B hB) n
  have hnot : ¬ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P₀)
      (predictiveError (fun n => Kernel.const (Fin n → S) P₀) {A}) atTop fun _ => 0 := by
    refine fun h => not_tendstoInMeasure_frequency P₀ hA h0 h1 (tendstoInMeasure_of_ae_abs_le
      (fun n => ae_of_all _ fun ω => ?_) h)
    rw [predictiveError, sqrt_mul_classNorm_eq hD]
    refine abs_le_classNorm (g := fun B => √n * (frequency B n ω -
      (Kernel.const (Fin n → S) P₀ (samplePrefix n ω)).real B)) (b := √n) (fun B _ => ?_)
      (Set.mem_singleton A)
    rw [Kernel.const_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [frequency_nonneg (B := B) n ω, measureReal_le_one (μ := P₀) (s := B)]
    · linarith [frequency_le_one (B := B) n ω, measureReal_nonneg (μ := P₀) (s := B)]
  exact ⟨isCid_infinitePi P₀, isCid_urn hU hα, hD, hasCondDistrib_next P₀,
    uniformIntegrable_errorNorm hfin hm fun B hB n =>
      lintegral_sq_samplingError_infinitePi_le P₀ (hm B hB) n,
    uniformIntegrable_errorNorm hfin hm hW, tendstoInMeasure_meanErrorNorm_urn hU hα hD,
    ⟨_, Set.forall_mem_range.2 (integral_sq_errorNorm_le hfin hm hW)⟩, hnot,
    fun h => hnot (tendstoInMeasure_predictiveError_of_ae_tendsto hD h)⟩

end Example

end CovarianceLoss.SequenceTransfer
