import CovarianceLoss.SymmetricMixture.Kernel



















namespace CovarianceLoss.SymmetricMixture

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

variable {S : Type u} [MeasurableSpace S] {τ : Measure S} {f : S → S → ℝ} {β : Kernel S S}
  {C : ℝ}



theorem mixtureValue_id (τ : Measure S) (f : S → S → ℝ) (x : S) {B : Set S} (hB : MeasurableSet B) :
    mixtureValue τ f Kernel.id x B =
      ∫ z in B, f x z ∂τ + B.indicator (fun y => ∫ z, (1 - f y z) ∂τ) x := by
  have h1 (z : S) : ((Kernel.id : Kernel S S) z).real B = B.indicator (fun _ => (1 : ℝ)) z := by
    rw [Kernel.id_apply, measureReal_def, Measure.dirac_apply' _ hB]
    by_cases hz : z ∈ B <;> simp [hz]
  simp only [mixtureValue, h1]
  rw [← integral_indicator hB]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ B <;> simp [hz]
  · by_cases hx : x ∈ B <;> simp [hx]



theorem IsMixture.isReversible [IsProbabilityMeasure τ] (hβ : IsMixture β τ f Kernel.id)
    (hf : Measurable (Function.uncurry f)) (hsymm : ∀ x z, f x z = f z x)
    (h0 : ∀ x z, 0 ≤ f x z) (hC : ∀ x z, f x z ≤ C) : β.IsReversible τ := by
  have hM := hβ.isMarkovKernel (integrable_weight hf h0 hC)
  have hint (A : Set S) {B : Set S} (hB : MeasurableSet B) :
      ∫⁻ x in A, β x B ∂τ = ENNReal.ofReal (∫ x in A, (β x).real B ∂τ) := by
    rw [ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => measureReal_nonneg)]
    · exact lintegral_congr fun x => (ofReal_measureReal (measure_ne_top _ _)).symm
    · exact Integrable.of_bound (β.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
          ((abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one))
  have hval (A : Set S) {B : Set S} (hB : MeasurableSet B) : ∫ x in A, (β x).real B ∂τ =
      ∫ x in A, ∫ z in B, f x z ∂τ ∂τ + ∫ x in A ∩ B, ∫ z, (1 - f x z) ∂τ ∂τ := by
    have h1 : ∀ x, (β x).real B =
        ∫ z in B, f x z ∂τ + B.indicator (fun y => ∫ z, (1 - f y z) ∂τ) x :=
      fun x => (hβ x hB).trans (mixtureValue_id τ f x hB)
    have h2 : Integrable (fun x => ∫ z in B, f x z ∂τ) (τ.restrict A) :=
      (integrable_uncurry_weight (μ := τ.restrict A) (ν := τ.restrict B) hf h0
        hC).integral_prod_left
    have h3 : Integrable (fun x => ∫ z, (1 - f x z) ∂τ) (τ.restrict A) :=
      ((integrable_const (1 : ℝ)).sub (integrable_uncurry_weight (μ := τ.restrict A) (ν := τ)
        hf h0 hC)).integral_prod_left
    simp only [h1]
    rw [integral_add h2 (h3.indicator hB), setIntegral_indicator hB]
  intro A B hA hB
  rw [hint A hB, hint B hA, hval A hB, hval B hA, Set.inter_comm B A, integral_integral_swap
    (integrable_uncurry_weight (μ := τ.restrict A) (ν := τ.restrict B) hf h0 hC)]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun x => hsymm x z))



theorem IsMixture.invariant_id [IsProbabilityMeasure τ] (hβ : IsMixture β τ f Kernel.id)
    (hf : Measurable (Function.uncurry f)) (hsymm : ∀ x z, f x z = f z x)
    (h0 : ∀ x z, 0 ≤ f x z) (hC : ∀ x z, f x z ≤ C) : Kernel.Invariant β τ := by
  have hM := hβ.isMarkovKernel (integrable_weight hf h0 hC)
  exact (hβ.isReversible hf hsymm h0 hC).invariant

 
theorem hasSum_mixtureValue_id {x : S} (hfi : Integrable (f x) τ) {A : ℕ → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    HasSum (fun i => mixtureValue τ f Kernel.id x (A i))
      (mixtureValue τ f Kernel.id x (⋃ i, A i)) := by
  simp only [mixtureValue_id τ f x (hA _), mixtureValue_id τ f x (MeasurableSet.iUnion hA)]
  refine (hasSum_integral_iUnion hA hd hfi.integrableOn).add ?_
  by_cases hx : x ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have h1 : ∀ j, j ≠ i → (A j).indicator (fun y => ∫ z, (1 - f y z) ∂τ) x = 0 := fun j hj =>
      Set.indicator_of_notMem (fun hxj => Set.disjoint_left.1 (hd hj) hxj hi) _
    have h2 := hasSum_single i h1
    rwa [Set.indicator_of_mem hi,
      ← Set.indicator_of_mem hx fun y => ∫ z, (1 - f y z) ∂τ] at h2
  · have h1 : (fun i => (A i).indicator (fun y => ∫ z, (1 - f y z) ∂τ) x) = fun _ => 0 :=
      funext fun i => Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩)) _
    rw [Set.indicator_of_notMem hx, h1]
    exact hasSum_zero



theorem exists_isMixture_id [SFinite τ] (hf : Measurable (Function.uncurry f))
    (hfi : ∀ x, Integrable (f x) τ)
    (hβ : ∀ x B, MeasurableSet B → 0 ≤ mixtureValue τ f Kernel.id x B) :
    ∃ β : Kernel S S, IsMixture β τ f Kernel.id := by
  have hU (x : S) ⦃A : ℕ → Set S⦄ (hA : ∀ i, MeasurableSet (A i))
      (hd : Pairwise (Function.onFun Disjoint A)) :
      ENNReal.ofReal (mixtureValue τ f Kernel.id x (⋃ i, A i)) =
        ∑' i, ENNReal.ofReal (mixtureValue τ f Kernel.id x (A i)) := by
    have h1 := hasSum_mixtureValue_id (hfi x) hA hd
    rw [← h1.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => hβ x _ (hA i)) h1.summable
  have hE (x : S) : ENNReal.ofReal (mixtureValue τ f Kernel.id x ∅) = 0 := by simp [mixtureValue]
  refine ⟨⟨fun x => Measure.ofMeasurable
    (fun B _ => ENNReal.ofReal (mixtureValue τ f Kernel.id x B)) (hE x) (hU x), ?_⟩,
    fun x B hB => ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp_rw [Measure.ofMeasurable_apply B hB]
    exact (measurable_mixtureValue hf hB).ennreal_ofReal
  · rw [measureReal_def]
    change (Measure.ofMeasurable _ (hE x) (hU x) B).toReal = _
    rw [Measure.ofMeasurable_apply B hB, ENNReal.toReal_ofReal (hβ x B hB)]





theorem exists_isReversible [IsProbabilityMeasure τ] (hf : Measurable (Function.uncurry f))
    (hsymm : ∀ x z, f x z = f z x) (h0 : ∀ x z, 0 ≤ f x z) (hC : ∀ x z, f x z ≤ C)
    (hβ : ∀ x B, MeasurableSet B → 0 ≤ mixtureValue τ f Kernel.id x B) :
    ∃ β : Kernel S S, IsMarkovKernel β ∧ IsMixture β τ f Kernel.id ∧ β.IsReversible τ ∧
      Kernel.Invariant β τ := by
  obtain ⟨β, h⟩ := exists_isMixture_id hf (integrable_weight hf h0 hC) hβ
  exact ⟨β, h.isMarkovKernel (integrable_weight hf h0 hC), h, h.isReversible hf hsymm h0 hC,
    h.invariant_id hf hsymm h0 hC⟩

 
theorem isReversible_mixtureKernel_id [IsProbabilityMeasure τ]
    (hf : Measurable (Function.uncurry f)) (hsymm : ∀ x z, f x z = f z x)
    (h0 : ∀ x z, 0 ≤ f x z) (h1 : ∀ x z, f x z ≤ 1) :
    (mixtureKernel τ f Kernel.id).IsReversible τ :=
  (isMixture_mixtureKernel hf h0 h1).isReversible hf hsymm h0 h1

end CovarianceLoss.SymmetricMixture
