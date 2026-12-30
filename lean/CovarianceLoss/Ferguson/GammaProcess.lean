import CovarianceLoss.Ferguson.DirichletProcess
import CovarianceLoss.Intervention.GammaBlocks


























open MeasureTheory ProbabilityTheory Set Function
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal

namespace CovarianceLoss.Ferguson

variable {E : Type*} [MeasurableSpace E] {α : Measure E} {γ : Measure (Measure E)}





def IsGammaProcess (α : Measure E) (γ : Measure (Measure E)) : Prop :=
  (∀ᵐ G ∂γ, G univ ≠ ∞) ∧
    ∀ (k : ℕ) (B : Fin k → Set E), (∀ i, MeasurableSet (B i)) → Pairwise (Disjoint on B) →
      ⋃ i, B i = univ →
        γ.map (fun (G : Measure E) (i : Fin k) => G.real (B i)) =
          gammaVectorMeasure fun i => α.real (B i)

 
theorem measurable_masses {k : ℕ} {B : Fin k → Set E} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable fun (G : Measure E) (i : Fin k) => G.real (B i) :=
  measurable_pi_iff.2 fun i => (Measure.measurable_coe (hB i)).ennreal_toReal

 
theorem sum_real_partition {k : ℕ} {B : Fin k → Set E} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Disjoint on B)) (hu : ⋃ i, B i = univ) (G : Measure E) (hG : G univ ≠ ∞) :
    ∑ i, G.real (B i) = G.real univ := by
  have : IsFiniteMeasure G := ⟨lt_top_iff_ne_top.2 hG⟩
  rw [← hu, measureReal_iUnion_fintype hd hB]



theorem IsGammaProcess.isDirichletProcess [Nonempty E] [IsFiniteMeasure α] [NeZero α]
    (h : IsGammaProcess α γ) : IsDirichletProcess α (γ.map normalizedMeasure) := by
  intro k B hB hd hu
  have hα : ∀ i, 0 ≤ α.real (B i) := fun i => measureReal_nonneg
  have hs : 0 < ∑ i, α.real (B i) := by
    rw [sum_real_partition hB hd hu α (measure_ne_top α univ)]
    exact real_univ_pos α
  have hlaw := h.2 k B hB hd hu
  have hmt : Measurable fun x : Fin k → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hpos : ∀ᵐ G ∂γ, 0 < ∑ i, G.real (B i) := by
    have h1 : ∀ᵐ x ∂gammaVectorMeasure fun i => α.real (B i), 0 < ∑ i, x i :=
      ae_gammaTotal_pos hα hs
    rw [← hlaw] at h1
    exact (ae_map_iff (measurable_masses hB).aemeasurable
      (measurableSet_lt measurable_const hmt)).1 h1
  rw [Measure.map_map (measurable_weights hB) measurable_normalizedMeasure, gammaNormalizedLaw,
    ← hlaw, Measure.map_map measurable_gammaNormalized (measurable_masses hB)]
  refine Measure.map_congr ?_
  filter_upwards [h.1, hpos] with G hG hG0
  have hsum := sum_real_partition hB hd hu G hG
  have hG0' : G univ ≠ 0 := by
    intro h0
    have h1 : G.real univ = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [hsum, h1] at hG0
    exact lt_irrefl _ hG0
  funext i
  change (normalizedMeasure G : Measure E).real (B i) = G.real (B i) / ∑ j, G.real (B j)
  rw [real_normalizedMeasure hG0' hG, hsum]




theorem isGammaProcess_gammaRandomLaw {r : ℝ} (hr : 0 < r) (q : Measure E)
    [IsProbabilityMeasure q] :
    IsGammaProcess (ENNReal.ofReal r • q) ((gammaRandomLaw r hr q).map scaledMeasure) := by
  refine ⟨?_, fun k B hB hd hu => ?_⟩
  · have hS : MeasurableSet {G : Measure E | G univ ≠ ∞} :=
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ∞).compl
    exact (ae_map_iff measurable_scaledMeasure.aemeasurable hS).2
      (ae_of_all _ fun p => measure_ne_top _ _)
  · obtain ⟨c, hc, hpre⟩ := exists_label_of_partition hB hd hu
    have h1 := map_masses_gammaRandomLaw hr q hc
    simp only [hpre] at h1
    have h2 : (fun i => (ENNReal.ofReal r • q).real (B i)) = fun i => r * q.real (B i) := by
      funext i
      rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hr.le]
    rw [Measure.map_map (measurable_masses hB) measurable_scaledMeasure, h2]
    exact h1

end CovarianceLoss.Ferguson
