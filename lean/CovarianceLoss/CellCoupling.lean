import CovarianceLoss.MatchedProduct
import CovarianceLoss.ContinuityCells

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem cell_coupling (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : ℕ → Set E} (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j))) (hu : (⋃ i, A i) = univ)
    {ε : ℝ} (hε : ∀ i x, x ∈ A i → ∀ y, y ∈ A i → dist x y ≤ ε) :
    ∃ γ : Measure (E × E), IsProbabilityMeasure γ ∧ γ.fst = P ∧ γ.snd = Q ∧
      γ {z | ε < dist z.1 z.2} ≤ 1 - ∑' i, min (P (A i)) (Q (A i)) := by
  let K := fun i ↦ matchedProduct (P.restrict (A i)) (Q.restrict (A i))
  let π := Measure.sum K
  have hsum (R : Measure E) (F : ℕ → Measure E) (hF : ∀ i, F i ≤ R.restrict (A i)) :
      Measure.sum F ≤ R := by
    have he : (Measure.sum fun i ↦ R.restrict (A i)) = R := by
      rw [← Measure.restrict_iUnion hd hm, hu, Measure.restrict_univ]
    refine le_trans ?_ he.le
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
    exact tsum_le_tsum fun i ↦ hF i s
  have hx : π.fst ≤ P := by
    unfold π
    rw [Measure.fst_sum]
    exact hsum _ _ fun _ ↦ matchedProduct_fst_le _ _
  have hy : π.snd ≤ Q := by
    unfold π
    rw [Measure.snd_sum]
    exact hsum _ _ fun _ ↦ matchedProduct_snd_le _ _
  have hg : ∀ᵐ z ∂π, dist z.1 z.2 ≤ ε := by
    apply Measure.ae_sum_iff.mpr
    intro i
    have h₁ : ∀ᵐ z ∂(K i).fst, z ∈ A i :=
      (ae_mono (matchedProduct_fst_le _ _)) (ae_restrict_mem (hm i))
    have h₂ : ∀ᵐ z ∂(K i).snd, z ∈ A i :=
      (ae_mono (matchedProduct_snd_le _ _)) (ae_restrict_mem (hm i))
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
      ae_of_ae_map measurable_snd.aemeasurable h₂] with z h₁' h₂'
    exact hε i z.1 h₁' z.2 h₂'
  have hp : π univ = ∑' i, min (P (A i)) (Q (A i)) := by
    simp only [π, K, Measure.sum_apply_of_countable, matchedProduct_mass,
      Measure.restrict_apply_univ]
  obtain ⟨γ, hγ, hf, hs, hle⟩ := complete_partial_coupling P Q π hx hy
  refine ⟨γ, hγ, hf, hs, ?_⟩
  have hset : MeasurableSet {z : E × E | dist z.1 z.2 ≤ ε} :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  have he : {z : E × E | ε < dist z.1 z.2} = {z : E × E | dist z.1 z.2 ≤ ε}ᶜ := by
    ext; simp
  rw [he, measure_compl hset (measure_ne_top _ _), measure_univ, ← hp]
  refine tsub_le_tsub_left ?_ _
  rw [← measure_congr (show {z : E × E | dist z.1 z.2 ≤ ε} =ᵐ[π] univ from
    hg.mono fun z hz ↦ iff_of_true hz (mem_univ z))]
  exact hle _

theorem exists_concentrated_couplings {P : ProbabilityMeasure E} {Q : ℕ → ProbabilityMeasure E}
    (ht : Tendsto Q atTop (𝓝 P)) {ε : ℝ} (he : 0 < ε) :
    ∃ γ : ℕ → Measure (E × E), (∀ n, IsProbabilityMeasure (γ n)) ∧
      (∀ n, (γ n).fst = (Q n : Measure E)) ∧ (∀ n, (γ n).snd = P) ∧
      Tendsto (fun n ↦ γ n {z | ε < dist z.1 z.2}) atTop (𝓝 0) := by
  obtain ⟨A, hm, hd, hu, hf, hε⟩ := exists_continuity_cells (P : Measure E) he
  choose γ hγ h₁ h₂ h₃ using fun n ↦ cell_coupling (Q n : Measure E) (P : Measure E) hm hd hu hε
  refine ⟨γ, hγ, h₁, h₂, ?_⟩
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    (matched_mass_tendsto ht hm hd hu hf) (.inl ENNReal.one_ne_top)
  rw [tsub_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) h₃

end CovarianceLoss.HilbertCoupling
