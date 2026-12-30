import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.ContinuityCells
import CovarianceLoss.ExternalProbability
import CovarianceLoss.Intervention.CountableLimit
import CovarianceLoss.TraceClass.StrongLaw


















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace TopologicalSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open Operator
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe v

section Cells

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] {F : Type*} [NormedAddCommGroup F]
  {f : E → F}



theorem exists_cells_of_ae_continuousAt {P : Measure E} [IsProbabilityMeasure P]
    (hf : StronglyMeasurable f) (hc : ∀ᵐ x ∂P, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Set E, (∀ i, MeasurableSet (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = univ ∧ (∀ i, P (frontier (A i)) = 0) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ‖f x - f y‖ ≤ ε := by
  borelize F
  let T : Set F := closure (range f)
  have hT : SecondCountableTopology T := hf.isSeparable_range.closure.secondCountableTopology
  have hfT (x : E) : f x ∈ T := subset_closure (mem_range_self x)
  let g : E → T := fun x => ⟨f x, hfT x⟩
  have hg : Measurable g := hf.measurable.subtype_mk
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_continuity_cells (P.map g) hε
  refine ⟨fun i => g ⁻¹' A i, fun i => hg (h1 i), fun i j hij => (h2 hij).preimage g, ?_, ?_, ?_⟩
  · rw [← preimage_iUnion, h3, preimage_univ]
  · intro i
    have h6 : P (g ⁻¹' frontier (A i)) = 0 := by
      rw [← Measure.map_apply hg isClosed_frontier.measurableSet]
      exact h4 i
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h6 hc)
    by_cases hx1 : ContinuousAt f x
    · refine Or.inl ?_
      have hgx : ContinuousAt g x := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hx1
      rw [mem_preimage, frontier_eq_closure_inter_closure]
      rw [frontier_eq_closure_inter_closure] at hx
      exact ⟨hgx.continuousWithinAt.mem_closure hx.1 fun y hy => hy,
        hgx.continuousWithinAt.mem_closure hx.2 fun y hy => hy⟩
    · exact Or.inr hx1
  · intro i x hx y hy
    have h6 := h5 i (g x) hx (g y) hy
    rwa [Subtype.dist_eq, dist_eq_norm] at h6

variable [NormedSpace ℝ F] [CompleteSpace F]

omit [TopologicalSpace E] in
 
theorem norm_integral_sub_cells_le {A : ℕ → Set E} (h1 : ∀ i, MeasurableSet (A i))
    (h2 : Pairwise fun i j => Disjoint (A i) (A j)) (h3 : (⋃ i, A i) = univ) {ε B : ℝ}
    (hf : StronglyMeasurable f) (hB : ∀ x, ‖f x‖ ≤ B) (hε : 0 ≤ ε) {y : ℕ → F}
    (hy : ∀ i, ∀ x ∈ A i, ‖f x - y i‖ ≤ ε) (q : Measure E) [IsProbabilityMeasure q] (J : ℕ) :
    ‖∫ x, f x ∂q - ∑ i ∈ Finset.range J, q.real (A i) • y i‖ ≤
      ε + B * (1 - ∑ i ∈ Finset.range J, q.real (A i)) := by
  have hfi : Integrable f q := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hi (i : ℕ) : Integrable ((A i).indicator fun _ => y i) q :=
    (integrable_const (y i)).indicator (h1 i)
  have hj (i : ℕ) : Integrable ((A i).indicator fun _ => (1 : ℝ)) q :=
    (integrable_const _).indicator (h1 i)
  have e1 : ∑ i ∈ Finset.range J, q.real (A i) • y i =
      ∫ x, ∑ i ∈ Finset.range J, (A i).indicator (fun _ => y i) x ∂q := by
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator_const (y i) (h1 i)).symm
  have e2 : ∑ i ∈ Finset.range J, q.real (A i) =
      ∫ x, ∑ i ∈ Finset.range J, (A i).indicator (fun _ => (1 : ℝ)) x ∂q := by
    rw [integral_finsetSum _ fun i _ => hj i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (h1 i), smul_eq_mul, mul_one]
  have h4 : Integrable (fun x => ∑ i ∈ Finset.range J, (A i).indicator (fun _ => (1 : ℝ)) x) q :=
    integrable_finsetSum _ fun i _ => hj i
  have h5 : Integrable (fun x => ∑ i ∈ Finset.range J, (A i).indicator (fun _ => y i) x) q :=
    integrable_finsetSum _ fun i _ => hi i
  have h6 (x : E) : ‖f x - ∑ i ∈ Finset.range J, (A i).indicator (fun _ => y i) x‖ ≤
      ε + B * (1 - ∑ i ∈ Finset.range J, (A i).indicator (fun _ => (1 : ℝ)) x) := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h3 ▸ mem_univ x : x ∈ ⋃ i, A i)
    have h7 (i : ℕ) (hik : i ≠ k) : x ∉ A i := fun hx =>
      disjoint_left.1 (h2 hik) hx hk
    by_cases hkJ : k ∈ Finset.range J
    · rw [Finset.sum_eq_single_of_mem k hkJ fun i _ hik => indicator_of_notMem (h7 i hik) _,
        Finset.sum_eq_single_of_mem k hkJ fun i _ hik => indicator_of_notMem (h7 i hik) _,
        indicator_of_mem hk, indicator_of_mem hk, sub_self, mul_zero, add_zero]
      exact hy k x hk
    · have h8 (i : ℕ) (hi : i ∈ Finset.range J) : x ∉ A i :=
        h7 i fun hik => hkJ (hik ▸ hi)
      rw [Finset.sum_eq_zero fun i hi => indicator_of_notMem (h8 i hi) _,
        Finset.sum_eq_zero fun i hi => indicator_of_notMem (h8 i hi) _, sub_zero, sub_zero, mul_one]
      linarith [hB x]
  rw [e1, e2, ← integral_sub hfi h5]
  refine (norm_integral_le_of_norm_le ((integrable_const ε).add
    (((integrable_const (1 : ℝ)).sub h4).const_mul B)) (ae_of_all _ h6)).trans (le_of_eq ?_)
  have h7 : ∫ x, (ε + B * (1 - ∑ i ∈ Finset.range J, (A i).indicator (fun _ => (1 : ℝ)) x)) ∂q =
      ε + B * (1 - ∫ x, ∑ i ∈ Finset.range J, (A i).indicator (fun _ => (1 : ℝ)) x ∂q) := by
    have h8 : Integrable (fun x => 1 - ∑ i ∈ Finset.range J,
        (A i).indicator (fun _ => (1 : ℝ)) x) q := (integrable_const (1 : ℝ)).sub h4
    rw [integral_add (integrable_const ε) (h8.const_mul B), integral_const_mul,
      integral_sub (integrable_const _) h4]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact h7




theorem tendsto_integral_of_ae_continuousAt [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    (hf : StronglyMeasurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) {ι : Type*} {l : Filter ι}
    {q : ι → ProbabilityMeasure E} {P : ProbabilityMeasure E} (hq : Tendsto q l (𝓝 P))
    (hc : ∀ᵐ x ∂(P : Measure E), ContinuousAt f x) :
    Tendsto (fun i => ∫ x, f x ∂(q i : Measure E)) l (𝓝 (∫ x, f x ∂(P : Measure E))) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (P : Measure E)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set ε : ℝ := η / (4 * (B + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_cells_of_ae_continuousAt hf hc hε
  choose y hy using fun i : ℕ => show ∃ y : F, ∀ x ∈ A i, ‖f x - y‖ ≤ ε by
    rcases (A i).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact ⟨0, fun x hx => absurd (h ▸ hx) (notMem_empty x)⟩
    · exact ⟨f z, fun x hx => h5 i x hx z hz⟩
  have hm (i : ℕ) : Tendsto (fun k => (q k : Measure E).real (A i)) l
      (𝓝 ((P : Measure E).real (A i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hq (h4 i))
  have hsum : HasSum (fun i => (P : Measure E).real (A i)) 1 := by
    have h := measure_iUnion (μ := (P : Measure E)) h2 h1
    rw [h3, measure_univ] at h
    have h6 := ENNReal.hasSum_toReal (h ▸ ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _, ← h, ENNReal.toReal_one] at h6
  obtain ⟨J, hJ⟩ := ((hsum.tendsto_sum_nat.const_sub 1).eventually
    (gt_mem_nhds (show (1 : ℝ) - 1 < ε by linarith))).exists
  have hS := tendsto_finsetSum (Finset.range J) fun i _ => hm i
  have hV := tendsto_finsetSum (Finset.range J) fun i _ => (hm i).smul_const (y i)
  filter_upwards [(hS.const_sub 1).eventually (gt_mem_nhds hJ),
    Metric.tendsto_nhds.1 hV ε hε] with k hk1 hk2
  have b1 := norm_integral_sub_cells_le h1 h2 h3 hf hB hε.le hy (q k : Measure E) J
  have b2 := norm_integral_sub_cells_le h1 h2 h3 hf hB hε.le hy (P : Measure E) J
  rw [dist_eq_norm] at hk2 ⊢
  set V := ∑ i ∈ Finset.range J, (q k : Measure E).real (A i) • y i
  set W := ∑ i ∈ Finset.range J, (P : Measure E).real (A i) • y i
  have b3 : ‖∫ x, f x ∂(q k : Measure E) - ∫ x, f x ∂(P : Measure E)‖ ≤
      ‖∫ x, f x ∂(q k : Measure E) - V‖ + ‖V - W‖ + ‖∫ x, f x ∂(P : Measure E) - W‖ := by
    have h : ∫ x, f x ∂(q k : Measure E) - ∫ x, f x ∂(P : Measure E) =
        (∫ x, f x ∂(q k : Measure E) - V) + (V - W) - (∫ x, f x ∂(P : Measure E) - W) := by abel
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have b4 := mul_le_mul_of_nonneg_left hk1.le hB0
  have b5 := mul_le_mul_of_nonneg_left hJ.le hB0
  have b6 : 4 * (B + 1) * ε = η := by
    rw [hεdef]
    field_simp
  nlinarith

end Cells

section Covariance

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {B : ℝ}



theorem tendsto_covariance_of_weak {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {Φ : E → H} (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) {ι : Type*} {l : Filter ι} {q : ι → ProbabilityMeasure E}
    {P : ProbabilityMeasure E} (hq : Tendsto q l (𝓝 P))
    (hc : ∀ᵐ x ∂(P : Measure E), ContinuousAt Φ x) :
    Tendsto (fun i => covariance (q i : Measure E) Φ) l (𝓝 (covariance (P : Measure E) Φ)) := by
  refine tendsto_covariance (tendsto_integral_of_ae_continuousAt hΦ hB hq hc) ?_
  refine tendsto_integral_of_ae_continuousAt (f := fun x => tensor (Φ x) (Φ x)) (B := B * B)
    (continuous_tensor_self.comp_stronglyMeasurable hΦ) (fun x => ?_) hq ?_
  · rw [norm_tensor]
    exact mul_le_mul (hB x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
  · filter_upwards [hc] with x hx
    exact continuous_tensor_self.continuousAt.comp hx

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



theorem norm_covariance_sub_le_tvDist {E : Type*} [MeasurableSpace E] {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (q p : Measure E) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] :
    ‖covariance q Φ - covariance p Φ‖ ≤ 3 * B ^ 2 * tvDist q p := by
  refine norm_le_of_traceNormLE ?_
  rw [map_sub, coe_covariance (memLp_two_of_norm_le hΦ hB q),
    coe_covariance (memLp_two_of_norm_le hΦ hB p)]
  exact traceNormLE_featureCovariance_sub_tvDist hΦ hB q p

variable {Ω : Type*} [MeasurableSpace Ω] {S : Measure Ω}




theorem vanishesUnder_covariance_of_tvDist {E : Type*} [MeasurableSpace E] {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) {Q : ℕ → Ω → Measure E}
    [∀ n ω, IsProbabilityMeasure (Q n ω)] {P : Measure E} [IsProbabilityMeasure P]
    (h : VanishesUnder S fun n ω => ENNReal.ofReal (tvDist (Q n ω) P)) :
    VanishesUnder S fun n ω => ‖covariance (Q n ω) Φ - covariance P Φ‖ₑ := by
  refine h.transfer h fun n _ ω h1 _ => ?_
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 * B ^ 2)) h1
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_covariance_sub_le_tvDist hΦ hB _ _)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in




theorem vanishesUnder_covariance_of_weak {E : Type*} [MeasurableSpace E] [MetricSpace E]
    [BorelSpace E] {Φ : E → H} (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    {Q : ℕ → Ω → ProbabilityMeasure E} {P : ProbabilityMeasure E}
    (hc : ∀ᵐ x ∂(P : Measure E), ContinuousAt Φ x)
    (h : VanishesUnder S fun n ω => boundedLipschitz (Q n ω : Measure E) (P : Measure E)) :
    VanishesUnder S fun n ω =>
      ‖covariance (Q n ω : Measure E) Φ - covariance (P : Measure E) Φ‖ₑ := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure (P : Measure E)
  refine h.transfer h fun n _ ω h1 _ => ?_
  exact tendsto_iff_eNorm_sub_tendsto_zero.1
    (tendsto_covariance_of_weak hΦ hB (tendsto_weak_of_boundedLipschitz h1) hc)

end Covariance

end CovarianceLoss.TraceClass
