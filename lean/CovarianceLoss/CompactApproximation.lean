import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Thickening

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [MetricSpace H] [CompleteSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {μ : ℕ → Measure H} [∀ i, IsFiniteMeasure (μ i)]

theorem uniform_compact_approximation {r : ℝ} {δ : ℝ≥0∞} (hr : 0 < r) (hδ : 0 < δ)
    (h : ∃ K : Set H, IsCompact K ∧ ∀ᶠ i in atTop, μ i (thickening r K)ᶜ ≤ δ) :
    ∃ K : Set H, IsCompact K ∧ ∀ i, μ i (thickening r K)ᶜ ≤ δ := by
  obtain ⟨K, hk, he⟩ := h
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  have hf (j : Fin n) : ∃ F : Set H, IsCompact F ∧ μ j Fᶜ ≤ δ := by
    obtain ⟨F, hF, hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := μ j)) δ hδ
    exact ⟨F, hF, hμ _ (mem_singleton _)⟩
  choose F hF hμ using hf
  refine ⟨K ∪ ⋃ j, F j, hk.union (isCompact_iUnion hF), fun i ↦ ?_⟩
  rcases lt_or_ge i n with hi | hi
  · refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hμ ⟨i, hi⟩)
    exact (subset_union_of_subset_right (subset_iUnion F ⟨i, hi⟩) K).trans
      (self_subset_thickening hr _)
  · refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hn i hi)
    intro x hx
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨z, Or.inl hz, hd⟩

theorem tight_of_compact_approximation
    (h : ∀ r : ℝ, 0 < r → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ K : Set H, IsCompact K ∧ ∀ᶠ i in atTop, μ i (thickening r K)ᶜ ≤ δ) :
    IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let r := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  choose K hK hμ using fun n ↦
    uniform_compact_approximation (hr n) (hδ n) (h _ (hr n) _ (hδ n))
  let S := ⋂ n, thickening (r n) (K n)
  have ht : TotallyBounded S := by
    refine Metric.totallyBounded_iff.2 fun d hd ↦ ?_
    have h0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds (half_pos hd))).exists
    obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.1 (hK n).totallyBounded _ (half_pos hd)
    refine ⟨T, hT, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp (mem_iInter.1 hx n)
    obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (hcover hz)
    apply mem_iUnion₂.2
    refine ⟨y, hy, mem_ball.2 ?_⟩
    exact (dist_triangle x z y).trans_lt ((add_lt_add (hxz.trans hn)
      (mem_ball.1 hyz)).trans_eq (add_halves d))
  refine ⟨closure S, isCompact_iff_totallyBounded_isComplete.2
    ⟨ht.closure, isClosed_closure.isComplete⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine (measure_mono (compl_subset_compl.mpr subset_closure)).trans ?_
  unfold S
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum fun n ↦ hμ n i).trans hs.le)

end CovarianceLoss.HilbertCoupling
