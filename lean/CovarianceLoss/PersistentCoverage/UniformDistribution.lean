import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CDF












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

 
theorem exists_finset_abs_sub_lt {F : ℝ → ℝ} (hF : Continuous F) (hmono : Monotone F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℝ, ∀ G : ℝ → ℝ, Monotone G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ 1) →
      (∀ x ∈ s, |G x - F x| < ε) → ∀ x, |G x - F x| < 2 * ε := by
  classical
  obtain ⟨A, hA⟩ := (h0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨B, hB⟩ := (h1.eventually (lt_mem_nhds (sub_lt_self 1 hε))).exists
  have hδ (x : ℝ) : ∃ δ > 0, ∀ y ∈ Metric.closedBall x δ, |F y - F x| < ε / 2 := by
    have h2 := (hF.tendsto x).eventually (Metric.ball_mem_nhds (F x) (half_pos hε))
    obtain ⟨δ, hδ, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
    exact ⟨δ, hδ, fun y hy => by simpa [Real.dist_eq] using h3 hy⟩
  choose δ hδ0 hδ1 using hδ
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := A) (b := B)).elim_nhds_subcover
    (fun x => Metric.ball x (δ x)) fun x _ => Metric.ball_mem_nhds x (hδ0 x)
  refine ⟨insert A (insert B (t.image (fun x => x - δ x) ∪ t.image fun x => x + δ x)),
    fun G hG hG0 hG1 hs y => ?_⟩
  have hF0 (x : ℝ) : 0 ≤ F x := hmono.le_of_tendsto h0 x
  have hF1 (x : ℝ) : F x ≤ 1 := hmono.ge_of_tendsto h1 x
  have hsA := abs_lt.1 (hs A (by simp))
  have hsB := abs_lt.1 (hs B (by simp))
  rcases lt_or_ge y A with hy | hy
  · have h2 := hG hy.le
    have h3 := hmono hy.le
    rw [abs_lt]
    constructor <;> linarith [hF0 y, hG0 y]
  rcases lt_or_ge B y with hy' | hy'
  · have h2 := hG hy'.le
    have h3 := hmono hy'.le
    rw [abs_lt]
    constructor <;> linarith [hF1 y, hG1 y]
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht ⟨hy, hy'⟩)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxy
  have hu := abs_lt.1 (hs (x - δ x) (by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))))
  have hw := abs_lt.1 (hs (x + δ x) (by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))))
  have hu' := abs_lt.1 (hδ1 x (x - δ x) (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (hδ0 x)]))
  have hw' := abs_lt.1 (hδ1 x (x + δ x) (by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hδ0 x)]))
  have h2 : x - δ x ≤ y := by linarith
  have h3 : y ≤ x + δ x := by linarith
  rw [abs_lt]
  constructor <;> linarith [hG h2, hG h3, hmono h2, hmono h3]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem exists_finset_real_Iic (hν : Continuous fun t => ν.real (Iic t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℝ, ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∀ t ∈ s, |μ.real (Iic t) - ν.real (Iic t)| < ε) →
        ∀ t, |μ.real (Iic t) - ν.real (Iic t)| < 2 * ε := by
  simp only [← cdf_eq_real] at hν ⊢
  obtain ⟨s, hs⟩ := exists_finset_abs_sub_lt hν (monotone_cdf ν) (tendsto_cdf_atBot ν)
    (tendsto_cdf_atTop ν) hε
  refine ⟨s, fun μ hμ h t => ?_⟩
  simp only [← cdf_eq_real] at h ⊢
  exact hs (cdf μ) (monotone_cdf μ) (cdf_nonneg μ) (cdf_le_one μ) h t

 
theorem tendstoUniformly_real_Iic {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hν : Continuous fun t => ν.real (Iic t))
    (h : ∀ t, Tendsto (fun i => (μ i).real (Iic t)) l (𝓝 (ν.real (Iic t)))) :
    TendstoUniformly (fun i t => (μ i).real (Iic t)) (fun t => ν.real (Iic t)) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_finset_real_Iic hν (half_pos hε)
  have h1 : ∀ᶠ i in l, ∀ t ∈ s, |(μ i).real (Iic t) - ν.real (Iic t)| < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro t _
    have h2 := (h t).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [h2] with i hi
    simpa [Real.dist_eq] using hi
  filter_upwards [h1] with i hi t
  rw [dist_comm, Real.dist_eq]
  linarith [hs (μ i) inferInstance hi t]




theorem tendsto_measure_exists_abs_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Measure Ω}
    {L : ℕ → Ω → Measure ℝ} [∀ n ω, IsProbabilityMeasure (L n ω)]
    (hν : Continuous fun t => ν.real (Iic t))
    (h : ∀ t, TendstoInMeasure S (fun n ω => (L n ω).real (Iic t)) atTop fun _ => ν.real (Iic t))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => S {ω | ∃ t, ε ≤ |(L n ω).real (Iic t) - ν.real (Iic t)|}) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := exists_finset_real_Iic hν (half_pos hε)
  have h1 : Tendsto (fun n => ∑ t ∈ s,
      S {ω | ε / 2 ≤ |(L n ω).real (Iic t) - ν.real (Iic t)|}) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum s fun t _ =>
      tendstoInMeasure_iff_norm.1 (h t) (ε / 2) (half_pos hε)
    simpa only [Real.norm_eq_abs, Finset.sum_const_zero] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le s _)
  obtain ⟨t, ht⟩ := hω
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hcon
  have h2 := hs (L n ω) inferInstance (fun t ht => hcon t ht) t
  linarith

end CovarianceLoss.PersistentCoverage
