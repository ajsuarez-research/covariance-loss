import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences












namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {V F : ℕ → ℕ → ℝ} {g : ℝ → ℝ}

 
theorem eventually_forall_abs_sub_lt_of_sequences (hg : Continuous g)
    (h : ∀ (φ j : ℕ → ℕ) (v : ℝ), StrictMono φ → v ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun i => V (φ i) (j i)) atTop (𝓝 v) →
        Tendsto (fun i => F (φ i) (j i)) atTop (𝓝 (g v)))
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ j, V n j ∈ Icc ε (1 - ε) → |F n j - g (V n j)| < δ := by
  by_contra hcon
  have h1 : ∃ᶠ n in atTop, ∃ j, V n j ∈ Icc ε (1 - ε) ∧ δ ≤ |F n j - g (V n j)| := by
    refine (not_eventually.1 hcon).mono fun n hn => ?_
    push Not at hn
    exact hn
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
  choose j hj1 hj2 using h2
  obtain ⟨v, hv, ψ, hψ, h3⟩ := isCompact_Icc.tendsto_subseq hj1
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hε.trans_le hv.1, by linarith [hv.2]⟩
  have h4 := h (φ ∘ ψ) (j ∘ ψ) v (hφ.comp hψ) hv' h3
  have h5 := (h4.sub ((hg.tendsto v).comp h3)).abs
  rw [sub_self, abs_zero] at h5
  obtain ⟨i, hi⟩ := (h5.eventually (gt_mem_nhds hδ)).exists
  exact absurd (hj2 (ψ i)) (not_le.2 hi)

 
theorem exists_measure_compl_Ioo_lt {β : Measure ℝ} [IsFiniteMeasure β]
    (hβ : ∀ᵐ v ∂β, v ∈ Ioo (0 : ℝ) 1) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ β (Ioo ε (1 - ε))ᶜ < δ := by
  set S : ℕ → Set ℝ := fun i => (Ioo (1 / ((i : ℝ) + 1)) (1 - 1 / ((i : ℝ) + 1)))ᶜ with hS
  have hmono : Antitone S := by
    intro i k hik
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hik)
    exact compl_subset_compl.2 (Ioo_subset_Ioo h1 (by linarith))
  have h2 := tendsto_measure_iInter_atTop (μ := β) (s := S)
    (fun i => measurableSet_Ioo.compl.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  have h3 : β (⋂ i, S i) = 0 := by
    refine measure_mono_null (fun v hv => ?_) (ae_iff.1 hβ)
    intro h4
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min h4.1 (sub_pos.2 h4.2))
    refine mem_iInter.1 hv i ⟨hi.trans_le (min_le_left _ _), ?_⟩
    linarith [hi.trans_le (min_le_right v (1 - v))]
  rw [h3] at h2
  obtain ⟨i, hi⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨1 / ((i : ℝ) + 1), by positivity, hi⟩

 
theorem tendsto_integral_of_clock {P : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (P n)]
    {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : ∀ᵐ v ∂β, v ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n => ((P n).map (V n)).toProbabilityMeasure) atTop
      (𝓝 β.toProbabilityMeasure)) {C : ℝ} (hF : ∀ n j, |F n j| ≤ C) (hg : Continuous g)
    (hgC : ∀ v, |g v| ≤ C)
    (h : ∀ (φ j : ℕ → ℕ) (v : ℝ), StrictMono φ → v ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun i => V (φ i) (j i)) atTop (𝓝 v) →
        Tendsto (fun i => F (φ i) (j i)) atTop (𝓝 (g v))) :
    Tendsto (fun n => ∫ j, F n j ∂(P n)) atTop (𝓝 (∫ v, g v ∂β)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  have hVm (n : ℕ) : Measurable (V n) := measurable_of_countable _
  have hFi (n : ℕ) : Integrable (F n) (P n) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C (ae_of_all _ (hF n))
  have hgi (n : ℕ) : Integrable (fun j => g (V n j)) (P n) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ fun j => hgC _)
  have h1 : Tendsto (fun n => ∫ j, g (V n j) ∂(P n)) atTop (𝓝 (∫ v, g v ∂β)) := by
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hgC)
    refine h2.congr fun n => ?_
    rw [Measure.coe_toProbabilityMeasure]
    exact integral_map (hVm n).aemeasurable hg.aestronglyMeasurable
  refine h1.congr_dist (Metric.tendsto_nhds.2 fun δ hδ => ?_)
  have hδ1 : 0 < δ / (4 * C + 4) := by positivity
  obtain ⟨ε, hε, h3⟩ := exists_measure_compl_Ioo_lt hβ (ENNReal.ofReal_pos.2 hδ1)
  have h4 : ∀ᶠ n in atTop, (P n).map (V n) (Ioo ε (1 - ε))ᶜ < ENNReal.ofReal (δ / (4 * C + 4)) := by
    have h5 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (isOpen_Ioo (a := ε) (b := 1 - ε)).isClosed_compl
    exact eventually_lt_of_limsup_lt (h5.trans_lt h3)
  filter_upwards [h4, eventually_forall_abs_sub_lt_of_sequences hg h hε
    (by positivity : 0 < δ / 4)] with n hn1 hn2
  set D : Set ℕ := V n ⁻¹' (Ioo ε (1 - ε))ᶜ with hD
  have hDm : MeasurableSet D := .of_discrete
  have h6 : (P n).real D ≤ δ / (4 * C + 4) := by
    rw [Measure.map_apply (hVm n) measurableSet_Ioo.compl] at hn1
    exact ENNReal.toReal_le_of_le_ofReal hδ1.le hn1.le
  have h7 (j : ℕ) : |g (V n j) - F n j| ≤ δ / 4 + D.indicator (fun _ => 2 * C) j := by
    by_cases hj : j ∈ D
    · rw [indicator_of_mem hj]
      have h8 := (abs_sub (g (V n j)) (F n j)).trans (add_le_add (hgC _) (hF n j))
      linarith
    · rw [indicator_of_notMem hj, add_zero, abs_sub_comm]
      exact (hn2 j (Ioo_subset_Icc_self (not_not.1 hj))).le
  have h8 : Integrable (fun j => δ / 4 + D.indicator (fun _ => 2 * C) j) (P n) :=
    (integrable_const _).add ((integrable_const _).indicator hDm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq,
    ← integral_sub (hgi n) (hFi n)]
  calc |∫ j, (g (V n j) - F n j) ∂(P n)| ≤ ∫ j, |g (V n j) - F n j| ∂(P n) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ j, (δ / 4 + D.indicator (fun _ => 2 * C) j) ∂(P n) :=
        integral_mono ((hgi n).sub (hFi n)).abs h8 h7
    _ = δ / 4 + (P n).real D * (2 * C) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hDm), integral_const,
          probReal_univ, one_smul, integral_indicator_const _ hDm, smul_eq_mul]
    _ ≤ δ / 4 + δ / (4 * C + 4) * (2 * C) := by gcongr
    _ < δ := by
        have h9 : δ / (4 * C + 4) * (2 * C) ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

end CovarianceLoss.GaussianInterval
