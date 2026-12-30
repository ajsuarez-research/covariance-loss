import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.EMetricSpace.Weak















namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem exists_seq_tendsto_ae_edist {S : ℕ → Ω → ℝ≥0∞} {U : Ω → ℝ≥0∞}
    (h : TendstoInMeasure μ S atTop U) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => S (ns i) ω) atTop (𝓝 (U ω)) := by
  have hpos (i : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ i :=
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) i
  have h1 (i : ℕ) : ∀ᶠ k in atTop, μ {ω | 2⁻¹ ^ i ≤ edist (S k ω) (U ω)} ≤ 2⁻¹ ^ i :=
    (h _ (hpos i)).eventually (ge_mem_nhds (hpos i))
  obtain ⟨ns, h2, h3⟩ := extraction_forall_of_eventually h1
  refine ⟨ns, h2, ?_⟩
  have h4 : ∑' i, μ {ω | 2⁻¹ ^ i ≤ edist (S (ns i) ω) (U ω)} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h3)
    rw [ENNReal.tsum_geometric]
    norm_num
  have h5 : Tendsto (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  filter_upwards [ae_eventually_notMem h4] with ω hω
  have h6 : ∀ᶠ i in atTop, edist (S (ns i) ω) (U ω) ≤ 2⁻¹ ^ i := by
    filter_upwards [hω] with i hi
    exact (not_le.1 hi).le
  have h7 : Tendsto (fun i : ℕ => U ω - (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 (U ω)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := U ω)) h5 (Or.inr ENNReal.zero_ne_top)
  have h8 : Tendsto (fun i : ℕ => U ω + (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 (U ω)) := by
    simpa using (tendsto_const_nhds (x := U ω)).add h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h7 h8 ?_ ?_
  · filter_upwards [h6] with i hi
    exact tsub_le_iff_right.2 ((ENNReal.edist_le_iff_le_add_right _ _ _).1 hi).2
  · filter_upwards [h6] with i hi
    exact ((ENNReal.edist_le_iff_le_add_right _ _ _).1 hi).1

 
theorem exists_fast_subseq {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * a (ms i) ≠ ∞ := by
  have h (i : ℕ) : ∀ᶠ k in atTop, ((i + 1 : ℕ) : ℝ≥0∞) * a k ≤ 2⁻¹ ^ i := by
    have h1 : Tendsto (fun k => ((i + 1 : ℕ) : ℝ≥0∞) * a k) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ha (Or.inr (ENNReal.natCast_ne_top (i + 1)))
    exact h1.eventually (ge_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) i))
  obtain ⟨ms, h1, h2⟩ := extraction_forall_of_eventually h
  refine ⟨ms, h1, ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)⟩
  rw [ENNReal.tsum_geometric]
  norm_num



theorem exists_dominating_of_tsum {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ i, AEMeasurable (S i) μ)
    (h : ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, S i ω ∂μ ≠ ∞) :
    ∃ W : Ω → ℝ, Integrable W μ ∧ (∀ᵐ ω ∂μ, ∀ i, S i ω ≠ ∞ ∧ (S i ω).toReal ≤ W ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => ((i + 1 : ℕ) : ℝ) * (S i ω).toReal) atTop (𝓝 0) := by
  have hm (i : ℕ) : AEMeasurable (fun ω => ((i + 1 : ℕ) : ℝ≥0∞) * S i ω) μ := (hS i).const_mul _
  have h1 : ∫⁻ ω, ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * S i ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp only [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    exact h
  have h2 : ∀ᵐ ω ∂μ, ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * S i ω ≠ ∞ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with ω hω using hω.ne
  refine ⟨fun ω => (∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * S i ω).toReal,
    integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) h1, ?_, ?_⟩
  · filter_upwards [h2] with ω hω i
    have h3 : S i ω ≤ ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * S i ω := by
      refine le_trans ?_ (le_tsum _ i)
      exact le_mul_of_one_le_left (zero_le) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))
    exact ⟨ne_top_of_le_ne_top hω h3, ENNReal.toReal_mono hω h3⟩
  · filter_upwards [h2] with ω hω
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω)
    refine h3.congr fun i => ?_
    rw [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast]

 
theorem ae_tendsto_zero_of_tsum {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ i, AEMeasurable (S i) μ)
    (h : ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, S i ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => S i ω) atTop (𝓝 0) := by
  have hm (i : ℕ) : AEMeasurable (fun ω => ((i + 1 : ℕ) : ℝ≥0∞) * S i ω) μ := (hS i).const_mul _
  have h1 : ∫⁻ ω, ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * S i ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp only [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    exact h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne) (fun _ => zero_le) fun i => ?_
  exact le_mul_of_one_le_left (zero_le) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))

end CovarianceLoss.GaussianInterval
