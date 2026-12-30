import CovarianceLoss.BergerCorollary.Truncation
import CovarianceLoss.LocalizedSampling.GaussianPath
import StatLean.TimeSeries.ForMathlib.Probability.MartingaleCLT.BrownCLT



















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H} {S : H →L[ℝ] H} {τ : ℝ}

 
noncomputable def partialPath (V : ℕ → Ω → H) (n : ℕ) (t : ℝ) (ω : Ω) : H :=
  (√n)⁻¹ • ∑ i ∈ range ⌊(n : ℝ) * t⌋₊, V (i + 1) ω






structure NoiseArray (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (S : H →L[ℝ] H)
    (τ : ℝ) : Prop extends LocalDifferences μ ℱ V where
   
  trace : TendstoInMeasure μ (fun (n : ℕ) ω =>
    ∑ i ∈ range n, condMean μ (ℱ i) (fun ω => ‖(√n)⁻¹ • V (i + 1) ω‖ ^ 2) ω) atTop fun _ => τ
   
  lindeberg : ∀ (x : H) (ε : ℝ), 0 < ε → TendstoInMeasure μ (fun (n : ℕ) ω =>
    ∑ i ∈ range n, condMean μ (ℱ i) ({ω | ε ≤ |⟪(√n)⁻¹ • V (i + 1) ω, x⟫|}.indicator
      fun ω => ⟪(√n)⁻¹ • V (i + 1) ω, x⟫ ^ 2) ω) atTop fun _ => 0
   
  projection : ∀ (x : H) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → TendstoInMeasure μ (fun (n : ℕ) ω =>
    ∑ i ∈ range ⌊(n : ℝ) * t⌋₊, condMean μ (ℱ i) (fun ω => ⟪(√n)⁻¹ • V (i + 1) ω, x⟫ ^ 2) ω) atTop
      fun _ => t * ⟪S x, x⟫

 
noncomputable def condInner (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (x : H)
    (i : ℕ) : Ω → ℝ :=
  condMean μ (ℱ i) fun ω => ⟪V (i + 1) ω, x⟫ ^ 2

theorem inner_sq_le (v x : H) : ⟪v, x⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← sq_abs, ← mul_pow, mul_comm ‖x‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2

 
def rowLevel (τ : ℝ) (n : ℕ) : ℕ → ℝ := fun _ => (τ + 1) * n

omit [InnerProductSpace ℝ H] in
theorem mem_levelSet_of_sum_le {n k : ℕ} (hk : k < n) {ω : Ω}
    (hω : ∑ i ∈ range n, condSq μ ℱ V i ω ≤ (τ + 1) * n) :
    ω ∈ levelSet (condSq μ ℱ V) (rowLevel τ n) k := fun j hj =>
  (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    fun i _ _ => condSq_nonneg i ω).trans hω

omit [InnerProductSpace ℝ H] in
theorem cutNoise_eq_of_sum_le {n k : ℕ} (hk : k < n) {ω : Ω}
    (hω : ∑ i ∈ range n, condSq μ ℱ V i ω ≤ (τ + 1) * n) :
    cutNoise μ ℱ V (rowLevel τ n) k ω = V (k + 1) ω :=
  cutNoise_of_mem (mem_levelSet_of_sum_le hk hω) le_rfl

 
theorem ae_condMean_norm_scaled (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) :
    ∀ᵐ ω ∂μ, ∀ n i : ℕ, condMean μ (ℱ i) (fun ω => ‖(√n)⁻¹ • V (i + 1) ω‖ ^ 2) ω =
      (n : ℝ)⁻¹ * condSq μ ℱ V i ω := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
  have e : (fun ω => ‖(√n)⁻¹ • V (i + 1) ω‖ ^ 2) = fun ω => (n : ℝ)⁻¹ * ‖V (i + 1) ω‖ ^ 2 := by
    funext ω
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt n.cast_nonneg]
  rw [e]
  exact condMean_const_mul (by positivity) _

 
theorem ae_condMean_inner_scaled (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (x : H) :
    ∀ᵐ ω ∂μ, ∀ n i : ℕ, condMean μ (ℱ i) (fun ω => ⟪(√n)⁻¹ • V (i + 1) ω, x⟫ ^ 2) ω =
      (n : ℝ)⁻¹ * condInner μ ℱ V x i ω := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
  have e : (fun ω => ⟪(√n)⁻¹ • V (i + 1) ω, x⟫ ^ 2) =
      fun ω => (n : ℝ)⁻¹ * ⟪V (i + 1) ω, x⟫ ^ 2 := by
    funext ω
    rw [real_inner_smul_left, mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg]
  rw [e]
  exact condMean_const_mul (by positivity) _

namespace NoiseArray

 
theorem tendsto_trace (h : NoiseArray μ ℱ V S τ) : TendstoInMeasure μ (fun (n : ℕ) ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ range n, condSq μ ℱ V i ω) atTop fun _ => τ := by
  refine h.trace.congr_left fun n => ?_
  filter_upwards [ae_condMean_norm_scaled μ ℱ V] with ω hω
  rw [mul_sum]
  exact sum_congr rfl fun i _ => hω n i

 
theorem tendsto_projection (h : NoiseArray μ ℱ V S τ) (x : H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ range ⌊(n : ℝ) * t⌋₊, condInner μ ℱ V x i ω) atTop
        fun _ => t * ⟪S x, x⟫ := by
  refine (h.projection x t ht).congr_left fun n => ?_
  filter_upwards [ae_condMean_inner_scaled μ ℱ V x] with ω hω
  rw [mul_sum]
  exact sum_congr rfl fun i _ => hω n i

 
theorem tendsto_measure_cut (h : NoiseArray μ ℱ V S τ) : Tendsto (fun n : ℕ =>
    μ {ω | (τ + 1) * n < ∑ i ∈ range n, condSq μ ℱ V i ω}) atTop (𝓝 0) := by
  have h1 := (tendstoInMeasure_iff_norm.1 h.tendsto_trace) 1 one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hω
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : τ + 1 < (n : ℝ)⁻¹ * ∑ i ∈ range n, condSq μ ℱ V i ω := by
      rw [inv_mul_eq_div, lt_div_iff₀ hn']
      exact hω
    rw [Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)

theorem trace_nonneg [NeZero μ] (h : NoiseArray μ ℱ V S τ) : 0 ≤ τ := by
  by_contra hτ
  rw [not_le] at hτ
  have h1 := (tendstoInMeasure_iff_norm.1 h.tendsto_trace) (-τ) (by linarith)
  have h2 (n : ℕ) : {ω | -τ ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ range n, condSq μ ℱ V i ω - τ‖} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
    have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, condSq μ ℱ V i ω :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => condSq_nonneg i ω)
    exact le_trans (by linarith) (le_abs_self _)
  simp only [h2] at h1
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h1))

end NoiseArray

end CovarianceLoss.BergerCorollary
