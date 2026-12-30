import CovarianceLoss.BergerCorollary.Truncation
import CovarianceLoss.DriftConvergence.RobbinsSiegmund
import CovarianceLoss.SpectralCollapse.SquareMartingale














namespace CovarianceLoss.SmallGain

open MeasureTheory Filter Finset BergerCorollary
open scoped Topology ENNReal

section PullOut

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

theorem condLExp_mul_left (hm : m ≤ m₀) {X w : Ω → ℝ≥0∞} (hX : Measurable X)
    (hw : Measurable[m] w) : μ⁻[fun ω => w ω * X ω | m] =ᵐ[μ] fun ω => w ω * μ⁻[X | m] ω := by
  refine (ae_eq_condLExp hm μ (Y := fun ω => w ω * μ⁻[X | m] ω) _
    (hw.mul (measurable_condLExp m μ X)) fun s hs => ?_).symm
  have h := DriftConvergence.lintegral_mul_condLExp (μ := μ) hm hX (hw.indicator hs)
  rw [← lintegral_indicator (hm _ hs), ← lintegral_indicator (hm _ hs)]
  simpa only [← Set.indicator_mul_left] using h

 
theorem condMean_mul (hm : m ≤ m₀) {f w : Ω → ℝ} (hf : Measurable f) (hw : Measurable[m] w)
    (h0 : ∀ ω, 0 ≤ w ω) :
    condMean μ m (fun ω => w ω * f ω) =ᵐ[μ] fun ω => w ω * condMean μ m f ω := by
  filter_upwards [condLExp_mul_left (μ := μ) hm hf.ennreal_ofReal hw.ennreal_ofReal] with ω hω
  rw [condMean, condMean]
  simp only [ENNReal.ofReal_mul (h0 _)]
  rw [hω, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 ω)]

theorem condFinite_mul (hm : m ≤ m₀) {f w : Ω → ℝ} (hf : Measurable f) (hw : Measurable[m] w)
    (h0 : ∀ ω, 0 ≤ w ω) (h : CondFinite μ m f) : CondFinite μ m fun ω => w ω * f ω := by
  filter_upwards [condLExp_mul_left (μ := μ) hm hf.ennreal_ofReal hw.ennreal_ofReal, h]
    with ω hω h1
  simp only [ENNReal.ofReal_mul (h0 _)]
  rw [hω]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1

end PullOut

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H}
  {w : ℕ → Ω → ℝ}

section Weights

omit [CompleteSpace H] in
theorem _root_.CovarianceLoss.BergerCorollary.LocalDifferences.measurable_norm_sq
    (h : LocalDifferences μ ℱ V) (i : ℕ) : Measurable fun ω => ‖V (i + 1) ω‖ ^ 2 :=
  ((h.stronglyMeasurable i).norm.pow 2).measurable

variable [IsFiniteMeasure μ]

 
theorem condExp_indicator_eq_zero (h : LocalDifferences μ ℱ V) {i : ℕ} {A : Set Ω}
    (hA : MeasurableSet[ℱ i] A) (hi : Integrable (A.indicator (V (i + 1))) μ) :
    μ[A.indicator (V (i + 1)) | ℱ i] =ᵐ[μ] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) hi
    (fun s _ _ => (integrable_zero _ _ _).integrableOn) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  have hA' := ℱ.le i _ hA
  rw [setIntegral_indicator hA', h.centred i _ (hs.inter hA)
    (((integrable_indicator_iff hA').1 hi).mono_set Set.inter_subset_right)]
  simp

 
theorem _root_.CovarianceLoss.BergerCorollary.LocalDifferences.weighted
    (h : LocalDifferences μ ℱ V) (hw : ∀ i, Measurable[ℱ i] (w i)) :
    LocalDifferences μ ℱ fun i ω => w (i - 1) ω • V i ω where
  adapted i := ((hw i).mono (ℱ.mono i.le_succ) le_rfl).stronglyMeasurable.smul (h.adapted i)
  finite i := by
    have h1 := condFinite_mul (ℱ.le i) (h.measurable_norm_sq i) ((hw i).pow_const 2)
      (fun ω => sq_nonneg _) (h.finite i)
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Nat.add_sub_cancel] using h1
  centred i A hA hint := by
    simp only [Nat.add_sub_cancel] at hint ⊢
    set s : ℕ → Set Ω := fun k => A ∩ ({ω | |w i ω| ≤ k} ∩ {ω | condSq μ ℱ V i ω ≤ k}) with hs
    have hsm (k : ℕ) : MeasurableSet[ℱ i] (s k) := by
      refine hA.inter ((measurableSet_le ?_ measurable_const).inter
        (measurableSet_le (stronglyMeasurable_condSq i).measurable measurable_const))
      exact continuous_abs.measurable.comp (hw i)
    have hmono : Monotone s := fun k l hkl ω hω =>
      ⟨hω.1, le_trans (show |w i ω| ≤ k from hω.2.1) (by exact_mod_cast hkl),
        le_trans (show condSq μ ℱ V i ω ≤ k from hω.2.2) (by exact_mod_cast hkl)⟩
    have hU : ⋃ k, s k = A := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun k => Set.inter_subset_left) fun ω hω => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (max |w i ω| (condSq μ ℱ V i ω))
      exact Set.mem_iUnion.2 ⟨k, hω, (le_max_left _ _).trans hk, (le_max_right _ _).trans hk⟩
    have hzero (k : ℕ) : ∫ ω in s k, w i ω • V (i + 1) ω ∂μ = 0 := by
      have hs' := ℱ.le i _ (hsm k)
      have h1 : Integrable ((s k).indicator fun ω => ‖V (i + 1) ω‖ ^ 2) μ :=
        integrable_indicator_of_condMean_le (ℱ.le i)
          (h.measurable_norm_sq i).aestronglyMeasurable (fun ω => sq_nonneg _) (h.finite i)
          (hsm k) (K := k) (ae_of_all _ fun ω hω => hω.2.2)
      have h2 : MemLp ((s k).indicator (V (i + 1))) 2 μ := by
        refine (memLp_two_iff_integrable_sq_norm
          ((h.stronglyMeasurable i).indicator hs').aestronglyMeasurable).2 (h1.congr ?_)
        refine ae_of_all _ fun ω => ?_
        by_cases hω : ω ∈ s k <;> simp [hω]
      have h3 := h2.integrable one_le_two
      have h4 : StronglyMeasurable[ℱ i] ((s k).indicator (w i)) :=
        ((hw i).stronglyMeasurable).indicator (hsm k)
      have h5 : (s k).indicator (w i) • (s k).indicator (V (i + 1)) =
          (s k).indicator fun ω => w i ω • V (i + 1) ω := by
        funext ω
        by_cases hω : ω ∈ s k <;> simp [hω]
      have h6 : Integrable ((s k).indicator fun ω => w i ω • V (i + 1) ω) μ :=
        (integrable_indicator_iff hs').2 (hint.mono_set Set.inter_subset_left)
      have h7 := condExp_smul_of_aestronglyMeasurable_left h4.aestronglyMeasurable
        (by rw [h5]; exact h6) h3
      rw [h5] at h7
      rw [← integral_indicator hs', ← integral_condExp (ℱ.le i), integral_congr_ae h7]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_indicator_eq_zero h (hsm k) h3] with ω hω
      rw [Pi.smul_apply', hω, Pi.zero_apply, smul_zero]
    have hlim := tendsto_setIntegral_of_monotone (fun k => ℱ.le i _ (hsm k)) hmono
      (by rwa [hU])
    simp only [hzero, hU] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

omit [CompleteSpace H] in
 
theorem condSq_weighted (h : LocalDifferences μ ℱ V) (hw : ∀ i, Measurable[ℱ i] (w i)) :
    ∀ᵐ ω ∂μ, ∀ i, condSq μ ℱ (fun i ω => w (i - 1) ω • V i ω) i ω =
      w i ω ^ 2 * condSq μ ℱ V i ω := by
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [condMean_mul (μ := μ) (ℱ.le i) (h.measurable_norm_sq i) ((hw i).pow_const 2)
    fun ω => sq_nonneg _] with ω hω
  rw [condSq, condSq, ← hω]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Nat.add_sub_cancel]

end Weights



theorem _root_.CovarianceLoss.BergerCorollary.LocalDifferences.ae_exists_tendsto_sum
    [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace H] (h : LocalDifferences μ ℱ V) :
    ∀ᵐ ω ∂μ, (Summable fun i => condSq μ ℱ V i ω) →
      ∃ l, Tendsto (fun n => ∑ i ∈ range n, V (i + 1) ω) atTop (𝓝 l) := by
  have h1 (L : ℕ) : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ i ∈ range n,
      cutNoise μ ℱ V (fun _ => (L : ℝ)) i ω) atTop (𝓝 l) := by
    set M : ℕ → Ω → H := fun n ω => ∑ i ∈ range n, cutNoise μ ℱ V (fun _ => (L : ℝ)) i ω with hM
    have hL (n : ℕ) : MemLp (M n) 2 μ := memLp_finsetSum _ fun i _ => h.memLp_cutNoise _ i
    have hmart : Martingale M ℱ μ := by
      refine martingale_of_condExp_sub_eq_zero_nat (fun n => Finset.stronglyMeasurable_fun_sum _
        fun i hi => (h.adapted_cutNoise _ i).mono (ℱ.mono (mem_range.1 hi)))
        (fun n => (hL n).integrable one_le_two) fun n => ?_
      have h2 : M (n + 1) - M n = cutNoise μ ℱ V (fun _ => (L : ℝ)) n := by
        funext ω
        simp only [hM, Pi.sub_apply, sum_range_succ, add_sub_cancel_left]
      rw [h2]
      exact h.condExp_cutNoise _ n
    have hsq (n : ℕ) : ∫ ω, ‖M n ω‖ ^ 2 ∂μ ≤ L := by
      have h2 := integral_norm_sum_sq_le (fun i => h.memLp_cutNoise (fun _ => (L : ℝ)) i)
        (fun i => h.adapted_cutNoise _ i) (fun i => h.condExp_cutNoise _ i)
        (fun _ => ContinuousLinearMap.id ℝ H) n
      simp only [ContinuousLinearMap.id_apply] at h2
      refine h2.trans (le_trans (sum_le_sum fun i _ => ?_)
        (h.sum_integral_norm_cutNoise_sq_le (n := n) (Nat.cast_nonneg L) fun _ _ => le_rfl))
      refine mul_le_of_le_one_left (integral_nonneg fun ω => sq_nonneg _) ?_
      exact pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    obtain ⟨T, -, -, hT, -⟩ :=
      SpectralCollapse.exists_limit_of_integral_norm_sq_le hmart hL hsq
    filter_upwards [hT] with ω hω
    exact ⟨T ω, hω⟩
  filter_upwards [ae_all_iff.2 h1] with ω hω hs
  obtain ⟨L, hL⟩ := exists_nat_ge (∑' i, condSq μ ℱ V i ω)
  obtain ⟨l, hl⟩ := hω L
  refine ⟨l, hl.congr fun n => sum_congr rfl fun i _ => cutNoise_of_mem (n := i) ?_ le_rfl⟩
  exact fun j _ => (hs.sum_le_tsum _ fun i _ => condSq_nonneg i ω).trans hL

end CovarianceLoss.SmallGain
