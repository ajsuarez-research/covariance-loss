import CovarianceLoss.SmallGain.LocalMartingale
import CovarianceLoss.GaussianInterval.MartingaleCLT
import Mathlib.Probability.HasLaw
import StatLean.TimeSeries.ForMathlib.Probability.MartingaleCLT.BrownCLT















namespace CovarianceLoss.SmallGain

open MeasureTheory ProbabilityTheory Filter Finset BergerCorollary StatLean.TimeSeries
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {V : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ} {v : ℝ}

 
noncomputable def largeSq (X : Ω → ℝ) (ε : ℝ) : Ω → ℝ :=
  {ω | ε ≤ |X ω|}.indicator fun ω => X ω ^ 2

omit m₀ in
theorem largeSq_nonneg (X : Ω → ℝ) (ε : ℝ) (ω : Ω) : 0 ≤ largeSq X ε ω :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω

omit m₀ in
theorem largeSq_le (X : Ω → ℝ) (ε : ℝ) (ω : Ω) : largeSq X ε ω ≤ 1 * ‖X ω‖ ^ 2 := by
  rw [one_mul, Real.norm_eq_abs, sq_abs]
  exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) ω

theorem measurable_largeSq {X : Ω → ℝ} (hX : Measurable X) (ε : ℝ) : Measurable (largeSq X ε) :=
  (hX.pow_const 2).indicator (measurableSet_le measurable_const
    (continuous_abs.measurable.comp hX))

 
noncomputable def cutRow (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → ℕ → Ω → ℝ) (v : ℝ)
    (n i : ℕ) : Ω → ℝ :=
  cutNoise μ ℱ (V n) (fun _ => v + 1) i

 
@[instance_reducible]
def rowSeq (ℱ : Filtration ℕ m₀) (k : ℕ → ℕ) (n : ℕ) (i : Fin (k n + 1)) : MeasurableSpace Ω := ℱ i

theorem mem_levelSet_of_le {n i : ℕ} (hi : i < k n) {ω : Ω}
    (hω : ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω ≤ v + 1) :
    ω ∈ levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i := fun j hj =>
  (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    fun i _ _ => condSq_nonneg i ω).trans hω

variable [IsProbabilityMeasure μ]

theorem isMDSArray_cutRow (h : ∀ n, LocalDifferences μ ℱ (V n)) (k : ℕ → ℕ) (v : ℝ) :
    IsMDSArray k (fun n (i : Fin (k n)) => cutRow μ ℱ V v n i) (rowSeq ℱ k) μ where
  le_ambient _ i := ℱ.le i
  mono _ _ _ hij := ℱ.mono hij
  adapted n i := ((h n).adapted_cutNoise _ i).measurable
  memLp n i := (h n).memLp_cutNoise _ i
  condexp_zero n i := (h n).condExp_cutNoise _ i

theorem mdsCondVariance_cutRow (h : ∀ n, LocalDifferences μ ℱ (V n)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω ≤ v + 1 →
      mdsCondVariance k (fun n (i : Fin (k n)) => cutRow μ ℱ V v n i) (rowSeq ℱ k) μ n ω =
        ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω := by
  have h1 (i : ℕ) : (μ[fun ω => cutRow μ ℱ V v n i ω ^ 2 | ℱ i]) =ᵐ[μ]
      (levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i).indicator (condSq μ ℱ (V n) i) := by
    have e : (fun ω => cutRow μ ℱ V v n i ω ^ 2) =
        (levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i).indicator
          fun ω => ‖V n (i + 1) ω‖ ^ 2 := by
      funext ω
      rw [← LocalDifferences.norm_cutNoise_sq, cutRow, Real.norm_eq_abs, sq_abs]
    rw [e]
    exact (h n).condExp_cut zero_le_one ((h n).measurable_norm_sq i).aestronglyMeasurable
      (fun ω => sq_nonneg _) (fun ω => (one_mul _).ge) _
  filter_upwards [ae_all_iff.2 h1] with ω h2 h3
  have h4 : mdsCondVariance k (fun n (i : Fin (k n)) => cutRow μ ℱ V v n i) (rowSeq ℱ k) μ n ω =
      ∑ i ∈ range (k n), (μ[fun ω => cutRow μ ℱ V v n i ω ^ 2 | ℱ i]) ω :=
    (Finset.sum_range fun i => (μ[fun ω => cutRow μ ℱ V v n i ω ^ 2 | ℱ i]) ω).symm
  rw [h4]
  refine sum_congr rfl fun i hi => ?_
  rw [h2 i, Set.indicator_of_mem (mem_levelSet_of_le (mem_range.1 hi) h3)]

omit [IsProbabilityMeasure μ] in
 
theorem tendsto_measure_cutRow (hvar : TendstoInMeasure μ
    (fun n ω => ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω) atTop fun _ => v) :
    Tendsto (fun n => μ {ω | v + 1 < ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoInMeasure_iff_norm.1 hvar) 1 one_pos) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_eq_abs]
  exact le_trans (by linarith) (le_abs_self _)

theorem tendsto_mdsCondVariance_cutRow (h : ∀ n, LocalDifferences μ ℱ (V n))
    (hvar : TendstoInMeasure μ (fun n ω => ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω) atTop
      fun _ => v) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (μ {ω | δ ≤ |mdsCondVariance k (fun n (i : Fin (k n)) =>
      cutRow μ ℱ V v n i) (rowSeq ℱ k) μ n ω - v|}).toReal) atTop (𝓝 0) := by
  have h1 := ((tendstoInMeasure_iff_norm.1 hvar) δ hδ).add (tendsto_measure_cutRow hvar)
  rw [add_zero] at h1
  rw [← ENNReal.toReal_zero]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_)
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [mdsCondVariance_cutRow (v := v) (k := k) h n] with ω h3 h4
  by_cases h5 : ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω ≤ v + 1
  · refine Or.inl ?_
    have h6 : δ ≤ |mdsCondVariance k (fun n (i : Fin (k n)) => cutRow μ ℱ V v n i)
      (rowSeq ℱ k) μ n ω - v| := h4
    rw [h3 h5] at h6
    exact h6
  · exact Or.inr (not_le.1 h5)

 
theorem setIntegral_cutRow_sq (h : ∀ n, LocalDifferences μ ℱ (V n)) (n i : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∫ ω in {ω | ε ≤ |cutRow μ ℱ V v n i ω|}, cutRow μ ℱ V v n i ω ^ 2 ∂μ =
      ∫ ω, (levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i).indicator
        (condMean μ (ℱ i) (largeSq (V n (i + 1)) ε)) ω ∂μ := by
  set B := levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i with hB
  have hXm : Measurable (cutRow μ ℱ V v n i) :=
    (((h n).adapted_cutNoise (fun _ => v + 1) i).mono (ℱ.le _)).measurable
  have hm : MeasurableSet {ω | ε ≤ |cutRow μ ℱ V v n i ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hXm)
  have e : {ω | ε ≤ |cutRow μ ℱ V v n i ω|}.indicator (fun ω => cutRow μ ℱ V v n i ω ^ 2) =
      B.indicator (largeSq (V n (i + 1)) ε) := by
    funext ω
    by_cases hω : ω ∈ B
    · have h1 : cutRow μ ℱ V v n i ω = V n (i + 1) ω := by
        rw [cutRow, cutNoise, Set.indicator_of_mem hω]
      rw [Set.indicator_of_mem hω, largeSq]
      by_cases h2 : ε ≤ |cutRow μ ℱ V v n i ω|
      · rw [Set.indicator_of_mem (by exact h2), Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, ← h1]; exact h2), h1]
      · rw [Set.indicator_of_notMem (by exact h2), Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, ← h1]; exact h2)]
    · have h1 : cutRow μ ℱ V v n i ω = 0 := by
        rw [cutRow, cutNoise, Set.indicator_of_notMem hω]
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, h1, abs_zero, not_le]; exact hε)]
  rw [← integral_indicator hm, e]
  exact (h n).integral_cut zero_le_one
    (measurable_largeSq ((h n).stronglyMeasurable i).measurable ε).aestronglyMeasurable
    (largeSq_nonneg _ _) (largeSq_le _ _) _

 
theorem tendsto_lindeberg_cutRow (h : ∀ n, LocalDifferences μ ℱ (V n)) (hv : 0 ≤ v) {ε : ℝ}
    (hε : 0 < ε) (hlin : TendstoInMeasure μ (fun n ω => ∑ i ∈ range (k n),
      condMean μ (ℱ i) (largeSq (V n (i + 1)) ε) ω) atTop fun _ => 0) :
    Tendsto (fun n => ∑ i : Fin (k n), ∫ ω in {ω | ε ≤ |cutRow μ ℱ V v n i ω|},
      cutRow μ ℱ V v n i ω ^ 2 ∂μ) atTop (𝓝 0) := by
  set L : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ range (k n),
    (levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i).indicator
      (condMean μ (ℱ i) (largeSq (V n (i + 1)) ε)) ω with hL
  have hLm (n i : ℕ) : StronglyMeasurable
      ((levelSet (condSq μ ℱ (V n)) (fun _ => v + 1) i).indicator
        (condMean μ (ℱ i) (largeSq (V n (i + 1)) ε))) :=
    ((stronglyMeasurable_condMean _).indicator (measurableSet_level _ i)).mono (ℱ.le i)
  have hL0 (n : ℕ) (ω : Ω) : 0 ≤ L n ω :=
    sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => condMean_nonneg _ _) ω
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ∀ i, condMean μ (ℱ i) (largeSq (V n (i + 1)) ε) ω ≤
      condSq μ ℱ (V n) i ω := ae_all_iff.2 fun i => by
    filter_upwards [((h n).condMean_le zero_le_one (largeSq_le _ ε)).2] with ω hω
    rwa [one_mul] at hω
  have hLb (n : ℕ) : ∀ᵐ ω ∂μ, |L n ω| ≤ v + 1 := by
    filter_upwards [hb n] with ω hω
    rw [abs_of_nonneg (hL0 n ω)]
    refine le_trans (sum_le_sum fun i _ => ?_) (sum_indicator_levelSet_le
      (s := condSq μ ℱ (V n)) (n := k n) (by linarith) (fun _ _ => le_rfl) ω)
    exact Set.indicator_le_indicator (hω i)
  have hLt (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => μ {ω | δ ≤ |L n ω|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_norm.1 hlin δ hδ) (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_of_nonneg (hL0 n ω)] at hω
    rw [sub_zero, Real.norm_eq_abs]
    refine (hω.trans (sum_le_sum fun i _ => ?_)).trans (le_abs_self _)
    exact Set.indicator_le_self' (fun _ _ => condMean_nonneg _ _) ω
  have h1 := GaussianInterval.tendsto_integral_abs_of_tendsto_measure (μ := fun _ : ℕ => μ)
    (X := L) (fun n => (Finset.stronglyMeasurable_fun_sum _
      fun i _ => hLm n i).aestronglyMeasurable) hLb hLt
  refine h1.congr fun n => ?_
  simp only [abs_of_nonneg (hL0 n _)]
  rw [← Finset.sum_range fun i => ∫ ω in {ω | ε ≤ |cutRow μ ℱ V v n i ω|},
    cutRow μ ℱ V v n i ω ^ 2 ∂μ]
  simp only [setIntegral_cutRow_sq h n _ hε]
  refine integral_finsetSum _ fun i _ => ?_
  exact (integrable_condExp (m := ℱ i)).congr ((h n).condExp_cut zero_le_one
    (measurable_largeSq ((h n).stronglyMeasurable i).measurable ε).aestronglyMeasurable
    (largeSq_nonneg _ _) (largeSq_le _ _) _)

variable {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {Z : Ω' → ℝ}



theorem tendstoInDistribution_rowSum (h : ∀ n, LocalDifferences μ ℱ (V n)) (hv : 0 ≤ v)
    (hvar : TendstoInMeasure μ (fun n ω => ∑ i ∈ range (k n), condSq μ ℱ (V n) i ω) atTop
      fun _ => v)
    (hlin : ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun n ω => ∑ i ∈ range (k n),
      condMean μ (ℱ i) (largeSq (V n (i + 1)) ε) ω) atTop fun _ => 0)
    (hZ : HasLaw Z (gaussianReal 0 v.toNNReal) P) :
    TendstoInDistribution (fun n ω => ∑ i ∈ range (k n), V n (i + 1) ω) atTop Z (fun _ => μ)
      P := by
  set R : ℕ → Ω → ℝ := fun n =>
    mdsRowSum k (fun n (i : Fin (k n)) => cutRow μ ℱ V v n i) n with hR
  have hRm (n : ℕ) : AEMeasurable (R n) μ :=
    (memLp_finsetSum univ fun (i : Fin (k n)) _ =>
      (h n).memLp_cutNoise (fun _ => v + 1) i).aestronglyMeasurable.aemeasurable
  have hRlim : TendstoInDistribution R atTop Z (fun _ => μ) P := by
    refine TendstoInDistribution.of_tendsto_charFun hRm hZ.aemeasurable fun u => ?_
    rw [hZ.map_eq]
    exact mds_clt (isMDSArray_cutRow h k v) hv
      (fun δ hδ => tendsto_mdsCondVariance_cutRow h hvar hδ)
      (fun ε hε => tendsto_lindeberg_cutRow h hv hε (hlin ε hε)) u
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hRlim ?_ fun n => ?_
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_cutRow hvar) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, ← not_le]
    intro h1
    have h2 : R n ω = ∑ i ∈ range (k n), V n (i + 1) ω := by
      have h3 : R n ω = ∑ i ∈ range (k n), cutRow μ ℱ V v n i ω :=
        (Finset.sum_range fun i => cutRow μ ℱ V v n i ω).symm
      rw [h3]
      exact sum_congr rfl fun i hi =>
        cutNoise_of_mem (mem_levelSet_of_le (mem_range.1 hi) h1) le_rfl
    rw [Set.mem_ofPred_eq, Pi.sub_apply, Pi.sub_apply, h2, sub_self, Pi.zero_apply, sub_zero,
      norm_zero] at hω
    exact absurd hω (not_le.2 hε)
  · exact (Finset.stronglyMeasurable_fun_sum _
      fun i _ => (h n).stronglyMeasurable i).measurable.aemeasurable

end CovarianceLoss.SmallGain
