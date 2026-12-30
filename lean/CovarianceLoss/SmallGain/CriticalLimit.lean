import CovarianceLoss.SmallGain.LocalCLT
import CovarianceLoss.SmallGain.Scheme

















namespace CovarianceLoss.SmallGain

open MeasureTheory ProbabilityTheory Filter Finset BergerCorollary
open scoped Topology ENNReal

 
theorem tendsto_sum_div_log_succ {t : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun i : ℕ => (i + 1 : ℝ) * t i) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, t i) / Real.log ((n : ℝ) + 1)) atTop (𝓝 L) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (SpectralCollapse.tendsto_sum_div_log h)
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 : Tendsto t atTop (𝓝 0) := by
    have h4 := h.mul tendsto_one_div_succ
    rw [mul_zero] at h4
    refine h4.congr fun i => ?_
    have h5 : (i + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := h1.sub (h3.div_atTop h2)
  rw [sub_zero] at h4
  refine h4.congr fun n => ?_
  rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

section Tails

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {ε : ℕ → Ω → ℝ}



def TailSquares (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (ε : ℕ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
    condMean μ (ℱ i) (largeSq (ε (i + 1)) A) ω ≤ δ

omit m₀ in
theorem largeSq_anti (X : Ω → ℝ) {A A' : ℝ} (h : A ≤ A') (ω : Ω) :
    largeSq X A' ω ≤ largeSq X A ω :=
  Set.indicator_le_indicator_of_subset (fun _ hω => h.trans hω) (fun _ => sq_nonneg _) ω

 
theorem TailSquares.exists_pos (h : TailSquares μ ℱ ε) (hε : LocalDifferences μ ℱ ε) {δ : ℝ}
    (hδ : 0 < δ) : ∃ A : ℝ, 0 < A ∧ ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
      condMean μ (ℱ i) (largeSq (ε (i + 1)) A) ω ≤ δ := by
  obtain ⟨A, hA⟩ := h δ hδ
  refine ⟨max A 1, lt_max_of_lt_right one_pos, ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ i, condMean μ (ℱ i) (largeSq (ε (i + 1)) (max A 1)) ω ≤
      condMean μ (ℱ i) (largeSq (ε (i + 1)) A) ω := ae_all_iff.2 fun i =>
    condMean_mono (hε.condMean_le zero_le_one (largeSq_le _ A)).1
      (largeSq_anti _ (le_max_left _ _))
  filter_upwards [hA, h1] with ω h2 h3
  exact h2.mono fun i hi => (h3 i).trans hi

variable [IsFiniteMeasure μ]



theorem condMean_largeSq_weighted_le (h : LocalDifferences μ ℱ ε) {i : ℕ} {w : Ω → ℝ}
    (hw : Measurable[ℱ i] w) {δ A : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, |w ω| * A ≤ δ → condMean μ (ℱ i) (largeSq (fun ω => w ω * ε (i + 1) ω) δ) ω ≤
      w ω ^ 2 * condMean μ (ℱ i) (largeSq (ε (i + 1)) A) ω := by
  set B : Set Ω := {ω | |w ω| * A ≤ δ} with hB
  have hBm : MeasurableSet[ℱ i] B :=
    measurableSet_le ((continuous_abs.measurable.comp hw).mul_const A) measurable_const
  have hem := (h.stronglyMeasurable i).measurable
  have hlarge := measurable_largeSq hem A
  have hfin : CondFinite μ (ℱ i) (largeSq (ε (i + 1)) A) :=
    (h.condMean_le zero_le_one (largeSq_le _ A)).1
  have hle (ω : Ω) : B.indicator (largeSq (fun ω => w ω * ε (i + 1) ω) δ) ω ≤
      w ω ^ 2 * largeSq (ε (i + 1)) A ω := by
    have h0 : 0 ≤ w ω ^ 2 * largeSq (ε (i + 1)) A ω :=
      mul_nonneg (sq_nonneg _) (largeSq_nonneg _ _ _)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      by_cases h1 : δ ≤ |w ω * ε (i + 1) ω|
      · have h2 : A ≤ |ε (i + 1) ω| := by
          rw [abs_mul] at h1
          have h3 : 0 < |w ω| := by
            rcases (abs_nonneg (w ω)).eq_or_lt with h4 | h4
            · rw [← h4, zero_mul] at h1
              linarith
            · exact h4
          have h5 : |w ω| * A ≤ |w ω| * |ε (i + 1) ω| := le_trans hω h1
          exact le_of_mul_le_mul_left h5 h3
        rw [largeSq, largeSq, Set.indicator_of_mem (by exact h1),
          Set.indicator_of_mem (by exact h2), mul_pow]
      · rwa [largeSq, Set.indicator_of_notMem (by exact h1)]
    · rwa [Set.indicator_of_notMem hω]
  filter_upwards [condMean_mono (condFinite_mul (ℱ.le i) hlarge (hw.pow_const 2)
      (fun ω => sq_nonneg _) hfin) hle, condMean_indicator (μ := μ) (ℱ.le i) hBm
        (largeSq (fun ω => w ω * ε (i + 1) ω) δ),
    condMean_mul (μ := μ) (ℱ.le i) hlarge (hw.pow_const 2) fun ω => sq_nonneg _]
    with ω h1 h2 h3 h4
  rw [h2, h3, Set.indicator_of_mem (by exact h4)] at h1
  exact h1

end Tails

section Critical

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {M : ℝ → ℝ}
  {θ β B v : ℝ} {x b ε : ℕ → Ω → ℝ}

 
noncomputable def logWeight (b : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  -(√(Real.log ((n : ℝ) + 1)))⁻¹ * noiseWeight b (1 / 2) i ω

 
noncomputable def logRow (b ε : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  logWeight b n (i - 1) ω • ε i ω

theorem log_succ_nonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) :=
  Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

theorem logWeight_sq (b : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : logWeight b n i ω ^ 2 =
    noiseWeight b (1 / 2) i ω ^ 2 / Real.log ((n : ℝ) + 1) := by
  rw [logWeight, mul_pow, neg_sq, inv_pow, Real.sq_sqrt (log_succ_nonneg n)]
  ring

theorem tendsto_inv_sqrt_log : Tendsto (fun n : ℕ => (√(Real.log ((n : ℝ) + 1)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))

namespace QuasiAdaptive

 
theorem ae_tendsto_mul_noiseWeight_sq (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B) :
    ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ => ((i : ℝ) + 1) * noiseWeight b (1 / 2) i ω ^ 2) atTop
      (𝓝 (1 / B ^ 2)) := by
  filter_upwards [h.ae_schemePath] with ω hω
  have h1 := (tendsto_rpow_mul_stepWeight hB hω.gain_lim (1 / 2)).pow 2
  rw [div_pow, one_pow] at h1
  refine h1.congr fun i => ?_
  have h2 : (0 : ℝ) ≤ i + 1 := by positivity
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h2]
  norm_num [noiseWeight]

variable [IsProbabilityMeasure μ]

theorem localDifferences_logRow (h : QuasiAdaptive μ ℱ M B x b ε) (n : ℕ) :
    LocalDifferences μ ℱ (logRow b ε n) :=
  h.noise.weighted fun i => (h.measurable_noiseWeight (1 / 2) i).const_mul _

 
theorem tendsto_sum_condSq_logRow (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B)
    (hvar : ∀ᵐ ω ∂μ, Tendsto (fun i => condSq μ ℱ ε i ω) atTop (𝓝 v)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ range n, condSq μ ℱ (logRow b ε n) i ω) atTop
      fun _ => v / B ^ 2 := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => Finset.aestronglyMeasurable_fun_sum _
    fun i _ => ((stronglyMeasurable_condSq i).mono (ℱ.le i)).aestronglyMeasurable) ?_
  have h1 : ∀ᵐ ω ∂μ, ∀ n i, condSq μ ℱ (logRow b ε n) i ω =
      logWeight b n i ω ^ 2 * condSq μ ℱ ε i ω := ae_all_iff.2 fun n =>
    condSq_weighted h.noise fun i => (h.measurable_noiseWeight (1 / 2) i).const_mul _
  filter_upwards [h1, hvar, h.ae_tendsto_mul_noiseWeight_sq hB] with ω h2 h3 h4
  have h5 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) *
      (noiseWeight b (1 / 2) i ω ^ 2 * condSq μ ℱ ε i ω)) atTop (𝓝 (v / B ^ 2)) := by
    have h6 := h4.mul h3
    rw [one_div_mul_eq_div] at h6
    exact h6.congr fun i => by ring
  refine (tendsto_sum_div_log_succ h5).congr fun n => ?_
  rw [sum_div]
  exact sum_congr rfl fun i _ => by rw [h2, logWeight_sq]; ring

 
theorem tendsto_sum_largeSq_logRow (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B)
    (htail : TailSquares μ ℱ ε) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ range n,
      condMean μ (ℱ i) (largeSq (logRow b ε n (i + 1)) δ) ω) atTop fun _ => 0 := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => Finset.aestronglyMeasurable_fun_sum _
    fun i _ => ((stronglyMeasurable_condMean _).mono (ℱ.le i)).aestronglyMeasurable) ?_
  choose A hA hA1 using fun m : ℕ =>
    htail.exists_pos h.noise (δ := 1 / ((m : ℝ) + 1)) (by positivity)
  have h1 : ∀ᵐ ω ∂μ, ∀ m n i, |logWeight b n i ω| * A m ≤ δ →
      condMean μ (ℱ i) (largeSq (logRow b ε n (i + 1)) δ) ω ≤
        logWeight b n i ω ^ 2 * condMean μ (ℱ i) (largeSq (ε (i + 1)) (A m)) ω :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun i =>
      condMean_largeSq_weighted_le h.noise
        ((h.measurable_noiseWeight (1 / 2) i).const_mul _) hδ
  filter_upwards [h1, ae_all_iff.2 hA1, h.ae_tendsto_mul_noiseWeight_sq hB, h.ae_schemePath]
    with ω h2 h3 h4 h5
  have hbdd : ∃ C, ∀ i, |noiseWeight b (1 / 2) i ω| ≤ C := by
    have h6 : Tendsto (fun i => noiseWeight b (1 / 2) i ω ^ 2) atTop (𝓝 0) := by
      have h7 := h4.mul tendsto_one_div_succ
      rw [mul_zero] at h7
      refine h7.congr fun i => ?_
      have h8 : (i + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    obtain ⟨C, hC⟩ := h6.bddAbove_range
    refine ⟨√C, fun i => Real.abs_le_sqrt (hC ⟨i, rfl⟩)⟩
  obtain ⟨C, hC⟩ := hbdd
  rw [Metric.tendsto_nhds]
  intro τ hτ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / B ^ 2 * (1 / ((m : ℝ) + 1)) < τ := by
    have h6 := tendsto_one_div_succ.const_mul (1 / B ^ 2)
    rw [mul_zero] at h6
    exact (h6.eventually_lt_const hτ).exists
  set c : ℕ → ℝ := fun i => condMean μ (ℱ i) (largeSq (ε (i + 1)) (A m)) ω with hc
  have h6 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) *
      (noiseWeight b (1 / 2) i ω ^ 2 * max (c i) (1 / ((m : ℝ) + 1)))) atTop
        (𝓝 (1 / B ^ 2 * (1 / ((m : ℝ) + 1)))) := by
    refine (h4.mul_const (1 / ((m : ℝ) + 1))).congr' ?_
    filter_upwards [h3 m] with i hi
    rw [max_eq_right hi]
    ring
  have h7 : ∀ᶠ n : ℕ in atTop, (√(Real.log ((n : ℝ) + 1)))⁻¹ * (C * A m) ≤ δ := by
    have h8 := tendsto_inv_sqrt_log.mul_const (C * A m)
    rw [zero_mul] at h8
    exact h8.eventually_le_const hδ
  filter_upwards [(tendsto_sum_div_log_succ h6).eventually_lt_const hm, h7] with n h8 h9
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun i _ => condMean_nonneg _ _)]
  refine lt_of_le_of_lt ?_ h8
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  have h10 : |logWeight b n i ω| * A m ≤ δ := by
    rw [logWeight, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC i) (hA m).le)
      (inv_nonneg.2 (Real.sqrt_nonneg _))).trans h9
  refine (h2 m n i h10).trans ?_
  rw [logWeight_sq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
    (log_succ_nonneg n)

variable {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {Z : Ω' → ℝ}





theorem tendstoInDistribution_critical (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B)
    (hM : RegressionFunction M θ β) (hγ : β / B = 1 / 2) {η κ : ℝ} (hη : 0 < η)
    (hH : HasHolderSlope M θ β η) (hκ : 0 < κ) (hb : HasGainRate μ b B κ) (hv : 0 ≤ v)
    (hvar : ∀ᵐ ω ∂μ, Tendsto (fun i => condSq μ ℱ ε i ω) atTop (𝓝 v))
    (htail : TailSquares μ ℱ ε) (hZ : HasLaw Z (gaussianReal 0 (v / B ^ 2).toNNReal) P) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) * (x (n + 1) ω - θ)) atTop Z (fun _ => μ) P := by
  have h1 := tendstoInDistribution_rowSum (k := fun n => n) h.localDifferences_logRow
    (by positivity) (h.tendsto_sum_condSq_logRow hB hvar)
    (fun δ hδ => h.tendsto_sum_largeSq_logRow hB htail hδ) hZ
  have hxm (n : ℕ) : AEMeasurable (fun ω =>
      √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) * (x (n + 1) ω - θ)) μ :=
    ((((h.state n).mono (ℱ.le n) le_rfl).sub_const θ).const_mul _).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z h1 ?_ hxm
  refine tendstoInMeasure_of_tendsto_ae (fun n => ((hxm n).sub
    (h1.forall_aemeasurable n)).aestronglyMeasurable) ?_
  filter_upwards [h.ae_exists_tendsto_add_noise hB hM hγ.le hη hH hκ hb] with ω ⟨L, hL⟩
  have h2 := tendsto_inv_sqrt_log.mul hL
  rw [zero_mul] at h2
  refine h2.congr fun n => ?_
  have h3 : ((n : ℝ) + 1) ^ (β / B) = √((n : ℝ) + 1) := by rw [hγ, Real.sqrt_eq_rpow]
  have h4 : ∑ i ∈ range n, logRow b ε n (i + 1) ω = -(√(Real.log ((n : ℝ) + 1)))⁻¹ *
      ∑ i ∈ range n, noiseWeight b (β / B) i ω * ε (i + 1) ω := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [logRow, logWeight, hγ, smul_eq_mul, Nat.add_sub_cancel]
    ring
  simp only [Pi.sub_apply, h4, h3]
  rw [Real.sqrt_div (by positivity)]
  ring

end QuasiAdaptive

end Critical

end CovarianceLoss.SmallGain
