import CovarianceLoss.GaussianInterval.HarmonicPath
import CovarianceLoss.GaussianInterval.RowSumCLT
import CovarianceLoss.SpectralCollapse.NoAtoms
import CovarianceLoss.SpectralCollapse.RefreshDecay
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution













namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

variable {E : Type*} {f : E → ℝ} {a c B : ℝ}

 
noncomputable def refreshPath (a c y₀ : ℝ) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  decay a c n * (y₀ + ∑ i ∈ range n, refreshWeight a c i * f (ω i))

theorem refreshPath_zero (y₀ : ℝ) (ω : ℕ → E) : refreshPath a c y₀ f 0 ω = y₀ := by
  simp [refreshPath, decay_zero]

 
theorem refreshPath_succ (ha : 0 < a) (hc : c ≤ 1) (y₀ : ℝ) (n : ℕ) (ω : ℕ → E) :
    refreshPath a c y₀ f (n + 1) ω =
      (1 - c / (a + n + 1)) * refreshPath a c y₀ f n ω + c / (a + n + 1) * f (ω n) := by
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 := decay_pos ha hc (n + 1)
  have h3 : decay a c (n + 1) * refreshWeight a c n = c / (a + n + 1) := by
    rw [refreshWeight]
    field_simp
  rw [refreshPath, sum_range_succ, ← add_assoc, mul_add, ← mul_assoc (decay a c (n + 1)) _ (f (ω n)),
    h3, decay_succ, mul_assoc]
  rfl

variable [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]



theorem exists_atom_bound (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hv : 0 < Var[f; P]) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t, P {y | f y = t} ≤ ENNReal.ofReal r := by
  have hB2 : 0 ≤ B := (abs_nonneg _).trans (hB P.nonempty_of_neZero.some)
  have key (t : ℝ) (ht : |t| ≤ B) : Var[f; P] ≤ (2 * B) ^ 2 * (1 - P.real {y | f y = t}) := by
    have hS : MeasurableSet {y | f y = t} := hf (measurableSet_singleton t)
    have h1 : Var[f; P] ≤ ∫ y, (f y - t) ^ 2 ∂P := by
      rw [← variance_sub_const hf.aestronglyMeasurable t]
      exact variance_le_expectation_sq (hf.sub_const t).aestronglyMeasurable
    have h2 : ∫ y, (f y - t) ^ 2 ∂P ≤ ∫ y, {y | f y = t}ᶜ.indicator (fun _ => (2 * B) ^ 2) y ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
        ((integrable_const _).indicator hS.compl) (ae_of_all _ fun y => ?_)
      by_cases hy : f y = t
      · have h3 : y ∉ {y | f y = t}ᶜ := fun h => h hy
        simp only [Set.indicator_of_notMem h3, hy, sub_self]
        norm_num
      · have h3 : y ∈ {y | f y = t}ᶜ := hy
        simp only [Set.indicator_of_mem h3]
        rw [← sq_abs (f y - t)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        linarith [abs_sub (f y) t, hB y]
    rw [integral_indicator hS.compl, setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub hS,
      mul_comm] at h2
    exact h1.trans h2
  have hB0 : 0 < B := by
    rcases hB2.eq_or_lt with h | h
    · have h1 := key 0 (by simpa using hB2)
      rw [← h] at h1
      norm_num at h1
      linarith
    · exact h
  set r := 1 - Var[f; P] / (2 * B) ^ 2 with hr
  have h4 : 0 < (2 * B) ^ 2 := by positivity
  have hle (t : ℝ) : P.real {y | f y = t} ≤ max r 0 := by
    by_cases ht : |t| ≤ B
    · refine le_max_of_le_left ?_
      have h1 := (div_le_iff₀' h4).2 (key t ht)
      rw [hr]
      linarith
    · have h1 : {y | f y = t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y (hy : f y = t) => ht (hy ▸ hB y)
      rw [h1, measureReal_empty]
      exact le_max_right _ _
  refine ⟨max r 0, le_max_right _ _, max_lt ?_ one_pos, fun t => ?_⟩
  · rw [hr]
    linarith [div_pos hv h4]
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hle t)

section Subcritical

variable [StandardBorelSpace E] [Nonempty E]



theorem exists_limit_sum_mul (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hmean : ∫ y, f y ∂P = 0)
    {w : ℕ → ℝ} (hw : Summable fun i => w i ^ 2) :
    ∃ S : (ℕ → E) → ℝ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ∑ i ∈ range n, w i * f (ω i)) atTop (𝓝 (S ω)) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  obtain ⟨W, hW⟩ : ∃ W, ∀ i, |w i| ≤ W := by
    have h1 : Tendsto (fun i => |w i|) atTop (𝓝 0) := by
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hw.tendsto_atTop_zero
      rw [Real.sqrt_zero] at h2
      exact h2.congr fun i => Real.sqrt_sq_eq_abs _
    obtain ⟨W, hW⟩ := h1.bddAbove_range
    exact ⟨W, fun i => hW ⟨i, rfl⟩⟩
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  set g : ∀ n : ℕ, (Fin n → E) → E → ℝ := fun n _ y => w n * f y with hg
  have hgm (n : ℕ) : StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2 :=
    ((hf.comp measurable_snd).const_mul _).stronglyMeasurable
  have hgC (n : ℕ) (x : Fin n → E) (y : E) : ‖g n x y‖ ≤ W * B := by
    rw [hg, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hW n) (hB y) (abs_nonneg _) hW0
  have hM := boundedMartingale_centredSum (P := P) hgm hgC
  have hnext (n : ℕ) (x : Fin n → E) : nextMean P g n x = 0 := by
    rw [nextMean, hg]
    simp only [integral_const_mul, hmean, mul_zero]
  have hsum (n : ℕ) (ω : ℕ → E) : centredSum P g n ω = ∑ i ∈ range n, w i * f (ω i) := by
    rw [centredSum]
    exact sum_congr rfl fun i _ => by rw [hnext, sub_zero]
  have hsq (n : ℕ) : ∫ ω, ‖centredSum P g n ω‖ ^ 2 ∂μ ≤ B ^ 2 * ∑' i, w i ^ 2 := by
    rw [integral_sq_centredSum hgm hgC]
    have h1 (i : ℕ) (x : Fin i → E) : nextVariance P g i x ≤ B ^ 2 * w i ^ 2 := by
      rw [nextVariance]
      refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := B ^ 2 * w i ^ 2)
        (ae_of_all _ fun y => ?_)).trans (by simp))
      rw [hnext, sub_zero, hg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
        sq_abs, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
    calc ∑ i ∈ range n, ∫ ω, nextVariance P g i (samplePrefix i ω) ∂μ
        ≤ ∑ i ∈ range n, B ^ 2 * w i ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          have h2 : 0 ≤ B ^ 2 * w i ^ 2 := by positivity
          refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const
            (C := B ^ 2 * w i ^ 2) (ae_of_all _ fun ω => ?_)).trans (by simp))
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact h1 i _
          · rw [nextVariance]
            exact integral_nonneg fun y => sq_nonneg _
      _ ≤ B ^ 2 * ∑' i, w i ^ 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ fun i _ => sq_nonneg _) (sq_nonneg _)
  have hL1 (n : ℕ) : eLpNorm (centredSum P g n) 1 μ ≤
      ((B ^ 2 * ∑' i, w i ^ 2 + 1).toNNReal : ℝ≥0∞) := by
    have h1 := hM.memLp n 1
    rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h1.integrable le_rfl)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ∫ ω, ‖centredSum P g n ω‖ ∂μ ≤ ∫ ω, (‖centredSum P g n ω‖ ^ 2 + 1) ∂μ := by
      refine integral_mono (h1.integrable le_rfl).norm
        ((hM.memLp n 2).norm.integrable_sq.add (integrable_const _)) fun ω => ?_
      simp only
      nlinarith [sq_nonneg (‖centredSum P g n ω‖ - 1), norm_nonneg (centredSum P g n ω)]
    rw [integral_add (hM.memLp n 2).norm.integrable_sq (integrable_const _), integral_const,
      probReal_univ, one_smul] at h2
    linarith [hsq n]
  refine ⟨(prefixFiltration E).limitProcess (centredSum P g) μ, ?_⟩
  filter_upwards [hM.martingale.submartingale.ae_tendsto_limitProcess
    ((iSup_le hL1).trans_lt ENNReal.coe_lt_top)] with ω hω
  exact hω.congr fun n => hsum n ω



theorem refreshPath_subcritical (ha : 0 < a) (hc0 : 0 < c) (hc : c < 1 / 2) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hmean : ∫ y, f y ∂P = 0) (hv : 0 < Var[f; P]) (y₀ : ℝ) :
    ∃ S : (ℕ → E) → ℝ,
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => refreshPath a c y₀ f n ω / decay a c n) atTop (𝓝 (S ω))) ∧
      (∀ z, (Measure.infinitePi fun _ : ℕ => P) {ω | S ω = z} = 0) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n : ℕ => √n * |refreshPath a c y₀ f n ω|) atTop atTop := by
  have hc1 : c ≤ 1 := by linarith
  obtain ⟨T, hT⟩ := exists_limit_sum_mul hf hB hmean (summable_refreshWeight_sq ha hc)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_atom_bound hf hB hv
  have hdiv (n : ℕ) (ω : ℕ → E) : refreshPath a c y₀ f n ω / decay a c n =
      y₀ + ∑ i ∈ range n, refreshWeight a c i * f (ω i) := by
    rw [refreshPath, mul_div_cancel_left₀ _ (decay_pos ha hc1 n).ne']
  have hatom (z : ℝ) : (Measure.infinitePi fun _ : ℕ => P) {ω | y₀ + T ω = z} = 0 := by
    have h1 := measure_tendsto_sum_eq_zero (P := P) (u := fun i y => refreshWeight a c i * f y)
      (fun i => hf.const_mul _) hr0 hr1 (fun i t => ?_) (z - y₀)
    · rw [measure_eq_zero_iff_ae_notMem] at h1 ⊢
      filter_upwards [h1, hT] with ω h2 h3 h4
      refine h2 ?_
      have h5 : T ω = z - y₀ := by
        have h6 : y₀ + T ω = z := h4
        linarith
      rw [← h5]
      exact h3
    · have h2 : {y | refreshWeight a c i * f y = t} = {y | f y = t / refreshWeight a c i} := by
        ext y
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          eq_div_iff (refreshWeight_ne_zero ha hc0.ne' hc1 i), mul_comm]
      rw [h2]
      exact hr _
  refine ⟨fun ω => y₀ + T ω, ?_, hatom, ?_⟩
  · filter_upwards [hT] with ω h1
    simp only [hdiv]
    exact h1.const_add y₀
  · have hne := measure_eq_zero_iff_ae_notMem.1 (hatom 0)
    have hscale : Tendsto (fun n : ℕ => √(n : ℝ) * decay a c n) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 - c)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      have h2 := h1.atTop_mul_pos (decayConst_pos ha hc1) (tendsto_rpow_mul_decay ha hc1)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← mul_assoc, ← Real.rpow_add hn', Real.sqrt_eq_rpow]
      congr 2
      ring
    filter_upwards [hT, hne] with ω h1 h2
    have h3 : 0 < |y₀ + T ω| := abs_pos.2 h2
    refine (hscale.atTop_mul_pos h3 (h1.const_add y₀).abs).congr fun n => ?_
    rw [refreshPath, abs_mul, abs_of_pos (decay_pos ha hc1 n), mul_assoc]

end Subcritical

end CovarianceLoss.SpectralCollapse
