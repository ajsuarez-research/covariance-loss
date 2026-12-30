import CovarianceLoss.Intervention.HilbertCLT
import CovarianceLoss.SpectralCollapse.GainAsymptotics














namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped ENNReal Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

section CrossMoment

variable (P : Measure E) [IsProbabilityMeasure P]



theorem integral_inner_next_centred {n : ℕ} {A : (Fin n → E) → H} (hA : StronglyMeasurable A)
    (hA2 : MemLp (fun ω => A (samplePrefix n ω)) 2 (Measure.infinitePi fun _ : ℕ => P))
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) :
    ∫ ω, ⟪A (samplePrefix n ω), Φ (ω n) - ∫ y, Φ y ∂P⟫ ∂(Measure.infinitePi fun _ : ℕ => P) =
      0 := by
  have hG : StronglyMeasurable fun z : (Fin n → E) × E => ⟪A z.1, Φ z.2 - ∫ y, Φ y ∂P⟫ :=
    (hA.comp_measurable measurable_fst).inner
      ((hΦ.comp_measurable measurable_snd).sub stronglyMeasurable_const)
  have hD : MemLp (fun ω : ℕ → E => Φ (ω n) - ∫ y, Φ y ∂P) 2
      (Measure.infinitePi fun _ : ℕ => P) :=
    (StepWeights.memLp_next P hi n).sub (memLp_const _)
  have h0 : ∫ y, (Φ y - ∫ z, Φ z ∂P) ∂P = 0 := by
    rw [integral_sub (hi.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hi' : Integrable (fun y => Φ y - ∫ z, Φ z ∂P) P :=
    (hi.integrable one_le_two).sub (integrable_const _)
  rw [integral_prefix_next_of_integrable P hG (integrable_inner_of_memLp hA2 hD)]
  have h1 (x : Fin n → E) : ∫ y, ⟪A x, Φ y - ∫ z, Φ z ∂P⟫ ∂P = 0 := by
    rw [integral_inner (𝕜 := ℝ) hi', h0, inner_zero_right]
  simp only [h1, integral_zero]

end CrossMoment

variable (w : StepWeights) (Q₀ : Measure E) (P : Measure E) [IsProbabilityMeasure P]

 
theorem integral_inner_sampleMean_sum (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) (n : ℕ) :
    ∫ ω, ⟪w.sampleMean Q₀ Φ n ω - ∫ y, Φ y ∂P, ∑ i ∈ range n, (Φ (ω i) - ∫ y, Φ y ∂P)⟫
      ∂(Measure.infinitePi fun _ : ℕ => P) = (1 - w.biasFactor n) * featureVariance P Φ := by
  induction n with
  | zero => simp [StepWeights.biasFactor]
  | succ n ih =>
    set p := ∫ y, Φ y ∂P with hp
    set A : (ℕ → E) → H := fun ω => w.sampleMean Q₀ Φ n ω - p with hA
    set T : (ℕ → E) → H := fun ω => ∑ i ∈ range n, (Φ (ω i) - p) with hT
    set D : (ℕ → E) → H := fun ω => Φ (ω n) - p with hD
    have hA2 : MemLp A 2 (Measure.infinitePi fun _ : ℕ => P) :=
      (w.memLp_sampleMean Q₀ P hΦ h0 hi n).sub (memLp_const _)
    have hD2 (i : ℕ) : MemLp (fun ω : ℕ → E => Φ (ω i) - p) 2
        (Measure.infinitePi fun _ : ℕ => P) :=
      (StepWeights.memLp_next P hi i).sub (memLp_const _)
    have hT2 : MemLp T 2 (Measure.infinitePi fun _ : ℕ => P) :=
      memLp_finsetSum _ fun i _ => hD2 i
    have hAD : ∫ ω, ⟪A ω, D ω⟫ ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := by
      refine integral_inner_next_centred P
        (A := fun x : Fin n → E => ∫ z, Φ z ∂(w.opinion Q₀ n x) - p) ?_ hA2 hΦ hi
      exact (hΦ.integral_kernel (κ := w.opinion Q₀ n)).sub stronglyMeasurable_const
    have hTD : ∫ ω, ⟪T ω, D ω⟫ ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := by
      have hT' : T = fun ω => ∑ i : Fin n, (Φ (samplePrefix n ω i) - p) := by
        funext ω
        rw [hT]
        exact Finset.sum_range (fun i => Φ (ω i) - p)
      have h2 := hT2
      rw [hT'] at h2 ⊢
      refine integral_inner_next_centred P
        (A := fun x : Fin n → E => ∑ i : Fin n, (Φ (x i) - p)) ?_ h2 hΦ hi
      exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
        (hΦ.comp_measurable (measurable_pi_apply i)).sub stronglyMeasurable_const
    have hDD : ∫ ω, ‖D ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) = featureVariance P Φ := by
      have h := measurePreserving_eval_infinitePi (fun _ : ℕ => P) n
      have h1 := integral_map h.measurable.aemeasurable
        (f := fun y => ‖Φ y - p‖ ^ 2) (by
          rw [h.map_eq]
          exact ((hΦ.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable)
      rw [h.map_eq] at h1
      rw [featureVariance_eq hi]
      exact h1.symm
    have hstep (ω : ℕ → E) : ⟪w.sampleMean Q₀ Φ (n + 1) ω - p,
        ∑ i ∈ range (n + 1), (Φ (ω i) - p)⟫ =
          (1 - w n) * ⟪A ω, T ω⟫ + ((1 - w n) * ⟪A ω, D ω⟫ +
            (w n * ⟪T ω, D ω⟫ + w n * ‖D ω‖ ^ 2)) := by
      have h1 : w.sampleMean Q₀ Φ (n + 1) ω - p = (1 - w n) • A ω + w n • D ω := by
        rw [w.sampleMean_succ Q₀ hΦ h0, hA, hD]
        module
      rw [h1, sum_range_succ]
      change ⟪(1 - w n) • A ω + w n • D ω, T ω + D ω⟫ = _
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (T ω) (D ω)]
      ring
    have hi1 : Integrable (fun ω => (1 - w n) * ⟪A ω, T ω⟫) (Measure.infinitePi fun _ : ℕ => P) :=
      (integrable_inner_of_memLp hA2 hT2).const_mul _
    have hi2 : Integrable (fun ω => (1 - w n) * ⟪A ω, D ω⟫) (Measure.infinitePi fun _ : ℕ => P) :=
      (integrable_inner_of_memLp hA2 (hD2 n)).const_mul _
    have hi3 : Integrable (fun ω => w n * ⟪T ω, D ω⟫) (Measure.infinitePi fun _ : ℕ => P) :=
      (integrable_inner_of_memLp hT2 (hD2 n)).const_mul _
    have hi4 : Integrable (fun ω => w n * ‖D ω‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
      (hD2 n).norm.integrable_sq.const_mul _
    have hi34 : Integrable (fun ω => w n * ⟪T ω, D ω⟫ + w n * ‖D ω‖ ^ 2)
        (Measure.infinitePi fun _ : ℕ => P) := hi3.add hi4
    have hi234 : Integrable (fun ω => (1 - w n) * ⟪A ω, D ω⟫ +
        (w n * ⟪T ω, D ω⟫ + w n * ‖D ω‖ ^ 2)) (Measure.infinitePi fun _ : ℕ => P) := hi2.add hi34
    simp only [hstep]
    rw [integral_add hi1 hi234, integral_add hi2 hi34, integral_add hi3 hi4, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hAD, hTD, hDD, ih,
      w.biasFactor_succ]
    ring

variable [SecondCountableTopology H]




theorem integral_sampleMean_sub_empiricalMean_sq (hΦ : StronglyMeasurable Φ)
    (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖w.sampleMean Q₀ Φ n ω - empiricalMean Φ n (samplePrefix n ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) =
      w.biasFactor n ^ 2 * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
        (w.sampleFactor n - (1 - 2 * w.biasFactor n) / n) * featureVariance P Φ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set p := ∫ y, Φ y ∂P with hp
  set A : (ℕ → E) → H := fun ω => w.sampleMean Q₀ Φ n ω - p with hA
  set T : (ℕ → E) → H := fun ω => ∑ i ∈ range n, (Φ (ω i) - p) with hT
  have hA2 : MemLp A 2 (Measure.infinitePi fun _ : ℕ => P) :=
    (w.memLp_sampleMean Q₀ P hΦ h0 hi n).sub (memLp_const _)
  have hT2 : MemLp T 2 (Measure.infinitePi fun _ : ℕ => P) :=
    memLp_finsetSum _ fun i _ => (StepWeights.memLp_next P hi i).sub (memLp_const _)
  have hemp (ω : ℕ → E) : empiricalMean Φ n (samplePrefix n ω) - p = (n : ℝ)⁻¹ • T ω := by
    have h1 := smul_empiricalMean_samplePrefix Φ n ω
    rw [hT]
    simp only [sum_sub_distrib, sum_const, card_range]
    rw [← h1, smul_sub, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hn'.ne', one_smul]
  have hTT : ∫ ω, ‖T ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) = n * featureVariance P Φ := by
    have h1 := Intervention.integral_sq_norm_empiricalMean_sub hΦ hi hn
    have h2 (ω : ℕ → E) : ‖√n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)‖ ^ 2 =
        (n : ℝ)⁻¹ * ‖T ω‖ ^ 2 := by
      rw [← hp, hemp, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hn'.le, Real.norm_eq_abs, sq_abs]
      field_simp
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    rw [← h1, mul_inv_cancel_left₀ hn'.ne']
  have hsq (ω : ℕ → E) : ‖w.sampleMean Q₀ Φ n ω - empiricalMean Φ n (samplePrefix n ω)‖ ^ 2 =
      ‖A ω‖ ^ 2 + (-(2 * (n : ℝ)⁻¹) * ⟪A ω, T ω⟫ + ((n : ℝ)⁻¹) ^ 2 * ‖T ω‖ ^ 2) := by
    have h1 : w.sampleMean Q₀ Φ n ω - empiricalMean Φ n (samplePrefix n ω) =
        A ω - (n : ℝ)⁻¹ • T ω := by
      rw [← hemp, hA]
      module
    rw [h1, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hi1 : Integrable (fun ω => ‖A ω‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
    hA2.norm.integrable_sq
  have hi2 : Integrable (fun ω => -(2 * (n : ℝ)⁻¹) * ⟪A ω, T ω⟫)
      (Measure.infinitePi fun _ : ℕ => P) := (integrable_inner_of_memLp hA2 hT2).const_mul _
  have hi3 : Integrable (fun ω => ((n : ℝ)⁻¹) ^ 2 * ‖T ω‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) := hT2.norm.integrable_sq.const_mul _
  have hAA := w.integral_sampleMean_sub_sq Q₀ P hΦ h0 hi n
  have hAT := integral_inner_sampleMean_sum w Q₀ P hΦ h0 hi n
  have hi23 : Integrable (fun ω => -(2 * (n : ℝ)⁻¹) * ⟪A ω, T ω⟫ + ((n : ℝ)⁻¹) ^ 2 * ‖T ω‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) := hi2.add hi3
  simp only [hsq]
  rw [integral_add hi1 hi23, integral_add hi2 hi3, integral_const_mul, integral_const_mul,
    hTT]
  rw [← hp] at hAA hAT
  rw [hAA, hAT]
  field_simp
  ring

 
theorem mul_integral_sampleMean_sub_empiricalMean_sq (hΦ : StronglyMeasurable Φ)
    (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P) {n : ℕ} (hn : 0 < n) :
    n * ∫ ω, ‖w.sampleMean Q₀ Φ n ω - empiricalMean Φ n (samplePrefix n ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) =
      (√n * w.biasFactor n) ^ 2 * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
        (n * w.sampleFactor n - 1 + 2 * w.biasFactor n) * featureVariance P Φ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_sampleMean_sub_empiricalMean_sq w Q₀ P hΦ h0 hi hn, mul_pow, Real.sq_sqrt hn'.le]
  field_simp
  ring

section Harmonic

variable {a c : ℝ} {w}

 
theorem tendsto_biasFactor_gain (ha : 0 ≤ a) (hc : 1 / 2 < c) (hw : ∀ i, w i = c / (a + i + 1)) :
    Tendsto w.biasFactor atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => (w.biasFactor_mem n).1) ?_
    (StepWeights.tendsto_sqrt_mul_biasFactor ha hc hw)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine le_mul_of_one_le_left (w.biasFactor_mem n).1 ?_
  exact Real.one_le_sqrt.2 (by exact_mod_cast hn)

omit [SecondCountableTopology H] in


theorem tendsto_cross_moment_gain (ha : 0 ≤ a) (hc : 1 / 2 < c) (hw : ∀ i, w i = c / (a + i + 1))
    (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P) :
    Tendsto (fun n : ℕ => ∫ ω, ⟪w.sampleMean Q₀ Φ n ω - ∫ y, Φ y ∂P,
      ∑ i ∈ range n, (Φ (ω i) - ∫ y, Φ y ∂P)⟫ ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 (featureVariance P Φ)) := by
  have h1 := ((tendsto_biasFactor_gain ha hc hw).const_sub 1).mul_const (featureVariance P Φ)
  rw [sub_zero, one_mul] at h1
  exact h1.congr fun n => (integral_inner_sampleMean_sum w Q₀ P hΦ h0 hi n).symm



theorem tendsto_mul_centering_gain (ha : 0 < a) (hc : 1 / 2 < c)
    (hw : ∀ i, w i = c / (a + i + 1)) (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖w.sampleMean Q₀ Φ n ω -
      empiricalMean Φ n (samplePrefix n ω)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 ((1 - c) ^ 2 / (2 * c - 1) * featureVariance P Φ)) := by
  have h1 := ((StepWeights.tendsto_sqrt_mul_biasFactor ha.le hc hw).pow 2).mul_const
    (‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2)
  have h2 := (((StepWeights.tendsto_mul_sampleFactor_gain ha hc hw).sub_const 1).add
    ((tendsto_biasFactor_gain ha.le hc hw).const_mul 2)).mul_const (featureVariance P Φ)
  have h3 := h1.add h2
  have h4 : (0 : ℝ) ^ 2 * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
      (c ^ 2 / (2 * c - 1) - 1 + 2 * 0) * featureVariance P Φ =
        (1 - c) ^ 2 / (2 * c - 1) * featureVariance P Φ := by
    have h5 : 2 * c - 1 ≠ 0 := by linarith
    have h6 : c ^ 2 / (2 * c - 1) - 1 + 2 * 0 = (1 - c) ^ 2 / (2 * c - 1) := by
      rw [eq_div_iff h5, add_mul, sub_mul, div_mul_cancel₀ _ h5]
      ring
    rw [h6]
    ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mul_integral_sampleMean_sub_empiricalMean_sq w Q₀ P hΦ h0 hi hn).symm



theorem abs_mul_centering_critical_sub_le (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1))
    (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P) {n : ℕ} (hn : 0 < n) :
    |n * ∫ ω, ‖w.sampleMean Q₀ Φ n ω - empiricalMean Φ n (samplePrefix n ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) - 1 / 4 * Real.log n * featureVariance P Φ| ≤
      (a + 1) * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
        (1 / 4 * Real.log (a + 1) + 1 / 8 * a⁻¹ + a + 5 / 4) * featureVariance P Φ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 ≤ featureVariance P Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  have hb := w.biasFactor_mem n
  have hs := w.sampleFactor_mem n
  have hc := StepWeights.critical_bounds ha hw hn
  have hlog : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  have hinv : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
  have hbias : (√n * w.biasFactor n) ^ 2 ≤ a + 1 := by
    have h1 := StepWeights.biasFactor_le_rpow ha.le (by norm_num) hw n
    have h2 : (0 : ℝ) ≤ (a + 1) / (a + n + 1) := by positivity
    have h3 : w.biasFactor n ^ 2 ≤ (a + 1) / (a + n + 1) := by
      refine (pow_le_pow_left₀ hb.1 h1 2).trans_eq ?_
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h2]
    rw [mul_pow, Real.sq_sqrt hn'.le]
    refine (mul_le_mul_of_nonneg_left h3 hn'.le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a + 1) ha.le]
  have hs1 : a * w.sampleFactor n ≤ a := mul_le_of_le_one_right ha.le hs.2
  have hs0 : 0 ≤ a * w.sampleFactor n := mul_nonneg ha.le hs.1
  have hmid : |n * w.sampleFactor n - 1 + 2 * w.biasFactor n - 1 / 4 * Real.log n| ≤
      1 / 4 * Real.log (a + 1) + 1 / 8 * a⁻¹ + a + 5 / 4 := by
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2, hb.1, hb.2]
  rw [mul_integral_sampleMean_sub_empiricalMean_sq w Q₀ P hΦ h0 hi hn]
  have h1 : (√n * w.biasFactor n) ^ 2 * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
      (n * w.sampleFactor n - 1 + 2 * w.biasFactor n) * featureVariance P Φ -
        1 / 4 * Real.log n * featureVariance P Φ =
      (√n * w.biasFactor n) ^ 2 * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
        (n * w.sampleFactor n - 1 + 2 * w.biasFactor n - 1 / 4 * Real.log n) *
          featureVariance P Φ := by ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hbias (sq_nonneg _)
  · rw [abs_mul, abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right hmid hv

end Harmonic

section Rule

variable {a u : ℝ}

 
noncomputable def constantRefresh (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 ≤ a)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) : HarmonicRule E a :=
  (Intervention.Policy.mix (Intervention.Weights.const (fun _ => u) (fun _ => h0) fun _ => h1)
    Intervention.Policy.refresh).rule Q₀ ha

variable [IsProbabilityMeasure Q₀]



theorem tendsto_centering_constantRefresh (ha : 0 < a) (hu0 : 0 ≤ u) (hu : u < 1 / 2)
    (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖∫ y, Φ y ∂((constantRefresh Q₀ ha.le hu0
      (hu.le.trans (by norm_num))).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
          (𝓝 (u ^ 2 / (1 - 2 * u) * featureVariance P Φ)) := by
  have h1 := tendsto_mul_centering_gain (w := StepWeights.ofRefresh ha.le (fun _ => u)
    (fun _ => hu0) fun _ => hu.le.trans (by norm_num)) Q₀ P ha (c := 1 - u) (by linarith)
      (fun i => rfl) hΦ h0 hi
  have h2 : (1 - (1 - u)) ^ 2 / (2 * (1 - u) - 1) = u ^ 2 / (1 - 2 * u) := by
    congr 1 <;> ring
  rw [h2] at h1
  simp only [constantRefresh, StepWeights.opinion_ofRefresh]
  exact h1




theorem abs_centering_constantRefresh_half_sub_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P) {n : ℕ} (hn : 0 < n) :
    |n * ∫ ω, ‖∫ y, Φ y ∂((constantRefresh Q₀ ha.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) - 1 / 4 * Real.log n * featureVariance P Φ| ≤
      (a + 1) * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
        (1 / 4 * Real.log (a + 1) + 1 / 8 * a⁻¹ + a + 5 / 4) * featureVariance P Φ := by
  have h1 := abs_mul_centering_critical_sub_le (w := StepWeights.ofRefresh ha.le
    (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) fun _ => by norm_num) Q₀ P ha
      (fun i => by rw [StepWeights.ofRefresh_apply]; norm_num) hΦ h0 hi hn
  simp only [constantRefresh, StepWeights.opinion_ofRefresh]
  exact h1

end Rule

end CovarianceLoss.PrintedSteps
