import CovarianceLoss.CellStreams.ContinuationSplit
import CovarianceLoss.ContinuationLimit.VectorPath





















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section General

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ F] [CompleteSpace F] in
 
theorem integral_norm_sq_le_of_ae_tendsto {Z : ℕ → Ω → F} {T : Ω → F} {C : ℝ}
    (hZ : ∀ k, MemLp (Z k) 2 μ) (hC : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂μ ≤ C)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (T ω))) :
    MemLp T 2 μ ∧ ∫ ω, ‖T ω‖ ^ 2 ∂μ ≤ C := by
  have h0 : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans (hC 0)
  have hm : AEStronglyMeasurable T μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hZ k).aestronglyMeasurable) hT
  have hk (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (‖Z k ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ k).norm.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC k)
  have hl : ∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal C := by
    calc ∫⁻ ω, ENNReal.ofReal (‖T ω‖ ^ 2) ∂μ
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (‖Z k ω‖ ^ 2)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hT] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hω.norm).pow 2)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (‖Z k ω‖ ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun k =>
            ((hZ k).norm.integrable_sq.1.aemeasurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
          obtain ⟨k, hk'⟩ := hc.exists
          exact hk'.trans (hk k)
  have hi : Integrable (fun ω => ‖T ω‖ ^ 2) μ := by
    refine ⟨hm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hm.norm.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal h0 hl

 
theorem integral_boundedMartingale {ℱ : Filtration ℕ m₀} {Z : ℕ → Ω → F}
    {b : ℕ → ℝ} (h : BoundedMartingale μ ℱ Z b) (k : ℕ) : ∫ ω, Z k ω ∂μ = 0 := by
  induction k with
  | zero => exact integral_eq_zero_of_ae h.start
  | succ k ih =>
    have hi (i : ℕ) : Integrable (Z i) μ := (h.memLp i 1).integrable le_rfl
    have h1 : ∫ ω, (Z (k + 1) ω - Z k ω) ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae (h.centred k)]
      simp
    rw [integral_sub (hi _) (hi _), ih, sub_zero] at h1
    exact h1

end General

section Process

variable {E : Type u} [MeasurableSpace E] {b c : ℝ} (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  (S : ProbabilityMeasure E) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Φ : E → F} {B : ℝ}

include hb hc0 hc1 in
 
theorem stronglyMeasurable_process (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    StronglyMeasurable[prefixFiltration E k] fun y : ℕ → E => ∫ z, Φ z ∂localState b c S y k := by
  have h1 : StronglyMeasurable fun x : Fin k → E =>
      ∫ z, Φ z ∂((processRule hb hc0 hc1 S).opinion k x) := hΦ.integral_kernel
  have h2 : (fun y : ℕ → E => ∫ z, Φ z ∂localState b c S y k) = fun y =>
      ∫ z, Φ z ∂((processRule hb hc0 hc1 S).opinion k (samplePrefix k y)) :=
    funext fun y => by rw [processRule_opinion]
  rw [h2]
  exact h1.comp_measurable (comap_measurable (samplePrefix k))

variable [StandardBorelSpace E] [Nonempty E]

 
theorem condExp_draw {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (k : ℕ)
    {g : (Fin k → E) × E → G} (hg : StronglyMeasurable g)
    (hi : Integrable (fun y => g (samplePrefix k y, y k)) (processLaw hb hc0 hc1 S)) :
    (processLaw hb hc0 hc1 S)[fun y => g (samplePrefix k y, y k) | prefixFiltration E k]
      =ᵐ[processLaw hb hc0 hc1 S] fun y => ∫ z, g (samplePrefix k y, z) ∂localState b c S y k := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib (measurable_samplePrefix k)
    (measurable_pi_apply k).aemeasurable hg hi
  have h2 := ae_of_ae_map (measurable_samplePrefix k).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix k).aemeasurable
      (measurable_pi_apply k).aemeasurable).mp (processLaw_predicts hb hc0 hc1 S k))
  refine h1.trans ?_
  filter_upwards [h2] with y hy
  rw [hy, processRule_opinion]

variable [CompleteSpace F] (hΦ : StronglyMeasurable Φ) (hB : ∀ z, ‖Φ z‖ ≤ B)
include hb hc0 hc1 hΦ hB

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem process_step (y : ℕ → E) (k : ℕ) :
    ∫ z, Φ z ∂localState b c S y (k + 1) - ∫ z, Φ z ∂localState b c S y k =
      (c / (b + k + 1)) • (Φ (y k) - ∫ z, Φ z ∂localState b c S y k) := by
  rw [integral_localState_succ hb hc0 hc1 hΦ hB]
  module

omit [StandardBorelSpace E] [Nonempty E] in
theorem norm_process_step_le (y : ℕ → E) (k : ℕ) :
    ‖∫ z, Φ z ∂localState b c S y (k + 1) - ∫ z, Φ z ∂localState b c S y k‖ ≤
      c * (2 * B) / (b + k + 1) := by
  have hp := isProbabilityMeasure_localState (z := y) (S₀ := (S : Measure E)) hb hc0 hc1 k
  rw [process_step hb hc0 hc1 S hΦ hB, norm_smul, Real.norm_of_nonneg (gain_mem hb hc0 hc1 k).1,
    div_mul_eq_mul_div]
  have h1 : (0 : ℝ) < b + k + 1 := by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sub_integral_le hB _) hc0) h1.le

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem process_step_eq (y : ℕ → E) (k : ℕ) :
    ∫ z, Φ z ∂localState b c S y (k + 1) - ∫ z, Φ z ∂localState b c S y k =
      (c / (b + k + 1)) • (Φ (y k) -
        ∫ z, Φ z ∂((processRule hb hc0 hc1 S).opinion k (samplePrefix k y))) := by
  rw [process_step hb hc0 hc1 S hΦ hB, processRule_opinion]

 
theorem boundedMartingale_process :
    BoundedMartingale (processLaw hb hc0 hc1 S) (prefixFiltration E)
      (fun k y => ∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E))
      fun k => c * (2 * B) / (b + k + 1) where
  start := ae_of_all _ fun y => sub_self _
  adapted k := (stronglyMeasurable_process hb hc0 hc1 S hΦ k).sub stronglyMeasurable_const
  bound k := ae_of_all _ fun y => by
    rw [sub_sub_sub_cancel_right]
    exact norm_process_step_le hb hc0 hc1 S hΦ hB y k
  centred k := by
    simp only [sub_sub_sub_cancel_right]
    obtain ⟨g, hg⟩ : ∃ g : (Fin k → E) × E → F, g = fun p => (c / (b + k + 1)) •
        (Φ p.2 - ∫ z, Φ z ∂((processRule hb hc0 hc1 S).opinion k p.1)) := ⟨_, rfl⟩
    have hm : StronglyMeasurable g := by
      rw [hg]
      exact ((hΦ.comp_measurable measurable_snd).sub
        ((hΦ.integral_kernel (κ := (processRule hb hc0 hc1 S).opinion k)).comp_measurable
          measurable_fst)).const_smul _
    have he (y : ℕ → E) : ∫ z, Φ z ∂localState b c S y (k + 1) -
        ∫ z, Φ z ∂localState b c S y k = g (samplePrefix k y, y k) := by
      rw [process_step_eq hb hc0 hc1 S hΦ hB, hg]
    have hi : Integrable (fun y : ℕ → E => g (samplePrefix k y, y k))
        (processLaw hb hc0 hc1 S) := by
      refine Integrable.of_bound (hm.comp_measurable
        ((measurable_samplePrefix k).prodMk (measurable_pi_apply k))).aestronglyMeasurable
          (c * (2 * B) / (b + k + 1)) (ae_of_all _ fun y => ?_)
      rw [← he y]
      exact norm_process_step_le hb hc0 hc1 S hΦ hB y k
    refine (condExp_congr_ae (ae_of_all _ he)).trans ((condExp_draw hb hc0 hc1 S k hm hi).trans ?_)
    refine ae_of_all _ fun y => ?_
    have hp := isProbabilityMeasure_localState (z := y) (S₀ := (S : Measure E)) hb hc0 hc1 k
    have hΦi : Integrable Φ (localState b c S y k) :=
      Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
    rw [hg, Pi.zero_apply]
    simp only [processRule_opinion]
    rw [integral_smul, integral_sub hΦi (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self, smul_zero]



theorem condExp_increment_sq (k : ℕ) :
    (processLaw hb hc0 hc1 S)[fun y => ‖∫ z, Φ z ∂localState b c S y (k + 1) -
        ∫ z, Φ z ∂localState b c S y k‖ ^ 2 | prefixFiltration E k] =ᵐ[processLaw hb hc0 hc1 S]
      fun y => (c / (b + k + 1)) ^ 2 * featureVariance (localState b c S y k) Φ := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → E) × E → ℝ, g = fun p => ‖(c / (b + k + 1)) •
      (Φ p.2 - ∫ z, Φ z ∂((processRule hb hc0 hc1 S).opinion k p.1))‖ ^ 2 := ⟨_, rfl⟩
  have hm : StronglyMeasurable g := by
    rw [hg]
    exact (((hΦ.comp_measurable measurable_snd).sub
      ((hΦ.integral_kernel (κ := (processRule hb hc0 hc1 S).opinion k)).comp_measurable
        measurable_fst)).const_smul _).norm.pow 2
  have he (y : ℕ → E) : ‖∫ z, Φ z ∂localState b c S y (k + 1) -
      ∫ z, Φ z ∂localState b c S y k‖ ^ 2 = g (samplePrefix k y, y k) := by
    rw [process_step_eq hb hc0 hc1 S hΦ hB, hg]
  have hi : Integrable (fun y : ℕ → E => g (samplePrefix k y, y k)) (processLaw hb hc0 hc1 S) := by
    refine Integrable.of_bound (hm.comp_measurable
      ((measurable_samplePrefix k).prodMk (measurable_pi_apply k))).aestronglyMeasurable
        ((c * (2 * B) / (b + k + 1)) ^ 2) (ae_of_all _ fun y => ?_)
    rw [← he y, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_process_step_le hb hc0 hc1 S hΦ hB y k) 2
  refine (condExp_congr_ae (ae_of_all _ he)).trans ((condExp_draw hb hc0 hc1 S k hm hi).trans ?_)
  refine ae_of_all _ fun y => ?_
  have hp := isProbabilityMeasure_localState (z := y) (S₀ := (S : Measure E)) hb hc0 hc1 k
  beta_reduce
  rw [featureVariance_eq (memLp_two_of_norm_le hΦ hB _), ← integral_const_mul, hg]
  simp only [processRule_opinion, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

omit [StandardBorelSpace E] [Nonempty E] hc0 hc1 hΦ hB in
theorem summable_sq_process (C : ℝ) : Summable fun k : ℕ => (C / (b + k + 1)) ^ 2 := by
  refine ((SpectralCollapse.tsum_inv_sq_bounds hb).1.mul_left (C ^ 2)).congr fun k => ?_
  rw [div_pow, div_eq_mul_inv]

omit [StandardBorelSpace E] [Nonempty E] hc0 hc1 hΦ hB in
theorem tsum_sq_process_le (C : ℝ) : ∑' k : ℕ, (C / (b + k + 1)) ^ 2 ≤ C ^ 2 / b := by
  have h1 : ∑' k : ℕ, (C / (b + k + 1)) ^ 2 = C ^ 2 * ∑' k : ℕ, ((b + k + 1) ^ 2)⁻¹ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  rw [h1, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (SpectralCollapse.tsum_inv_sq_bounds hb).2.2 (sq_nonneg _)



theorem lintegral_iSup_process_le :
    ∫⁻ y, ⨆ k, ENNReal.ofReal (‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2)
        ∂(processLaw hb hc0 hc1 S) ≤ ENNReal.ofReal (16 * c ^ 2 * B ^ 2 / b) := by
  refine (lintegral_iSup_norm_sq_le (boundedMartingale_process hb hc0 hc1 S hΦ hB)
    (summable_sq_process hb _)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := tsum_sq_process_le hb (c * (2 * B))
  have h2 : 16 * c ^ 2 * B ^ 2 / b = 4 * ((c * (2 * B)) ^ 2 / b) := by ring
  linarith



theorem measure_exists_le_process {δ : ℝ} (hδ : 0 < δ) :
    (processLaw hb hc0 hc1 S)
        {y | ∃ k, δ ≤ ‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖} ≤
      ENNReal.ofReal (16 * c ^ 2 * B ^ 2 / b / δ ^ 2) := by
  have hm (k : ℕ) : Measurable fun y : ℕ → E => ENNReal.ofReal
      (‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2) :=
    ((((stronglyMeasurable_process hb hc0 hc1 S hΦ k).mono ((prefixFiltration E).le k)).sub
      stronglyMeasurable_const).norm.pow 2).measurable.ennreal_ofReal
  have h1 : {y : ℕ → E | ∃ k, δ ≤ ‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖} ⊆
      {y | ENNReal.ofReal (δ ^ 2) ≤ ⨆ k, ENNReal.ofReal
        (‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2)} := by
    rintro y ⟨k, hk⟩
    exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hk 2)).trans
      (le_iSup (fun k => ENNReal.ofReal
        (‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2)) k)
  have hδ2 : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div
    (Measurable.iSup hm).aemeasurable hδ2 ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_div_right (lintegral_iSup_process_le hb hc0 hc1 S hΦ hB) _

 
theorem integral_process (k : ℕ) :
    ∫ y, ∫ z, Φ z ∂localState b c S y k ∂(processLaw hb hc0 hc1 S) = ∫ z, Φ z ∂(S : Measure E) := by
  have h := boundedMartingale_process hb hc0 hc1 S hΦ hB
  have h1 := integral_boundedMartingale h k
  have h2 : Integrable (fun y => ∫ z, Φ z ∂localState b c S y k) (processLaw hb hc0 hc1 S) := by
    have h3 := ((h.memLp k 1).integrable le_rfl).add
      (integrable_const (∫ z, Φ z ∂(S : Measure E)))
    exact h3.congr (ae_of_all _ fun y => sub_add_cancel _ _)
  rw [integral_sub h2 (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_eq_zero] at h1
  exact h1

 
theorem integral_featureVariance_process_le (k : ℕ) :
    ∫ y, featureVariance (localState b c S y k) Φ ∂(processLaw hb hc0 hc1 S) ≤
      featureVariance (S : Measure E) Φ := by
  have h := boundedMartingale_process hb hc0 hc1 S hΦ hB
  set m := ∫ z, Φ z ∂(S : Measure E) with hm
  have hsq : StronglyMeasurable fun z => ‖Φ z‖ ^ 2 := hΦ.norm.pow 2
  have hsqB (z : E) : ‖‖Φ z‖ ^ 2‖ ≤ B ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
  have h1 := integral_process hb hc0 hc1 S hsq hsqB k
  have h2 := h.memLp k 2
  have h3 : MemLp (fun y => ∫ z, Φ z ∂localState b c S y k) 2 (processLaw hb hc0 hc1 S) := by
    have h4 := h2.add (memLp_const m)
    refine (memLp_congr_ae (ae_of_all _ fun y => ?_)).1 h4
    simp [hm]
  have h5 : Integrable (fun y => ∫ z, ‖Φ z‖ ^ 2 ∂localState b c S y k)
      (processLaw hb hc0 hc1 S) :=
    Integrable.of_bound ((stronglyMeasurable_process hb hc0 hc1 S hsq k).mono
      ((prefixFiltration E).le k)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun y => by
        have hp := isProbabilityMeasure_localState (z := y) (S₀ := (S : Measure E)) hb hc0 hc1 k
        exact norm_integral_le_of_norm_le hsqB _)
  simp only [featureVariance]
  rw [integral_sub h5 h3.norm.integrable_sq, h1]
  refine sub_le_sub_left ?_ _
  have h6 := integral_boundedMartingale h k
  have h7 : ∫ y, (‖m‖ ^ 2 + 2 * ⟪m, ∫ z, Φ z ∂localState b c S y k - m⟫)
      ∂(processLaw hb hc0 hc1 S) = ‖m‖ ^ 2 := by
    have h8 : Integrable (fun y => 2 * ⟪m, ∫ z, Φ z ∂localState b c S y k - m⟫)
        (processLaw hb hc0 hc1 S) := ((h2.integrable one_le_two).const_inner m).const_mul 2
    rw [integral_add (integrable_const _) h8, integral_const_mul,
      integral_inner (h2.integrable one_le_two), h6, inner_zero_right, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]
  rw [← h7]
  refine integral_mono ((integrable_const _).add
    (((h2.integrable one_le_two).const_inner m).const_mul 2)) h3.norm.integrable_sq fun y => ?_
  have h9 := norm_add_sq_real m (∫ z, Φ z ∂localState b c S y k - m)
  rw [add_sub_cancel] at h9
  beta_reduce
  rw [h9]
  linarith [sq_nonneg ‖∫ z, Φ z ∂localState b c S y k - m‖]

 
theorem integral_norm_sq_process_le (k : ℕ) :
    ∫ y, ‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2
        ∂(processLaw hb hc0 hc1 S) ≤ c ^ 2 / b * featureVariance (S : Measure E) Φ := by
  have h := boundedMartingale_process hb hc0 hc1 S hΦ hB
  have hV := featureVariance_nonneg hΦ hB (S : Measure E)
  have h1 (i : ℕ) : ∫ y, ‖∫ z, Φ z ∂localState b c S y (i + 1) -
      ∫ z, Φ z ∂localState b c S y i‖ ^ 2 ∂(processLaw hb hc0 hc1 S) ≤
        (c / (b + i + 1)) ^ 2 * featureVariance (S : Measure E) Φ := by
    rw [← integral_condExp ((prefixFiltration E).le i),
      integral_congr_ae (condExp_increment_sq hb hc0 hc1 S hΦ hB i), integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_featureVariance_process_le hb hc0 hc1 S hΦ hB i)
      (sq_nonneg _)
  have h2 : ∫ y, ‖∫ z, Φ z ∂localState b c S y k - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2
      ∂(processLaw hb hc0 hc1 S) ≤
        ∑ i ∈ range k, (c / (b + i + 1)) ^ 2 * featureVariance (S : Measure E) Φ := by
    induction k with
    | zero =>
      refine (integral_eq_zero_of_ae ?_).le.trans (by simp)
      filter_upwards [h.start] with y hy
      simp [hy]
    | succ k ih =>
      rw [h.second_moment_succ k, sum_range_succ]
      simp only [sub_sub_sub_cancel_right]
      exact add_le_add ih (h1 k)
  refine h2.trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hV
  exact ((summable_sq_process hb c).sum_le_tsum _ fun _ _ => sq_nonneg _).trans
    (tsum_sq_process_le hb c)

 
theorem integral_norm_sq_terminal_le {T : (ℕ → E) → F} (hT : ∀ᵐ y ∂(processLaw hb hc0 hc1 S),
    Tendsto (fun k => ∫ z, Φ z ∂localState b c S y k) atTop (𝓝 (T y))) :
    MemLp (fun y => T y - ∫ z, Φ z ∂(S : Measure E)) 2 (processLaw hb hc0 hc1 S) ∧
      ∫ y, ‖T y - ∫ z, Φ z ∂(S : Measure E)‖ ^ 2 ∂(processLaw hb hc0 hc1 S) ≤
        c ^ 2 / b * featureVariance (S : Measure E) Φ :=
  integral_norm_sq_le_of_ae_tendsto
    (fun k => (boundedMartingale_process hb hc0 hc1 S hΦ hB).memLp k 2)
    (integral_norm_sq_process_le hb hc0 hc1 S hΦ hB) (hT.mono fun _ hy => hy.sub_const _)

omit [StandardBorelSpace E] [Nonempty E] hc0 hc1 hΦ hB in
 
theorem tsum_sq_process_tail_le (C : ℝ) (k : ℕ) :
    ∑' i : ℕ, (C / (b + (k + i : ℕ) + 1)) ^ 2 ≤ C ^ 2 / (b + k) := by
  have h1 := tsum_sq_process_le (b := b + k) (by positivity) C
  refine le_trans (le_of_eq (tsum_congr fun i => ?_)) h1
  rw [Nat.cast_add, ← add_assoc]

 
theorem integral_norm_sq_terminal_sub_le {T : (ℕ → E) → F} (hT : ∀ᵐ y ∂(processLaw hb hc0 hc1 S),
    Tendsto (fun k => ∫ z, Φ z ∂localState b c S y k) atTop (𝓝 (T y))) (k : ℕ) :
    ∫ y, ‖T y - ∫ z, Φ z ∂localState b c S y k‖ ^ 2 ∂(processLaw hb hc0 hc1 S) ≤
      4 * c ^ 2 * B ^ 2 / (b + k) := by
  have h1 := integral_norm_sq_limit_sub_le (boundedMartingale_process hb hc0 hc1 S hΦ hB)
    (T := fun y => T y - ∫ z, Φ z ∂(S : Measure E)) (hT.mono fun y hy => hy.sub_const _)
    (summable_sq_process hb _) k
  simp only [sub_sub_sub_cancel_right] at h1
  refine h1.trans ((tsum_sq_process_tail_le hb _ k).trans (le_of_eq ?_))
  ring

end Process

end CovarianceLoss.CellStreams
