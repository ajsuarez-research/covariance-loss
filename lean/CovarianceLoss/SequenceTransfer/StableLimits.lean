import CovarianceLoss.FixedKernel.StableLimit
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Order.Group.Lattice












namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P Q : Measure Ω} {Y Y' : ℕ → Ω → ℝ} {N : Kernel Ω ℝ}



theorem tendsto_integral_mul_of_setIntegral [IsFiniteMeasure P] {g : ℕ → Ω → ℝ} {g₀ : Ω → ℝ}
    {B : ℝ} (hg : ∀ n, AEStronglyMeasurable (g n) P) (hg₀ : AEStronglyMeasurable g₀ P)
    (hB : ∀ n ω, |g n ω| ≤ B) (hB₀ : ∀ ω, |g₀ ω| ≤ B) (h0 : 0 ≤ B)
    (h : ∀ H, MeasurableSet H →
      Tendsto (fun n => ∫ ω in H, g n ω ∂P) atTop (𝓝 (∫ ω in H, g₀ ω ∂P)))
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    Tendsto (fun n => ∫ ω, Z ω * g n ω ∂P) atTop (𝓝 (∫ ω, Z ω * g₀ ω ∂P)) := by
  have hi {V G : Ω → ℝ} (hV : Integrable V P) (hG : AEStronglyMeasurable G P)
      (hGB : ∀ ω, |G ω| ≤ B) : Integrable (fun ω => V ω * G ω) P :=
    hV.mul_bdd hG (c := B) (ae_of_all _ hGB)
  refine Integrable.induction (fun Z : Ω → ℝ =>
    Tendsto (fun n => ∫ ω, Z ω * g n ω ∂P) atTop (𝓝 (∫ ω, Z ω * g₀ ω ∂P))) ?_ ?_ ?_ ?_ hZ
  · intro c s hs _
    have h1 (G : Ω → ℝ) : ∫ ω, s.indicator (fun _ => c) ω * G ω ∂P = c * ∫ ω in s, G ω ∂P := by
      rw [← integral_const_mul, ← integral_indicator hs]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ s <;> simp [hω]
    simp only [h1]
    exact (h s hs).const_mul c
  · intro V V' _ hV hV' h1 h2
    have h3 {G : Ω → ℝ} (hG : AEStronglyMeasurable G P) (hGB : ∀ ω, |G ω| ≤ B) :
        ∫ ω, (V + V') ω * G ω ∂P = ∫ ω, V ω * G ω ∂P + ∫ ω, V' ω * G ω ∂P := by
      rw [← integral_add (hi hV hG hGB) (hi hV' hG hGB)]
      exact integral_congr_ae (ae_of_all _ fun ω => by
        beta_reduce
        rw [Pi.add_apply, add_mul])
    rw [h3 hg₀ hB₀]
    exact (h1.add h2).congr fun n => (h3 (hg n) (hB n)).symm
  · refine isClosed_of_closure_subset fun V hV => ?_
    have h1 (V' : Ω →₁[P] ℝ) {G : Ω → ℝ} (hG : AEStronglyMeasurable G P)
        (hGB : ∀ ω, |G ω| ≤ B) : |∫ ω, V ω * G ω ∂P - ∫ ω, V' ω * G ω ∂P| ≤ B * dist V V' := by
      rw [← integral_sub (hi (L1.integrable_coeFn V) hG hGB) (hi (L1.integrable_coeFn V') hG hGB),
        dist_eq_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ ?_ ?_)
      · exact ((hi (L1.integrable_coeFn V) hG hGB).sub (hi (L1.integrable_coeFn V') hG hGB)).abs
      · exact (L1.integrable_coeFn (V - V')).norm.const_mul B
      · filter_upwards [Lp.coeFn_sub V V'] with ω hω
        rw [hω, Pi.sub_apply, ← sub_mul, abs_mul, mul_comm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hGB ω) (abs_nonneg _)
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨V', hV', hd⟩ := Metric.mem_closure_iff.1 hV (ε / (3 * (B + 1))) (by positivity)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hV' (ε / 3) (by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    have h2 : B * dist V V' ≤ ε / 3 := by
      have h3 : B * dist V V' ≤ (B + 1) * (ε / (3 * (B + 1))) :=
        mul_le_mul (by linarith) hd.le dist_nonneg (by linarith)
      refine h3.trans (le_of_eq ?_)
      field_simp
    have h4 := abs_le.1 ((h1 V' (hg n) (hB n)).trans h2)
    have h5 := abs_le.1 ((h1 V' hg₀ hB₀).trans h2)
    have h6 := abs_lt.1 (hn₀ n hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  · intro V V' he _ hV
    have h1 (G : Ω → ℝ) : ∫ ω, V ω * G ω ∂P = ∫ ω, V' ω * G ω ∂P :=
      integral_congr_ae (he.mono fun ω hω => by beta_reduce; rw [hω])
    simpa only [h1] using hV

theorem abs_integral_kernel_le [IsMarkovKernel N] (φ : BoundedContinuousFunction ℝ ℝ) (ω : Ω) :
    |∫ z, φ z ∂N ω| ≤ ‖φ‖ :=
  abs_integral_le_of_abs_le fun z => φ.norm_coe_le_norm z

theorem stronglyMeasurable_integral_kernel [IsMarkovKernel N]
    (φ : BoundedContinuousFunction ℝ ℝ) : StronglyMeasurable fun ω => ∫ z, φ z ∂N ω :=
  φ.continuous.stronglyMeasurable.integral_kernel (κ := N)

 
theorem tendsto_integral_mul_of_stableLimit [IsFiniteMeasure P] [IsMarkovKernel N]
    (hY : ∀ n, Measurable (Y n)) (h : StableLimit P Y N) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ ω, Z ω * φ (Y n ω) ∂P) atTop
      (𝓝 (∫ ω, Z ω * ∫ z, φ z ∂N ω ∂P)) := by
  refine tendsto_integral_mul_of_setIntegral (B := ‖φ‖)
    (fun n => (φ.continuous.measurable.comp (hY n)).aestronglyMeasurable)
    (stronglyMeasurable_integral_kernel φ).aestronglyMeasurable
    (fun n ω => φ.norm_coe_le_norm (Y n ω)) (abs_integral_kernel_le φ) (norm_nonneg φ)
    (fun H hH => ?_) hZ
  have h1 := h (H.indicator 1) (measurable_one.indicator hH) 1 (fun ω => by
    by_cases hω : ω ∈ H <;> simp [hω]) φ
  have h2 (G : Ω → ℝ) : ∫ ω, H.indicator 1 ω * G ω ∂P = ∫ ω in H, G ω ∂P := by
    rw [← integral_indicator hH]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ H <;> simp [hω]
  simpa only [h2, Function.comp_apply] using h1



theorem stableLimit_iff_tendstoInDistribution [IsProbabilityMeasure P] [IsMarkovKernel N]
    (hY : ∀ n, Measurable (Y n)) :
    StableLimit P Y N ↔ ∀ H, MeasurableSet H → ∀ [IsProbabilityMeasure P[|H]],
      TendstoInDistribution Y atTop id (fun _ => P[|H]) (N ∘ₘ P[|H]) := by
  have hmix (H : Set Ω) (φ : BoundedContinuousFunction ℝ ℝ) :
      ∫ y, φ (id y) ∂(N ∘ₘ P[|H]) = ∫ ω, ∫ z, φ z ∂N ω ∂P[|H] :=
    integral_mixture φ.continuous.stronglyMeasurable φ.norm_coe_le_norm
  constructor
  · intro h H hH _
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => (hY n).aemeasurable) aemeasurable_id).2 fun φ => ?_
    rw [hmix]
    exact h.tendsto_cond hH φ
  · intro h Z hZ D hD φ
    refine tendsto_integral_mul_of_setIntegral (B := ‖φ‖)
      (fun n => (φ.continuous.measurable.comp (hY n)).aestronglyMeasurable)
      (stronglyMeasurable_integral_kernel φ).aestronglyMeasurable
      (fun n ω => φ.norm_coe_le_norm (Y n ω)) (abs_integral_kernel_le φ) (norm_nonneg φ)
      (fun H hH => ?_) (integrable_of_abs_le hZ hD)
    by_cases h0 : P H = 0
    · simp only [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
      exact tendsto_const_nhds
    have := cond_isProbabilityMeasure h0
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => (hY n).aemeasurable) aemeasurable_id).1 (h H hH) φ
    rw [hmix] at h1
    have hr : P.real H ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩
    have h2 (G : Ω → ℝ) : ∫ ω in H, G ω ∂P = P.real H * ∫ ω, G ω ∂P[|H] := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← mul_assoc, ← measureReal_def, mul_inv_cancel₀ hr, one_mul]
    simp only [h2]
    exact h1.const_mul _



theorem stableLimit_of_absolutelyContinuous [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsMarkovKernel N] (hY : ∀ n, Measurable (Y n)) (h : StableLimit Q Y N) (hPQ : P ≪ Q) :
    StableLimit P Y N := by
  intro Z hZ D hD φ
  have hi : Integrable (fun ω => (P.rnDeriv Q ω).toReal * Z ω) Q :=
    Measure.integrable_toReal_rnDeriv.mul_bdd hZ.aestronglyMeasurable (c := D) (ae_of_all _ hD)
  have h1 (G : Ω → ℝ) :
      ∫ ω, Z ω * G ω ∂P = ∫ ω, (P.rnDeriv Q ω).toReal * Z ω * G ω ∂Q := by
    rw [← integral_rnDeriv_smul hPQ]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [smul_eq_mul, mul_assoc])
  simp only [h1]
  exact tendsto_integral_mul_of_stableLimit hY h hi φ

 
theorem stableLimit_of_tendstoInMeasure_sub [IsProbabilityMeasure P] [IsMarkovKernel N]
    (hY : ∀ n, Measurable (Y n)) (hY' : ∀ n, Measurable (Y' n)) (h : StableLimit P Y N)
    (hd : TendstoInMeasure P (fun n ω => Y' n ω - Y n ω) atTop fun _ => 0) :
    StableLimit P Y' N := by
  refine (stableLimit_iff_tendstoInDistribution hY').2 fun H hH hp => ?_
  refine tendstoInDistribution_of_tendstoInMeasure_sub Y' id
    ((stableLimit_iff_tendstoInDistribution hY).1 h H hH) (fun ε hε => ?_)
    fun n => (hY' n).aemeasurable
  have h0 : P H ≠ 0 := fun h0 => by
    have h1 : P[|H] Set.univ = 0 := by
      rw [cond_eq_zero_of_meas_eq_zero h0]
      rfl
    exact one_ne_zero (measure_univ.symm.trans h1)
  have h2 := ENNReal.Tendsto.const_mul (a := (P H)⁻¹) (hd ε hε) (Or.inr (ENNReal.inv_ne_top.2 h0))
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

 
theorem stableLimit_dirac_zero_iff [IsProbabilityMeasure P] (hY : ∀ n, Measurable (Y n)) :
    StableLimit P Y (Kernel.const Ω (Measure.dirac 0)) ↔ TendstoInMeasure P Y atTop fun _ => 0 := by
  constructor
  · intro h
    let φ : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min |x| 1) (by fun_prop) 1
        fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
          exact min_le_right _ _
    have hφ (x : ℝ) : φ x = min |x| 1 := rfl
    have h1 := h (fun _ => 1) measurable_const 1 (fun _ => by simp) φ
    simp only [Kernel.const_apply, integral_dirac, hφ, abs_zero, one_mul,
      min_eq_left zero_le_one, integral_zero] at h1
    refine tendstoInMeasure_iff_measureReal_norm.2 fun ε hε => ?_
    have hδ : 0 < min ε 1 := lt_min hε one_pos
    have h2 := h1.const_mul (min ε 1)⁻¹
    rw [mul_zero] at h2
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h2
    have hm : Measurable fun ω => min |Y n ω| 1 := (measurable_abs.comp (hY n)).min measurable_const
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => min |Y n ω| 1)
      (ae_of_all _ fun ω => le_min (abs_nonneg _) zero_le_one)
      (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
        exact min_le_right _ _)) (min ε 1)
    rw [← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω => ?_)
      (measure_ne_top _ _)) hδ.le).trans h3
    rw [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
    exact min_le_min hω le_rfl
  · intro h
    refine stableLimit_of_tendstoInMeasure_sub (Y := fun _ _ => 0) (fun _ => measurable_const) hY
      (fun Z _ _ _ φ => ?_) (by simpa only [sub_zero] using h)
    simp only [Kernel.const_apply, integral_dirac]
    exact tendsto_const_nhds

end CovarianceLoss.SequenceTransfer
