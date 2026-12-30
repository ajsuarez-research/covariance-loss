import CovarianceLoss.GaussianInterval.BlockMaximal
import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.Intervention.HuntLemma
import Mathlib.Probability.ConditionalProbability





















namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology ENNReal

section Conditioning

variable {Ω : Type*} {m : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ]

 
theorem condExp_cond (hm : m ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m] A) (hA0 : μ A ≠ 0)
    {f : Ω → ℝ} (hf : Integrable f μ) : (μ[|A])[f | m] =ᵐ[μ[|A]] μ[f | m] := by
  have hc : (μ A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hA0
  have hi {φ : Ω → ℝ} (hφ : Integrable φ μ) : Integrable φ (μ[|A]) :=
    hφ.restrict.smul_measure hc
  have := cond_isProbabilityMeasure (μ := μ) hA0
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hi hf)
    (fun s _ _ => (hi integrable_condExp).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have h1 (φ : Ω → ℝ) : ∫ ω in s, φ ω ∂(μ[|A]) = (μ A)⁻¹.toReal • ∫ ω in s ∩ A, φ ω ∂μ := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict (hm s hs)]
  rw [h1, h1, setIntegral_condExp hm hf (hs.inter hA)]

 
theorem ae_abs_condExp_le (hm : m ≤ m₀) {φ : Ω → ℝ} (hφ : Integrable φ μ) {ε : ℝ}
    (h : ∀ A, MeasurableSet[m] A → |∫ ω in A, φ ω ∂μ| ≤ ε * μ.real A) :
    ∀ᵐ ω ∂μ, |(μ[φ | m]) ω| ≤ ε := by
  have hs : StronglyMeasurable[m] (μ[φ | m]) := stronglyMeasurable_condExp
  have hi : Integrable (μ[φ | m]) (μ.trim hm) := integrable_condExp.trim hm hs
  have hr {A : Set Ω} (hA : MeasurableSet[m] A) : (μ.trim hm).real A = μ.real A := by
    rw [measureReal_def, measureReal_def, trim_measurableSet_eq hm hA]
  have h1 {A : Set Ω} (hA : MeasurableSet[m] A) :
      ∫ ω in A, (μ[φ | m]) ω ∂(μ.trim hm) = ∫ ω in A, φ ω ∂μ := by
    rw [← setIntegral_trim hm hs hA, setIntegral_condExp hm hφ hA]
  have h2 : μ[φ | m] ≤ᵐ[μ.trim hm] fun _ => ε :=
    ae_le_of_forall_setIntegral_le hi (integrable_const _) fun A hA _ => by
      rw [h1 hA, setIntegral_const, hr hA, smul_eq_mul, mul_comm]
      exact (le_abs_self _).trans (h A hA)
  have h3 : (fun _ => -ε) ≤ᵐ[μ.trim hm] μ[φ | m] :=
    ae_le_of_forall_setIntegral_le (integrable_const _) hi fun A hA _ => by
      rw [h1 hA, setIntegral_const, hr hA, smul_eq_mul]
      have h4 := (abs_le.1 (h A hA)).1
      linarith
  filter_upwards [ae_le_of_ae_le_trim h2, ae_le_of_ae_le_trim h3] with ω h4 h5
  exact abs_le.2 ⟨h5, h4⟩

 
theorem ae_norm_condExp_le (hm : m ≤ m₀) {f : Ω → ℂ} (hf : Integrable f μ) {ε : ℝ}
    (h : ∀ A, MeasurableSet[m] A → ‖∫ ω in A, f ω ∂μ‖ ≤ ε * μ.real A) :
    ∀ᵐ ω ∂μ, ‖(μ[f | m]) ω‖ ≤ 2 * ε := by
  have h1 := ae_abs_condExp_le hm hf.re (ε := ε) fun A hA => by
    have h2 : ∫ ω in A, (f ω).re ∂μ = (∫ ω in A, f ω ∂μ).re := integral_re hf.integrableOn
    exact (congrArg _ h2).le.trans ((Complex.abs_re_le_norm _).trans (h A hA))
  have h3 := ae_abs_condExp_le hm hf.im (ε := ε) fun A hA => by
    have h2 : ∫ ω in A, (f ω).im ∂μ = (∫ ω in A, f ω ∂μ).im := integral_im hf.integrableOn
    exact (congrArg _ h2).le.trans ((Complex.abs_im_le_norm _).trans (h A hA))
  filter_upwards [h1, h3, Complex.reCLM.comp_condExp_comm (m := m) hf,
    Complex.imCLM.comp_condExp_comm (m := m) hf] with ω h4 h5 h6 h7
  have h8 : ((μ[f | m]) ω).re = (μ[fun ω => (f ω).re | m]) ω := h6
  have h9 : ((μ[f | m]) ω).im = (μ[fun ω => (f ω).im | m]) ω := h7
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [h8, h9, two_mul]
  exact add_le_add h4 h5

end Conditioning

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



structure SmallSteps (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Z v : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ k] (Z k)
  adapted_variance : ∀ k, StronglyMeasurable[ℱ k] (v k)
  bound : ∀ k, ∀ᵐ ω ∂μ, |Z (k + 1) ω - Z k ω| ≤ g k
  centred : ∀ k, μ[fun ω => Z (k + 1) ω - Z k ω | ℱ k] =ᵐ[μ] 0
  variance : ∀ k, μ[fun ω => (Z (k + 1) ω - Z k ω) ^ 2 | ℱ k] =ᵐ[μ] v k

 
noncomputable def stepError (t M δ : ℝ) : ℝ :=
  Real.exp (t ^ 2 / 2 * M) * (4 * |t| ^ 3 * δ + t ^ 4 * δ ^ 2 / 4) * M

theorem tendsto_stepError (t M : ℝ) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => stepError t M (δ n)) atTop (𝓝 0) := by
  have h1 : Continuous fun x : ℝ => stepError t M x := by
    unfold stepError
    fun_prop
  have h2 := (h1.tendsto 0).comp hδ
  simpa [stepError, Function.comp_def] using h2

namespace SmallSteps

variable {ℱ : Filtration ℕ m₀} {Z v : ℕ → Ω → ℝ} {g : ℕ → ℝ} {Θ W : Ω → ℝ} {b δ M : ℝ} {n : ℕ}

theorem variance_nonneg (h : SmallSteps μ ℱ Z v g) : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ v k ω :=
  ae_all_iff.2 fun k => by
    filter_upwards [condExp_nonneg (μ := μ) (m := ℱ k)
      (f := fun ω => (Z (k + 1) ω - Z k ω) ^ 2) (ae_of_all _ fun _ => sq_nonneg _),
      h.variance k] with ω h1 h2
    rwa [← h2]

variable [IsProbabilityMeasure μ]

theorem bound_nonneg (h : SmallSteps μ ℱ Z v g) (k : ℕ) : 0 ≤ g k := by
  obtain ⟨ω, hω⟩ := (h.bound k).exists
  exact (abs_nonneg _).trans hω

theorem memLp_step (h : SmallSteps μ ℱ Z v g) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω => Z (k + 1) ω - Z k ω) p μ :=
  MemLp.of_bound (((h.adapted _).mono (ℱ.le _)).sub
    ((h.adapted _).mono (ℱ.le _))).aestronglyMeasurable (g k) (h.bound k)



theorem martingaleRow (h : SmallSteps μ ℱ Z v g) {A : Set Ω} (hA : MeasurableSet[ℱ n] A)
    (hA0 : μ A ≠ 0) (hδ : ∀ k, |b| * g (n + k) ≤ δ) (K : ℕ) :
    MartingaleRow (μ[|A]) (laterFiltration ℱ n) (fun k ω => b * (Z (n + k) ω - Z n ω))
      (fun k ω => b ^ 2 * v (n + k) ω) δ K where
  start := ae_of_all _ fun ω => by simp
  adapted k _ := ((h.adapted (n + k)).sub
    ((h.adapted n).mono (ℱ.mono (Nat.le_add_right n k)))).const_mul b
  adapted_variance k _ := (h.adapted_variance (n + k)).const_mul _
  bound k _ := cond_absolutelyContinuous.ae_le <| by
    filter_upwards [h.bound (n + k)] with ω hω
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg b)).trans (hδ k)
  centred k _ := by
    have h1 : (fun ω => b * (Z (n + (k + 1)) ω - Z n ω) - b * (Z (n + k) ω - Z n ω)) =
        b • fun ω => Z (n + k + 1) ω - Z (n + k) ω := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right]
      rfl
    have h2 := (h.memLp_step (n + k) 1).integrable le_rfl
    have hA' : MeasurableSet[ℱ (n + k)] A := ℱ.mono (Nat.le_add_right n k) _ hA
    rw [h1]
    refine (condExp_cond (ℱ.le (n + k)) hA' hA0 (h2.smul b)).trans
      (cond_absolutelyContinuous.ae_le ?_)
    filter_upwards [condExp_smul (μ := μ) b (fun ω => Z (n + k + 1) ω - Z (n + k) ω) (ℱ (n + k)),
      h.centred (n + k)] with ω h3 h4
    rw [h3, Pi.smul_apply, h4, Pi.zero_apply, smul_zero]
  variance k _ := by
    have h1 : (fun ω => (b * (Z (n + (k + 1)) ω - Z n ω) - b * (Z (n + k) ω - Z n ω)) ^ 2) =
        (b ^ 2) • fun ω => (Z (n + k + 1) ω - Z (n + k) ω) ^ 2 := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right, mul_pow]
      rfl
    have h2 := (h.memLp_step (n + k) 2).integrable_sq
    have hA' : MeasurableSet[ℱ (n + k)] A := ℱ.mono (Nat.le_add_right n k) _ hA
    rw [h1]
    refine (condExp_cond (ℱ.le (n + k)) hA' hA0 (h2.smul (b ^ 2))).trans
      (cond_absolutelyContinuous.ae_le ?_)
    filter_upwards [condExp_smul (μ := μ) (b ^ 2) (fun ω => (Z (n + k + 1) ω - Z (n + k) ω) ^ 2)
      (ℱ (n + k)), h.variance (n + k)] with ω h3 h4
    rw [h3, Pi.smul_apply, h4, smul_eq_mul]

theorem integrable_compensatedExp {S V : Ω → ℝ} (hS : AEStronglyMeasurable S μ)
    (hV : AEStronglyMeasurable V μ) (hM : ∀ᵐ ω ∂μ, V ω ≤ M) (t : ℝ) :
    Integrable (fun ω => compensatedExp t (S ω) (V ω)) μ := by
  have hc : Continuous fun z : ℝ × ℝ => compensatedExp t z.1 z.2 := by
    unfold compensatedExp
    fun_prop
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable (hS.prodMk hV))
    (Real.exp (t ^ 2 / 2 * M)) ?_
  filter_upwards [hM] with ω hω
  rw [norm_compensatedExp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω (by positivity))

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_scaled (h : SmallSteps μ ℱ Z v g) (n k : ℕ) (b : ℝ) :
    AEStronglyMeasurable (fun ω => b * (Z (n + k) ω - Z n ω)) μ :=
  ((((h.adapted _).mono (ℱ.le _)).sub ((h.adapted _).mono (ℱ.le _))).const_mul
    b).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_variance_sum (h : SmallSteps μ ℱ Z v g) (n K : ℕ) (b : ℝ) :
    AEStronglyMeasurable (fun ω => ∑ j ∈ range K, b ^ 2 * v (n + j) ω) μ :=
  (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    ((h.adapted_variance (n + j)).mono (ℱ.le _)).const_mul (b ^ 2)).aestronglyMeasurable

 
theorem norm_setIntegral_le (h : SmallSteps μ ℱ Z v g) {A : Set Ω} (hA : MeasurableSet[ℱ n] A)
    (hδ : ∀ k, |b| * g (n + k) ≤ δ)
    (hM : ∀ᵐ ω ∂μ, ∀ K, ∑ j ∈ range K, b ^ 2 * v (n + j) ω ≤ M) (t : ℝ) (K : ℕ) :
    ‖∫ ω in A, (compensatedExp t (b * (Z (n + K) ω - Z n ω))
        (∑ j ∈ range K, b ^ 2 * v (n + j) ω) - 1) ∂μ‖ ≤ stepError t M δ * μ.real A := by
  rcases eq_or_ne (μ A) 0 with hA0 | hA0
  · rw [Measure.restrict_eq_zero.2 hA0, integral_zero_measure, measureReal_def, hA0]
    simp
  have hP := cond_isProbabilityMeasure (μ := μ) hA0
  have hδ0 : 0 ≤ δ := (mul_nonneg (abs_nonneg b) (h.bound_nonneg _)).trans (hδ 0)
  have hM' : ∀ᵐ ω ∂(μ[|A]), ∑ j ∈ range K, b ^ 2 * v (n + j) ω ≤ M :=
    cond_absolutelyContinuous.ae_le (hM.mono fun ω hω => hω K)
  have h1 := h.martingaleRow hA hA0 hδ K
  have h2 := h1.norm_integral_compensatedExp_sub_one_le hM' t le_rfl
  have h3 : ∫ ω, ∑ j ∈ range K, b ^ 2 * v (n + j) ω ∂(μ[|A]) ≤ M :=
    (integral_mono_ae (integrable_finsetSum _ fun j hj => h1.integrable_variance (mem_range.1 hj))
      (integrable_const M) hM').trans (by simp)
  have h4 : ‖∫ ω, compensatedExp t (b * (Z (n + K) ω - Z n ω))
      (∑ j ∈ range K, b ^ 2 * v (n + j) ω) ∂(μ[|A]) - 1‖ ≤ stepError t M δ :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 := h1.integrable_compensatedExp hM' t le_rfl
  have h6 : ∫ ω, compensatedExp t (b * (Z (n + K) ω - Z n ω))
      (∑ j ∈ range K, b ^ 2 * v (n + j) ω) ∂(μ[|A]) - 1 =
        (μ.real A)⁻¹ • ∫ ω in A, (compensatedExp t (b * (Z (n + K) ω - Z n ω))
          (∑ j ∈ range K, b ^ 2 * v (n + j) ω) - 1) ∂μ := by
    have h7 : ∫ ω, (compensatedExp t (b * (Z (n + K) ω - Z n ω))
        (∑ j ∈ range K, b ^ 2 * v (n + j) ω) - 1) ∂(μ[|A]) =
          ∫ ω, compensatedExp t (b * (Z (n + K) ω - Z n ω))
            (∑ j ∈ range K, b ^ 2 * v (n + j) ω) ∂(μ[|A]) - 1 := by
      rw [integral_sub h5 (integrable_const _)]
      simp
    rw [← h7, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]
  have hr : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  rw [h6, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr] at h4
  rwa [mul_comm]

 
theorem norm_setIntegral_tail_le (h : SmallSteps μ ℱ Z v g) {A : Set Ω}
    (hA : MeasurableSet[ℱ n] A) (hδ : ∀ k, |b| * g (n + k) ≤ δ)
    (hM : ∀ᵐ ω ∂μ, ∀ K, ∑ j ∈ range K, b ^ 2 * v (n + j) ω ≤ M)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Θ ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun K => ∑ j ∈ range K, b ^ 2 * v (n + j) ω) atTop (𝓝 (W ω)))
    (t : ℝ) :
    ‖∫ ω in A, (compensatedExp t (b * (Θ ω - Z n ω)) (W ω) - 1) ∂μ‖ ≤
      stepError t M δ * μ.real A := by
  have hc : Continuous fun z : ℝ × ℝ => compensatedExp t z.1 z.2 - 1 := by
    unfold compensatedExp
    fun_prop
  have h1 : Tendsto (fun K => ∫ ω in A, (compensatedExp t (b * (Z (n + K) ω - Z n ω))
      (∑ j ∈ range K, b ^ 2 * v (n + j) ω) - 1) ∂μ) atTop
        (𝓝 (∫ ω in A, (compensatedExp t (b * (Θ ω - Z n ω)) (W ω) - 1) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (t ^ 2 / 2 * M) + 1)
      (fun K => ?_) (integrable_const _) (fun K => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
    · exact (hc.comp_aestronglyMeasurable ((h.aestronglyMeasurable_scaled n K b).prodMk
        (h.aestronglyMeasurable_variance_sum n K b))).restrict
    · filter_upwards [hM] with ω hω
      refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
      rw [norm_compensatedExp]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hω K) (by positivity))
    · filter_upwards [hZ, hW] with ω h2 h3
      have h4 : Tendsto (fun K => b * (Z (n + K) ω - Z n ω)) atTop (𝓝 (b * (Θ ω - Z n ω))) :=
        ((h2.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K n) tendsto_id)).sub_const
          _).const_mul b
      exact (hc.tendsto (b * (Θ ω - Z n ω), W ω)).comp (h4.prodMk_nhds h3)
  exact le_of_tendsto h1.norm (Eventually.of_forall fun K => h.norm_setIntegral_le hA hδ hM t K)

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_limit (h : SmallSteps μ ℱ Z v g)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Θ ω))) : AEStronglyMeasurable Θ μ :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => ((h.adapted k).mono (ℱ.le k)).aestronglyMeasurable) hZ

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_totalVariance (h : SmallSteps μ ℱ Z v g)
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun K => ∑ j ∈ range K, b ^ 2 * v (n + j) ω) atTop (𝓝 (W ω))) :
    AEStronglyMeasurable W μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun K => h.aestronglyMeasurable_variance_sum n K b) hW

omit [IsProbabilityMeasure μ] in
theorem ae_totalVariance_mem (h : SmallSteps μ ℱ Z v g)
    (hM : ∀ᵐ ω ∂μ, ∀ K, ∑ j ∈ range K, b ^ 2 * v (n + j) ω ≤ M)
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun K => ∑ j ∈ range K, b ^ 2 * v (n + j) ω) atTop (𝓝 (W ω))) :
    ∀ᵐ ω ∂μ, 0 ≤ W ω ∧ W ω ≤ M := by
  filter_upwards [hM, hW, h.variance_nonneg] with ω h1 h2 h3
  exact ⟨ge_of_tendsto' h2 fun K => sum_nonneg fun j _ => mul_nonneg (sq_nonneg b) (h3 _),
    le_of_tendsto' h2 h1⟩

 
theorem ae_norm_condExp_sub_le (h : SmallSteps μ ℱ Z v g) (hδ : ∀ k, |b| * g (n + k) ≤ δ)
    (hM : ∀ᵐ ω ∂μ, ∀ K, ∑ j ∈ range K, b ^ 2 * v (n + j) ω ≤ M)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Θ ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun K => ∑ j ∈ range K, b ^ 2 * v (n + j) ω) atTop (𝓝 (W ω)))
    {w : Ω → ℝ} (hw : StronglyMeasurable[ℱ n] w) (hw0 : ∀ᵐ ω ∂μ, 0 ≤ w ω ∧ w ω ≤ M) (t : ℝ) :
    ∀ᵐ ω ∂μ, ‖(μ[fun ω => Complex.exp (((t * (b * (Θ ω - Z n ω)) : ℝ) : ℂ) * Complex.I) | ℱ n]) ω -
        (Real.exp (-(t ^ 2 / 2 * w ω)) : ℂ)‖ ≤
      2 * stepError t M δ +
        Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2) * (μ[fun ω => |W ω - w ω| | ℱ n]) ω := by
  have hΘ := h.aestronglyMeasurable_limit hZ
  have hWm := h.aestronglyMeasurable_totalVariance hW
  have hW0 := h.ae_totalVariance_mem hM hW
  have hZn : AEStronglyMeasurable (Z n) μ := ((h.adapted n).mono (ℱ.le n)).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w μ := (hw.mono (ℱ.le n)).aestronglyMeasurable
  have hS : AEStronglyMeasurable (fun ω => b * (Θ ω - Z n ω)) μ := (hΘ.sub hZn).const_mul b
  set e : Ω → ℂ := fun ω => Complex.exp (((t * (b * (Θ ω - Z n ω)) : ℝ) : ℂ) * Complex.I) with he
  set Y : Ω → ℂ := fun ω => compensatedExp t (b * (Θ ω - Z n ω)) (W ω) with hY
  set q : Ω → ℝ := fun ω => Real.exp (-(t ^ 2 / 2 * w ω)) with hq
  have hYi : Integrable Y μ := integrable_compensatedExp hS hWm (hW0.mono fun _ h => h.2) t
  have hem : AEStronglyMeasurable e μ := by
    have h1 : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact h1.comp_aestronglyMeasurable hS
  have hei : Integrable e μ := .of_bound hem 1 (ae_of_all _ fun ω => by
    rw [he, Complex.norm_exp_ofReal_mul_I])
  have hqs : StronglyMeasurable[ℱ n] q := by
    have h1 : Continuous fun x : ℝ => Real.exp (-(t ^ 2 / 2 * x)) := by fun_prop
    exact h1.comp_stronglyMeasurable hw
  have hq1 : ∀ᵐ ω ∂μ, 0 ≤ q ω ∧ q ω ≤ 1 := by
    filter_upwards [hw0] with ω h1
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 ?_⟩
    have : 0 ≤ t ^ 2 / 2 * w ω := mul_nonneg (by positivity) h1.1
    linarith
  have hqm : AEStronglyMeasurable q μ := (hqs.mono (ℱ.le n)).aestronglyMeasurable
  have hqb : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ 1 := hq1.mono fun ω h1 => by
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2
  have hY1 : Integrable (fun ω => Y ω - 1) μ := hYi.sub (integrable_const _)
  have hqY : Integrable (q • fun ω => Y ω - 1) μ := hY1.bdd_smul 1 hqm hqb
  have hqc : Integrable (fun ω => (q ω : ℂ)) μ := .of_bound
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hqm) 1 (hqb.mono fun ω h1 => by
      rwa [Complex.norm_real])
  have hr : Integrable (fun ω => e ω - q ω - (q • fun ω => Y ω - 1) ω) μ := (hei.sub hqc).sub hqY
  have hd : Integrable (fun ω => |W ω - w ω|) μ := by
    refine Integrable.of_bound (hWm.sub hwm).norm (2 * M) ?_
    filter_upwards [hW0, hw0] with ω h1 h2
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h1 := ae_norm_condExp_le (ℱ.le n) hY1 fun A hA =>
    h.norm_setIntegral_tail_le hA hδ hM hZ hW t
  have h2 : ∀ᵐ ω ∂μ, ‖e ω - q ω - (q • fun ω => Y ω - 1) ω‖ ≤
      Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2) * |W ω - w ω| := by
    filter_upwards [hW0, hw0] with ω h3 h4
    have h5 : e ω - q ω - (q • fun ω => Y ω - 1) ω =
        ((1 - Real.exp (t ^ 2 / 2 * (W ω - w ω)) : ℝ) : ℂ) * e ω := by
      have h6 : Real.exp (t ^ 2 / 2 * (W ω - w ω)) =
          Real.exp (-(t ^ 2 / 2 * w ω)) * Real.exp (t ^ 2 / 2 * W ω) := by
        rw [← Real.exp_add]
        ring_nf
      simp only [Pi.smul_apply', Complex.real_smul, hq, hY, he, compensatedExp, h6]
      push_cast
      ring
    have h7 := abs_exp_sub_exp_le (x := 0) (y := t ^ 2 / 2 * (W ω - w ω)) (m := t ^ 2 / 2 * M)
      (mul_nonneg (by positivity) (h4.1.trans h4.2))
      (mul_le_mul_of_nonneg_left (by linarith [h3.2, h4.1]) (by positivity))
    rw [h5, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [Real.exp_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      at h7
    exact h7.trans_eq (by ring)
  have h3 : ∀ᵐ ω ∂μ, ‖(μ[fun ω => e ω - q ω - (q • fun ω => Y ω - 1) ω | ℱ n]) ω‖ ≤
      Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2) * (μ[fun ω => |W ω - w ω| | ℱ n]) ω := by
    have h4 := condExp_mono (m := ℱ n) hr.norm (hd.const_mul
      (Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2))) h2
    filter_upwards [h4, norm_condExp_le (μ := μ) (m := ℱ n)
      (f := fun ω => e ω - q ω - (q • fun ω => Y ω - 1) ω),
      condExp_smul (μ := μ) (Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2)) (fun ω => |W ω - w ω|) (ℱ n)]
      with ω h5 h6 h7
    exact h6.trans (h5.trans_eq h7)
  have h4 := condExp_sub (hei.sub hqc) hqY (ℱ n)
  have h5 := condExp_sub hei hqc (ℱ n)
  have h6 : μ[fun ω => (q ω : ℂ) | ℱ n] = fun ω => (q ω : ℂ) :=
    condExp_of_stronglyMeasurable (ℱ.le n) (Complex.continuous_ofReal.comp_stronglyMeasurable hqs)
      hqc
  have h7 := condExp_smul_of_aestronglyMeasurable_left hqs.aestronglyMeasurable hqY hY1
  filter_upwards [h1, h3, h4, h5, h7, hq1] with ω h8 h9 h10 h11 h12 h13
  have h14 : (μ[e | ℱ n]) ω - q ω = (μ[fun ω => e ω - q ω - (q • fun ω => Y ω - 1) ω | ℱ n]) ω +
      q ω • (μ[fun ω => Y ω - 1 | ℱ n]) ω := by
    have h15 : (μ[fun ω => e ω - q ω - (q • fun ω => Y ω - 1) ω | ℱ n]) ω =
        (μ[fun ω => e ω - q ω | ℱ n]) ω - (μ[q • fun ω => Y ω - 1 | ℱ n]) ω := h10
    have h16 : (μ[fun ω => e ω - q ω | ℱ n]) ω = (μ[e | ℱ n]) ω -
        (μ[fun ω => (q ω : ℂ) | ℱ n]) ω := h11
    rw [h15, h16, h6, h12]
    simp
  rw [h14, add_comm (2 * _)]
  refine (norm_add_le _ _).trans (add_le_add h9 ?_)
  rw [norm_smul, Real.norm_of_nonneg h13.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h13.2).trans h8





theorem ae_tendsto_condExp_exp (h : SmallSteps μ ℱ Z v g) {b δ : ℕ → ℝ} {W w : ℕ → Ω → ℝ}
    {U : Ω → ℝ} (hδ : ∀ n k, |b n| * g (n + k) ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hM : ∀ n, ∀ᵐ ω ∂μ, ∀ K, ∑ j ∈ range K, b n ^ 2 * v (n + j) ω ≤ M)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Θ ω)))
    (hW : ∀ n, ∀ᵐ ω ∂μ, Tendsto (fun K => ∑ j ∈ range K, b n ^ 2 * v (n + j) ω) atTop
      (𝓝 (W n ω)))
    (hw : ∀ n, StronglyMeasurable[ℱ n] (w n)) (hw0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ w n ω ∧ w n ω ≤ M)
    (hWw : ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω - w n ω) atTop (𝓝 0))
    (hwU : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (U ω))) (t : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (μ[fun ω => Complex.exp (((t * (b n * (Θ ω - Z n ω)) : ℝ) : ℂ) * Complex.I) | ℱ n]) ω) atTop
        (𝓝 (Real.exp (-(t ^ 2 / 2 * U ω)) : ℂ)) := by
  have hM0 : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := (hw0 0).exists
    exact hω.1.trans hω.2
  have hXm (n : ℕ) : AEMeasurable (fun ω => |W n ω - w n ω|) μ :=
    ((h.aestronglyMeasurable_totalVariance (hW n)).sub
      ((hw n).mono (ℱ.le n)).aestronglyMeasurable).norm.aemeasurable
  set X : ℕ → Ω → ℝ := fun n ω => max (min ((hXm n).mk _ ω) M) 0 with hX
  have hXe (n : ℕ) : (fun ω => |W n ω - w n ω|) =ᵐ[μ] X n := by
    filter_upwards [(hXm n).ae_eq_mk, h.ae_totalVariance_mem (hM n) (hW n), hw0 n] with ω h1 h2 h3
    have h4 : |W n ω - w n ω| ≤ M := abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    rw [hX]
    simp only
    rw [← h1, min_eq_left h4, max_eq_left (abs_nonneg _)]
  have h1 : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[X n | ℱ n]) ω) atTop (𝓝 0) := by
    have h2 := Intervention.ae_tendsto_condExp_of_tendsto (μ := μ) ℱ (U := X) (V := fun _ => 0)
      (C := M) (fun n => ((hXm n).measurable_mk.min measurable_const).max measurable_const)
      measurable_const (fun n ω => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (min_le_right _ _) hM0) (fun ω => by simpa using hM0) (by
        filter_upwards [hWw, ae_all_iff.2 hXe] with ω h3 h4
        have h5 := h3.abs
        rw [abs_zero] at h5
        exact h5.congr h4)
    have h3 : μ[fun _ : Ω => (0 : ℝ) | ⨆ n, ℱ n] = 0 := condExp_zero
    simpa only [h3, Pi.zero_apply] using h2
  filter_upwards [ae_all_iff.2 fun n => h.ae_norm_condExp_sub_le (hδ n) (hM n) hZ (hW n) (hw n)
    (hw0 n) t, h1, ae_all_iff.2 fun n => condExp_congr_ae (m := ℱ n) (hXe n), hwU]
    with ω h2 h3 h4 h5
  have h6 : Tendsto (fun n => 2 * stepError t M (δ n) + Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2) *
      (μ[fun ω => |W n ω - w n ω| | ℱ n]) ω) atTop (𝓝 0) := by
    have h7 := ((tendsto_stepError t M hδ0).const_mul 2).add
      (h3.const_mul (Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2)))
    rw [mul_zero, mul_zero, add_zero] at h7
    exact h7.congr fun n => by rw [h4 n]
  have h7 := squeeze_zero_norm h2 h6
  have h8 : Continuous fun x : ℝ => (Real.exp (-(t ^ 2 / 2 * x)) : ℂ) := by fun_prop
  have h9 := h7.add ((h8.tendsto (U ω)).comp h5)
  rw [zero_add] at h9
  exact h9.congr fun n => by simp

end SmallSteps

end CovarianceLoss.GeneralGains
