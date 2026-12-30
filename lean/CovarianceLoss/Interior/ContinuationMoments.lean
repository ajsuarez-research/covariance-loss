import CovarianceLoss.EmpiricalContinuation
import CovarianceLoss.GaussianInterval.SubsequentialLimit
import CovarianceLoss.Interior.HybridLaw














namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Residuals

variable {E X : Type u} [MeasurableSpace E] [MeasurableSpace X] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {B : ℝ}
  (q : (k : ℕ) → Kernel (History X E k) E) [∀ k, IsMarkovKernel (q k)] (x : X)

 
noncomputable def residualSum (Φ : E → H) (m : ℕ) (y : ℕ → E) : H :=
  ∑ i ∈ range m, (Φ (y i) - ∫ z, Φ z ∂(q i (withStart x i y)))

 
theorem boundedMartingale_residualSum (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    BoundedMartingale (continuation q x) (futureFiltration E x) (residualSum q x Φ)
      fun _ => 2 * B := by
  have hV (i : ℕ) : StronglyMeasurable[futureFiltration E x i] fun y : ℕ → E =>
      ∫ z, Φ z ∂(q i (withStart x i y)) :=
    (hΦ.integral_kernel (κ := q i)).comp_measurable (Measurable.of_comap_le le_rfl)
  have hVB (i : ℕ) (y : ℕ → E) : ‖∫ z, Φ z ∂(q i (withStart x i y))‖ ≤ B :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ hB)).trans (by simp)
  have he (m : ℕ) (y : ℕ → E) : residualSum q x Φ (m + 1) y - residualSum q x Φ m y =
      Φ (y m) - ∫ z, Φ z ∂(q m (withStart x m y)) := by
    simp only [residualSum, sum_range_succ, add_sub_cancel_left]
  constructor
  · exact ae_of_all _ fun y => by simp [residualSum]
  · intro m
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have him := mem_range.mp hi
    have hm : Measurable[futureFiltration E x m] (withStart x m : (ℕ → E) → _) :=
      Measurable.of_comap_le le_rfl
    exact (hΦ.comp_measurable ((measurable_pi_apply (⟨i, him⟩ : Fin m)).comp
      (measurable_snd.comp hm))).sub ((hV i).mono ((futureFiltration E x).mono him.le))
  · intro m
    refine ae_of_all _ fun y => ?_
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hB (y m)) (hVB m y))
  · intro m
    have hu : Integrable (fun y : ℕ → E => Φ (y m)) (continuation q x) :=
      Integrable.of_bound (hΦ.comp_measurable (measurable_pi_apply m)).aestronglyMeasurable B
        (ae_of_all _ fun y => hB (y m))
    have hv : Integrable (fun y : ℕ → E => ∫ z, Φ z ∂(q m (withStart x m y)))
        (continuation q x) :=
      Integrable.of_bound ((hV m).mono ((futureFiltration E x).le m)).aestronglyMeasurable B
        (ae_of_all _ (hVB m))
    have hu' : (continuation q x)[fun y : ℕ → E => Φ (y m) | futureFiltration E x m]
        =ᵐ[continuation q x] fun y => ∫ z, Φ z ∂(q m (withStart x m y)) := by
      have h1 := condExp_ae_eq_integral_condDistrib (measurable_withStart x m)
        (measurable_pi_apply m).aemeasurable hΦ hu
      have h2 := ae_of_ae_map (measurable_withStart x m).aemeasurable
        ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_withStart x m).aemeasurable
          (measurable_pi_apply m).aemeasurable).mp (continuation_draw q x m))
      filter_upwards [h1, h2] with y hy hz
      exact hy.trans (congrArg (fun p : Measure E => ∫ z, Φ z ∂p) hz)
    simp_rw [he]
    refine (condExp_sub hu hv (futureFiltration E x m)).trans ?_
    rw [condExp_of_stronglyMeasurable ((futureFiltration E x).le m) (hV m) hv]
    filter_upwards [hu'] with y hy
    simp [hy]

 
theorem integral_sq_residualSum_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (m : ℕ) :
    ∫ y, ‖residualSum q x Φ m y‖ ^ 2 ∂(continuation q x) ≤ m * (2 * B) ^ 2 := by
  refine ((boundedMartingale_residualSum q x hΦ hB).second_moment_le m).trans_eq ?_
  simp

 
theorem measureReal_le_norm_residualSum (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {t : ℝ}
    (ht : 0 < t) (m : ℕ) : (continuation q x).real {y | t ≤ ‖residualSum q x Φ m y‖} ≤
      m * (2 * B) ^ 2 / t ^ 2 := by
  have hi : Integrable (fun y => ‖residualSum q x Φ m y‖ ^ 2) (continuation q x) :=
    ((boundedMartingale_residualSum q x hΦ hB).memLp m 2).norm.integrable_sq
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hi (t ^ 2)
  have h2 : {y | t ≤ ‖residualSum q x Φ m y‖} ⊆ {y | t ^ 2 ≤ ‖residualSum q x Φ m y‖ ^ 2} :=
    fun y hy => pow_le_pow_left₀ ht.le hy 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h2 (measure_ne_top _ _))
    (sq_nonneg t)).trans (h1.trans (integral_sq_residualSum_le q x hΦ hB m))

end Residuals

section Terminal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w C : ℝ} {Θ : Ω → ℝ}




theorem integral_sq_mean_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hC : ∀ k, ∀ᵐ ω ∂μ, Y k ω - X k ω ^ 2 ≤ C) {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hX : ∀ k, ∀ᵐ ω ∂μ, ω ∉ A k → X (k + 1) ω = X k ω)
    (m : ℕ) :
    ∫ ω, (X m ω - c) ^ 2 ∂μ ≤ ∑ k ∈ range m, C * μ.real (A k) / (s + k + 1) ^ 2 := by
  have hM := h.meanMartingale
  induction m with
  | zero =>
    refine (integral_eq_zero_of_ae ?_).le.trans (by simp)
    filter_upwards [h.mean_start] with ω hω
    simp [hω]
  | succ k ih =>
    have h1 := hM.second_moment_succ k
    simp only [Real.norm_eq_abs, sq_abs, sub_sub_sub_cancel_right] at h1
    rw [h1, sum_range_succ]
    refine add_le_add ih ?_
    have hi : Integrable (fun ω => (X (k + 1) ω - X k ω) ^ 2) μ :=
      ((h.memLp_mean (k + 1) 2).sub (h.memLp_mean k 2)).integrable_sq
    have h2 : ∫ ω in A k, (X (k + 1) ω - X k ω) ^ 2 ∂μ = ∫ ω, (X (k + 1) ω - X k ω) ^ 2 ∂μ := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [hX k] with ω hω hωA
      rw [hω hωA, sub_self, zero_pow two_ne_zero]
    have h3 : (0 : ℝ) < (s + k + 1) ^ 2 := by positivity
    rw [← h2, ← setIntegral_condExp (ℱ.le k) hi (hA k)]
    have h4 : ∀ᵐ ω ∂μ, (μ[fun ω => (X (k + 1) ω - X k ω) ^ 2 | ℱ k]) ω ≤ C / (s + k + 1) ^ 2 := by
      filter_upwards [h.variance k, hC k, h.loss_nonneg k] with ω h5 h6 h7
      rw [h5]
      exact div_le_div_of_nonneg_right (by linarith) h3.le
    refine (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrable_const _).integrableOn h4).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    ring

 
theorem integral_sq_terminal_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω)))
    (hC : ∀ k, ∀ᵐ ω ∂μ, Y k ω - X k ω ^ 2 ≤ C) {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hX : ∀ k, ∀ᵐ ω ∂μ, ω ∉ A k → X (k + 1) ω = X k ω)
    {T : ℝ} (hT : ∀ m, ∑ k ∈ range m, C * μ.real (A k) / (s + k + 1) ^ 2 ≤ T) :
    ∫ ω, (Θ ω - c) ^ 2 ∂μ ≤ T := by
  have h1 : Tendsto (fun m => ∫ ω, (X m ω - c) ^ 2 ∂μ) atTop (𝓝 (∫ ω, (Θ ω - c) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * B) ^ 2) (fun m => ?_)
      (integrable_const _) (fun m => ?_) ?_
    · exact (((h.memLp_mean m 2).aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
    · filter_upwards [h.mean_bound m] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      linarith [abs_sub (X m ω) c, h.abs_center_le]
    · filter_upwards [hΘ] with ω hω
      exact (hω.sub_const c).pow 2
  exact le_of_tendsto' h1 fun m => (integral_sq_mean_sub_le h hs hC hA hX m).trans (hT m)

end Terminal

section Quantiles

variable {M : Measure ℝ} [IsProbabilityMeasure M] {c v α y : ℝ}



theorem abs_sub_le_of_mem_equalTailed (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hv : 0 ≤ v)
    (hM : ∫⁻ z, ENNReal.ofReal ((z - c) ^ 2) ∂M ≤ ENNReal.ofReal v) (hy : y ∈ equalTailed M α) :
    |y - c| ≤ √(2 * v / α) := by
  have hα0 : 0 < α := hα.1
  have hm : Measurable fun z : ℝ => 1 * (z - c) := by fun_prop
  have hp : IsProbabilityMeasure (M.map fun z => 1 * (z - c)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(M.map fun z => 1 * (z - c)) ≤ ENNReal.ofReal v := by
    rw [lintegral_map (by fun_prop) hm]
    simpa only [one_mul] using hM
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
  have h2 : v / t ^ 2 ≤ α / 2 := by
    have h3 := (Real.sqrt_lt' ht0).1 ht
    rw [div_lt_iff₀ hα0] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 {p : ℝ} (h4 : α / 2 ≤ p) (h5 : α / 2 ≤ 1 - p) : |lawQuantile M p - c| ≤ t := by
    have hp1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h6 := abs_lawQuantile_le hv h1 ht0 hp1 (h2.trans h4) (h2.trans h5)
    rwa [lawQuantile_rescale _ one_pos _ hp1, one_mul] at h6
  have h4 := h3 le_rfl (by linarith [hα.2] : α / 2 ≤ 1 - α / 2)
  have h5 := h3 (by linarith [hα.2] : α / 2 ≤ 1 - α / 2) (by linarith)
  exact (abs_le_max_abs_abs (sub_le_sub_right hy.1 c) (sub_le_sub_right hy.2 c)).trans
    (max_le h4 h5)

end Quantiles

end CovarianceLoss.Interior
