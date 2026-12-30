import CovarianceLoss.CellStreams.LocalState
import CovarianceLoss.Intervention.ProjectionTail
import CovarianceLoss.PersistentCoverage.GlobalConsistency


















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse
  CovarianceLoss.PersistentCoverage CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Deviation

variable {E : Type u} [MeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b c : ℝ} {P S₀ : Measure E} {Φ : E → F} {B : ℝ}

 
noncomputable def streamDev (b c : ℝ) (P S₀ : Measure E) (Φ : E → F) (m : ℕ) (x : Fin m → E) : F :=
  decay b c m • (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P) +
    ∑ i : Fin m, streamWeight b c m i • (Φ (x i) - ∫ z, Φ z ∂P)

theorem integral_localState_sub_eq [CompleteSpace F] [IsProbabilityMeasure S₀] (hb : 0 < b)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (y : ℕ → E)
    (m : ℕ) : ∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P =
      streamDev b c P S₀ Φ m (samplePrefix m y) := by
  rw [integral_localState_sub hb hc0 hc1 hΦ hB, streamDev, Finset.sum_range]
  rfl

theorem streamDev_snoc (hb : 0 < b) (hc1 : c ≤ 1) (m : ℕ) (x : Fin m → E) (y : E) :
    streamDev b c P S₀ Φ (m + 1) (Fin.snoc (α := fun _ => E) x y) =
      (1 - c / (b + m + 1)) • streamDev b c P S₀ Φ m x +
        (c / (b + m + 1)) • (Φ y - ∫ z, Φ z ∂P) := by
  rw [streamDev, Fin.sum_univ_castSucc, streamDev, smul_add, Finset.smul_sum]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
    streamWeight_succ_self hb hc1, streamWeight_succ, decay_succ, smul_smul]
  rw [← add_assoc]

theorem stronglyMeasurable_streamDev (hΦ : StronglyMeasurable Φ) (m : ℕ) :
    StronglyMeasurable (streamDev b c P S₀ Φ m) :=
  stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    ((hΦ.comp_measurable (measurable_pi_apply i)).sub stronglyMeasurable_const).const_smul _)

theorem norm_sub_integral_le [IsProbabilityMeasure P] (hB : ∀ x, ‖Φ x‖ ≤ B) (y : E) :
    ‖Φ y - ∫ z, Φ z ∂P‖ ≤ 2 * B := by
  have h1 : ‖∫ z, Φ z ∂P‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hB)
  linarith [norm_sub_le (Φ y) (∫ z, Φ z ∂P), hB y]

theorem norm_streamDev_le [IsProbabilityMeasure P] (hB : ∀ x, ‖Φ x‖ ≤ B) (m : ℕ) (x : Fin m → E) :
    ‖streamDev b c P S₀ Φ m x‖ ≤ |decay b c m| * ‖∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P‖ +
      ∑ i : Fin m, |streamWeight b c m i| * (2 * B) := by
  refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_sub_integral_le hB _) (abs_nonneg _)

end Deviation

section Step

variable {E : Type u} [MeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {P : Measure E} [IsProbabilityMeasure P] {Φ : E → F} {B : ℝ}

omit [CompleteSpace F] in
 
theorem integral_norm_sq_add_smul_of_centered {ξ : E → F} (hξ : MemLp ξ 2 P) (h0 : ∀ x : F,
    ∫ y, ⟪x, ξ y⟫ ∂P = 0) (x : F) (η : ℝ) :
    ∫ y, ‖x + η • ξ y‖ ^ 2 ∂P = ‖x‖ ^ 2 + η ^ 2 * ∫ y, ‖ξ y‖ ^ 2 ∂P := by
  have h1 (y : E) : ‖x + η • ξ y‖ ^ 2 = ‖x‖ ^ 2 + 2 * η * ⟪x, ξ y⟫ + η ^ 2 * ‖ξ y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : Integrable (fun y => 2 * η * ⟪x, ξ y⟫) P :=
    ((hξ.integrable one_le_two).const_inner x).const_mul _
  have h3 : Integrable (fun y => η ^ 2 * ‖ξ y‖ ^ 2) P := hξ.norm.integrable_sq.const_mul _
  have h4 : Integrable (fun y => ‖x‖ ^ 2 + 2 * η * ⟪x, ξ y⟫) P := (integrable_const _).add h2
  rw [integral_congr_ae (ae_of_all _ h1), integral_add h4 h3, integral_add (integrable_const _) h2,
    integral_const_mul, integral_const_mul, h0, mul_zero, add_zero, integral_const, probReal_univ,
    one_smul]

 
theorem integral_norm_sq_add_smul (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (x : F)
    (η : ℝ) : ∫ y, ‖x + η • (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P =
      ‖x‖ ^ 2 + η ^ 2 * featureVariance P Φ := by
  have hL := memLp_two_of_norm_le hΦ hB P
  have h1 : MemLp (fun y => Φ y - ∫ z, Φ z ∂P) 2 P := hL.sub (memLp_const _)
  rw [integral_norm_sq_add_smul_of_centered h1 (fun x => ?_), featureVariance_eq hL]
  rw [integral_inner (h1.integrable one_le_two), integral_sub (hL.integrable one_le_two)
    (integrable_const _), integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]

end Step

section Consistency

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {b c : ℝ} {P S₀ : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure S₀] {Φ : E → F} {B : ℝ} (hb : 0 < b) (hc0 : 0 < c)
  (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)

include hb hc0 hc1 hΦ hB



theorem isAlmostSupermartingale_stream :
    IsAlmostSupermartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun m y => ‖∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P‖ ^ 2)
      (fun m y => c / (b + m + 1) * ‖∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P‖ ^ 2)
      fun m => (c / (b + m + 1)) ^ 2 * featureVariance P Φ := by
  simp only [integral_localState_sub_eq hb hc0.le hc1 hΦ hB]
  have hm (m : ℕ) : StronglyMeasurable[prefixFiltration E m] fun y : ℕ → E =>
      ‖streamDev b c P S₀ Φ m (samplePrefix m y)‖ ^ 2 :=
    ((stronglyMeasurable_streamDev hΦ m).norm.pow 2).comp_measurable
      (comap_measurable (samplePrefix m))
  have hint (m : ℕ) : Integrable (fun y : ℕ → E => ‖streamDev b c P S₀ Φ m (samplePrefix m y)‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound ((hm m).mono ((prefixFiltration E).le m)).aestronglyMeasurable
      ((|decay b c m| * ‖∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P‖ +
        ∑ i : Fin m, |streamWeight b c m i| * (2 * B)) ^ 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_streamDev_le hB m _) 2
  have hη (m : ℕ) := gain_mem hb hc0.le hc1 m
  have hV := featureVariance_nonneg hΦ hB P
  refine
    { adapted := hm
      integrable := hint
      nonneg := fun m y => sq_nonneg _
      measurable_loss := fun m =>
        (((hm m).mono ((prefixFiltration E).le m)).measurable).const_mul _
      integrable_loss := fun m => (hint m).const_mul _
      loss_nonneg := fun m y => mul_nonneg (hη m).1 (sq_nonneg _)
      error_nonneg := fun m => mul_nonneg (sq_nonneg _) hV
      summable_error := ?_
      condExp_le := fun m => ?_ }
  · refine Summable.mul_right _ (((summable_gain_sq hb.le).mul_left (c ^ 2)).congr fun m => ?_)
    rw [div_eq_mul_inv, mul_pow]
  · have h0 (x : Fin m → E) (y : E) : ‖‖(1 - c / (b + m + 1)) • streamDev b c P S₀ Φ m x +
        (c / (b + m + 1)) • (Φ y - ∫ z, Φ z ∂P)‖ ^ 2‖ ≤
          (|1 - c / (b + m + 1)| * (|decay b c m| * ‖∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P‖ +
            ∑ i : Fin m, |streamWeight b c m i| * (2 * B)) + |c / (b + m + 1)| * (2 * B)) ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_streamDev_le hB m x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_sub_integral_le hB y) (abs_nonneg _))
    have hg : StronglyMeasurable fun z : (Fin m → E) × E =>
        ‖(1 - c / (b + m + 1)) • streamDev b c P S₀ Φ m z.1 +
          (c / (b + m + 1)) • (Φ z.2 - ∫ z, Φ z ∂P)‖ ^ 2 :=
      ((((stronglyMeasurable_streamDev hΦ m).comp_measurable measurable_fst).const_smul _).add
        (((hΦ.comp_measurable measurable_snd).sub stronglyMeasurable_const).const_smul
          _)).norm.pow 2
    have h1 := condExp_prefix_next P (n := m)
      (g := fun x y => ‖(1 - c / (b + m + 1)) • streamDev b c P S₀ Φ m x +
        (c / (b + m + 1)) • (Φ y - ∫ z, Φ z ∂P)‖ ^ 2) hg h0
    have h2 : (fun y : ℕ → E => ‖streamDev b c P S₀ Φ (m + 1) (samplePrefix (m + 1) y)‖ ^ 2) =
        fun y => ‖(1 - c / (b + m + 1)) • streamDev b c P S₀ Φ m (samplePrefix m y) +
          (c / (b + m + 1)) • (Φ (y m) - ∫ z, Φ z ∂P)‖ ^ 2 :=
      funext fun y => by rw [samplePrefix_succ, streamDev_snoc hb hc1]
    rw [h2]
    filter_upwards [h1] with y h3
    rw [h3, integral_norm_sq_add_smul hΦ hB, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 : (1 - c / (b + m + 1)) ^ 2 ≤ 1 - c / (b + m + 1) := by nlinarith [(hη m).1, (hη m).2]
    nlinarith [mul_le_mul_of_nonneg_right h4
      (sq_nonneg ‖streamDev b c P S₀ Φ m (samplePrefix m y)‖)]

 
theorem ae_tendsto_integral_localState : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => P),
    Tendsto (fun m => ∫ z, Φ z ∂localState b c S₀ y m) atTop (𝓝 (∫ z, Φ z ∂P)) := by
  have h1 : ¬ Summable fun m : ℕ => c / (b + m + 1) := fun h =>
    not_summable_gain hb.le ((h.mul_left c⁻¹).congr fun m => by
      rw [div_eq_mul_inv, inv_mul_cancel_left₀ hc0.ne'])
  filter_upwards [(isAlmostSupermartingale_stream (S₀ := S₀) hb hc0 hc1 hΦ hB).ae_tendsto_zero
    (fun m => (gain_mem hb hc0.le hc1 m).1) h1] with y h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun m => Real.sqrt_sq (norm_nonneg _)

omit hΦ hB in
 
theorem ae_tendsto_integral_localState_real {g : E → ℝ} (hg : Measurable g)
    (hg' : ∃ C, ∀ y, |g y| ≤ C) : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun m => ∫ z, g z ∂localState b c S₀ y m) atTop (𝓝 (∫ z, g z ∂P)) := by
  obtain ⟨C, hC⟩ := hg'
  exact ae_tendsto_integral_localState hb hc0 hc1 hg.stronglyMeasurable
    fun y => (Real.norm_eq_abs _).trans_le (hC y)

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

 
theorem ae_tendsto_traceNorm_localState : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => P),
    Tendsto (fun m => traceNorm (featureCovariance (localState b c S₀ y m) Φ -
      featureCovariance P Φ)) atTop (𝓝 0) := by
  have hp (m : ℕ) (y : ℕ → E) : IsProbabilityMeasure (localState b c S₀ y m) :=
    isProbabilityMeasure_localState hb hc0.le hc1 m
  exact Intervention.ae_tendsto_traceNorm_of_coordinates hΦ hB fun g hg hg' =>
    ae_tendsto_integral_localState_real hb hc0 hc1 hg hg'

end Consistency

end CovarianceLoss.CellStreams
