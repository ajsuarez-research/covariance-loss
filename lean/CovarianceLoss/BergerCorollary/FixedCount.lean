import CovarianceLoss.BergerCorollary.BoundedNoise
import CovarianceLoss.BergerCorollary.HilbertBrownian
import CovarianceLoss.BergerCorollary.LimitLaw
import CovarianceLoss.CellStreams.StreamLimit
import CovarianceLoss.TransportRegion.StepSum























namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter LocalizedSampling SpectralCollapse ExternalLimit
open CellStreams GaussianInterval ContinuationLimit HilbertCoupling Intervention PersistentCoverage
open TransportRegion
open scoped Topology RealInnerProductSpace

universe u

 
theorem inner_pos_of_mem_closure_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : H →L[ℝ] H} (hS : S.IsPositive) {x : H} (hx : x ∈ closure (Set.range S))
    (h0 : x ≠ 0) : 0 < ⟪S x, x⟫ := by
  refine lt_of_le_of_ne (hS.inner_nonneg_left x) fun h => h0 ?_
  have h1 : S x = 0 := apply_eq_zero_of_inner_eq_zero hS h.symm
  have h2 : ∀ y ∈ closure (Set.range S), ⟪y, x⟫ = 0 := by
    have hc : IsClosed {y : H | ⟪y, x⟫ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    refine fun y hy => closure_minimal ?_ hc hy
    rintro _ ⟨z, rfl⟩
    exact (hS.inner_left_eq_inner_right z x).trans (by rw [h1, inner_zero_right])
  exact inner_self_eq_zero.1 (h2 x hx)

section Scheme

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {b c : ℝ} {P S₀ : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure S₀] {Φ : E → H} {B : ℝ}

 
theorem condExp_next {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => f (ω n) | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ => P] fun _ => ∫ y, f y ∂P :=
  condExp_prefix_next P (g := fun _ y => f y) (hf.comp_measurable measurable_snd) fun _ y => hC y

 
noncomputable def stepNoise (c : ℝ) (P : Measure E) (Φ : E → H) (y : E) : H :=
  c • (Φ y - ∫ z, Φ z ∂P)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [IsProbabilityMeasure P] in
theorem stronglyMeasurable_stepNoise (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable (stepNoise c P Φ) :=
  (hΦ.sub stronglyMeasurable_const).const_smul c

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem norm_stepNoise_le (hc0 : 0 ≤ c) (hB : ∀ x, ‖Φ x‖ ≤ B) (y : E) :
    ‖stepNoise c P Φ y‖ ≤ c * (2 * B) := by
  rw [stepNoise, norm_smul, Real.norm_of_nonneg hc0]
  exact mul_le_mul_of_nonneg_left (norm_sub_integral_le hB _) hc0



noncomputable def localScheme (P S₀ : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure S₀]
    (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) :
    Scheme (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) H b where
  state m y := ∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P
  drift _ _ := c • 1
  noise m y := stepNoise c P Φ (y m)
  startBound := ‖∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P‖
  driftBound := ‖c • (1 : H →L[ℝ] H)‖
  noiseBound := c * (2 * B)
  adapted_start := by
    change StronglyMeasurable[prefixFiltration E 0] fun _ : ℕ → E => ∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P
    exact stronglyMeasurable_const
  adapted_drift _ := stronglyMeasurable_const
  adapted_noise m := (stronglyMeasurable_stepNoise hΦ).comp_measurable (measurable_snd.comp
    (measurable_prefix_next m.lt_succ_self))
  norm_start_le _ := le_rfl
  norm_drift_le _ _ := le_rfl
  norm_noise_le m y := norm_stepNoise_le hc0 hB _
  centred m := by
    refine (condExp_next (stronglyMeasurable_stepNoise hΦ) (norm_stepNoise_le hc0 hB) m).trans
      (ae_of_all _ fun y => ?_)
    simp only [stepNoise]
    rw [integral_smul, integral_centred hΦ hB, smul_zero]
    rfl
  step m y := by
    rw [integral_localState_succ hb hc0 hc1 hΦ hB, sub_apply, one_apply_eq_self, smul_apply,
      smul_apply, one_apply_eq_self, div_eq_inv_mul, stepNoise]
    module

variable (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ)
  (hB : ∀ x, ‖Φ x‖ ≤ B)

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [StandardBorelSpace E] [Nonempty E] in
include hΦ hB in
 
theorem integral_inner_stepNoise_sq (w : H) :
    ∫ y, ⟪w, stepNoise c P Φ y⟫ ^ 2 ∂P = ⟪w, (c ^ 2 • featureCovariance P Φ) w⟫ := by
  rw [smul_apply, real_inner_smul_right, real_inner_comm,
    inner_featureCovariance_eq_integral (memLp_two_of_norm_le hΦ hB P), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [stepNoise, real_inner_smul_right, real_inner_comm]
  ring

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
include hc0 hΦ hB in
theorem condExp_inner_stepNoise (w : H) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω : ℕ → E => ⟪w, stepNoise c P Φ (ω k)⟫ ^ 2 |
      prefixFiltration E k] =ᵐ[Measure.infinitePi fun _ : ℕ => P]
        fun _ => ∫ y, ⟪w, stepNoise c P Φ y⟫ ^ 2 ∂P := by
  have h1 : StronglyMeasurable fun y => ⟪w, stepNoise c P Φ y⟫ ^ 2 :=
    (stronglyMeasurable_const.inner (stronglyMeasurable_stepNoise hΦ)).pow 2
  have h2 (y : E) : ‖⟪w, stepNoise c P Φ y⟫ ^ 2‖ ≤ (‖w‖ * (c * (2 * B))) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_stepNoise_le hc0 hB y) (norm_nonneg _))) 2
  exact condExp_next h1 h2 k

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
include hc0 hΦ hB in
 
theorem condExp_norm_stepNoise (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω : ℕ → E => ‖stepNoise c P Φ (ω k)‖ ^ 2 |
      prefixFiltration E k] =ᵐ[Measure.infinitePi fun _ : ℕ => P]
        fun _ => c ^ 2 * featureVariance P Φ := by
  have h1 : StronglyMeasurable fun y => ‖stepNoise c P Φ y‖ ^ 2 :=
    (stronglyMeasurable_stepNoise hΦ).norm.pow 2
  have h2 (y : E) : ‖‖stepNoise c P Φ y‖ ^ 2‖ ≤ (c * (2 * B)) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_stepNoise_le hc0 hB y) 2
  have h3 : ∫ y, ‖stepNoise c P Φ y‖ ^ 2 ∂P = c ^ 2 * featureVariance P Φ :=
    integral_norm_sq_smul_centred hΦ hB c
  rw [← h3]
  exact condExp_next h1 h2 k

 
noncomputable def localNoiseCovariance :
    (localScheme P S₀ hb hc0 hc1 hΦ hB).NoiseCovariance (c ^ 2 • featureCovariance P Φ) where
  cov _ _ := c ^ 2 • featureCovariance P Φ
  covBound := ‖c ^ 2 • featureCovariance P Φ‖
  adapted_cov _ := stronglyMeasurable_const
  norm_cov_le _ _ := le_rfl
  moment m w := by
    rw [← integral_inner_stepNoise_sq hΦ hB w]
    exact condExp_inner_stepNoise hc0 hΦ hB w m
  tendsto_cov := ae_of_all _ fun _ => tendsto_const_nhds

omit [StandardBorelSpace E] [Nonempty E] in
include hΦ hB in
 
theorem hasSum_localCovariance {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ H) :
    HasSum (fun i => ⟪(c ^ 2 • featureCovariance P Φ) (e i), e i⟫)
      (c ^ 2 * featureVariance P Φ) := by
  refine ((featureCovariance_trace e (memLp_two_of_norm_le hΦ hB P)).mul_left (c ^ 2)).congr_fun
    fun i => ?_
  rw [smul_apply, real_inner_smul_left]

include hb hc1 hΦ hB




theorem tendstoInDistribution_localState (hc : 1 / 2 < c) {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {W : ℝ → Ω → H}
    (hW : BrownianMoments Q (c ^ 2 • featureCovariance P Φ) W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) Q) :
    TendstoInDistribution (fun (m : ℕ) (y : ℕ → E) =>
        √(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)) atTop
      (bergerLimit (c • 1) W) (fun _ => Measure.infinitePi fun _ : ℕ => P) Q := by
  have hc0 : 0 ≤ c := (one_half_pos.trans hc).le
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal e.orthonormal
  refine tendstoInDistribution_shiftedState (S := localScheme P S₀ hb hc0 hc1 hΦ hB) (ρ := c)
    (localNoiseCovariance hb hc0 hc1 hΦ hB) hb.le (ae_tendsto_condExp_norm_shiftedNoise ?_) hc
    (fun x => ?_) (ae_of_all _ fun _ => tendsto_const_nhds) hW hG e (hasSum_localCovariance hΦ hB e)
  · filter_upwards [ae_all_iff.2 (condExp_norm_stepNoise (P := P) hc0 hΦ hB)] with y hy
    exact tendsto_const_nhds.congr fun k => (hy k).symm
  · rw [smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]





theorem exists_stream_limit_of_corollary (hc : 1 / 2 < c) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = (c ^ 2 / (2 * c - 1)) • featureCovariance P Φ ∧
      TendstoInDistribution (fun (m : ℕ) (y : ℕ → E) =>
        √(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => P) (N : Measure H) := by
  have hκ : (c - 1 / 2) / 2 ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hpos : (c ^ 2 • featureCovariance P Φ).IsPositive :=
    (featureCovariance_positive P Φ).smul_of_nonneg (sq_nonneg c)
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable w := countable_orthonormal e.orthonormal
  have hτ := hasSum_localCovariance (c := c) (P := P) hΦ hB e
  obtain ⟨W, hW, hG⟩ := exists_hilbertBrownian hpos e hτ
  have hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow (c • (1 : H →L[ℝ] H) - 1) s‖ ≤
      s ^ (2 * ((c - 1 / 2) / 2) - 1 / 2) := fun s hs => by
    have h1 : c • (1 : H →L[ℝ] H) - 1 = (c - 1) • 1 := by rw [sub_smul, one_smul]
    rw [h1, algPow_smul_one hs.1, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _),
      show 2 * ((c - 1 / 2) / 2) - 1 / 2 = c - 1 by ring]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) ContinuousLinearMap.norm_id_le
  obtain ⟨N, hN, h1, h2, h3⟩ := isGaussian_bergerFunctional e hW hG hτ hκ hΛ
  refine ⟨N, h1, h2, ?_, ?_⟩
  · have hd (v : H) : ⟪featureCovariance (N : Measure H) id v, v⟫ =
        c ^ 2 / (2 * c - 1) * ⟪featureCovariance P Φ v, v⟫ := by
      rw [h3, sub_add_cancel, limitVariance_smul_one hc, smul_apply, real_inner_smul_right,
        real_inner_comm]
      ring
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [smul_apply, real_inner_smul_left, real_polarize _ (featureCovariance_positive _ _) v w,
      real_polarize _ (featureCovariance_positive P Φ) v w, hd, hd, hd]
    ring
  · have h4 := tendstoInDistribution_localState (S₀ := S₀) hb hc1 hΦ hB hc hW hG
    refine ⟨h4.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert h4.tendsto using 2
    refine Subtype.ext ?_
    change (N : Measure H).map id = _
    rw [Measure.map_id, hN]
    rfl

end Scheme

end CovarianceLoss.BergerCorollary
