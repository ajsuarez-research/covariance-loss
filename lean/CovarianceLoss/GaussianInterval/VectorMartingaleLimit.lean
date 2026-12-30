import CovarianceLoss.GaussianInterval.RealizedCovariance



















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology InnerProductSpace

variable {Ω ι : Type*} [Fintype ι]

section Normal

variable [DecidableEq ι]

 
noncomputable def randomVectorNormal (U : Ω → Matrix ι ι ℝ) (ω : Ω) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨multivariateGaussian 0 (U ω), inferInstance⟩

theorem measurable_randomVectorNormal {m : MeasurableSpace Ω} {U : Ω → Matrix ι ι ℝ}
    (hU : Measurable U) : Measurable (randomVectorNormal U) :=
  Measurable.subtype_mk
    (measurable_multivariateGaussian.comp (measurable_const.prodMk hU : Measurable fun ω =>
      ((0 : EuclideanSpace ℝ ι), U ω)))

theorem randomVectorNormal_congr {U U' : Ω → Matrix ι ι ℝ} {ω : Ω} (h : U ω = U' ω) :
    randomVectorNormal U ω = randomVectorNormal U' ω :=
  ProbabilityMeasure.toMeasure_injective (congrArg (multivariateGaussian 0) h)

 
theorem randomVectorNormal_map_inner {U : Ω → Matrix ι ι ℝ} {ω : Ω} (hU : (U ω).PosSemidef)
    (u : EuclideanSpace ℝ ι) : (randomVectorNormal U ω).map (fun x => ⟪x, u⟫_ℝ) =
      randomNormal 0 (fun ω => u.ofLp ⬝ᵥ (U ω *ᵥ u.ofLp)) ω := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  have h1 := (measurePreserving_inner_multivariateGaussian (μ := 0) hU u).map_eq
  rw [inner_zero_right] at h1
  rw [ProbabilityMeasure.toMeasure_map]
  simp only [real_inner_comm u]
  exact h1

 
theorem randomVectorNormal_map_whitening {U : Ω → Matrix ι ι ℝ} {ω : Ω} (hU : (U ω).PosDef) :
    (randomVectorNormal U ω).map (whitening (U ω)) =
      ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  exact (multivariateGaussian_map_whitening hU.posSemidef).trans
    (by rw [normalizedCovariance_self hU, multivariateGaussian_zero_one]; rfl)

end Normal

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {P : ℕ → Ω → EuclideanSpace ℝ ι} {P' : Ω → EuclideanSpace ℝ ι} {U : Ω → Matrix ι ι ℝ}

 
theorem martingale_inner (hP : Martingale P 𝒢 μ) (u : EuclideanSpace ℝ ι) :
    Martingale (fun n ω => ⟪P n ω, u⟫_ℝ) 𝒢 μ := by
  refine ⟨fun n => (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => ⟪x, u⟫_ℝ)
    |>.comp_stronglyMeasurable (hP.stronglyAdapted n), @fun i j hij => ?_⟩
  have h1 := (innerSL ℝ u).comp_condExp_comm (m := 𝒢 i) (hP.integrable j)
  have h2 : (fun ω => ⟪P j ω, u⟫_ℝ) = innerSL ℝ u ∘ P j := by
    funext ω
    rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [h2]
  filter_upwards [h1, hP.condExp_ae_eq hij] with ω h3 h4
  rw [← h3, Function.comp_apply, h4, innerSL_apply_apply, real_inner_comm]

 
theorem lintegral_iSup_inner_ne_top (hP : ∀ n, Measurable (P n))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) ∂μ ≠ ∞) (u : EuclideanSpace ℝ ι) :
    ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√(k : ℝ) * |⟪P k ω, u⟫_ℝ - ⟪P (k + 1) ω, u⟫_ℝ|) ∂μ ≠ ∞ := by
  obtain ⟨S, hS⟩ : ∃ S : ι → Ω → ℝ≥0∞, ∀ i ω, S i ω = ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) := ⟨_, fun _ _ => rfl⟩
  have hPi (k : ℕ) (i : ι) : Measurable fun ω => P k ω i :=
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι => x i).comp (hP k)
  have hSm (i : ι) : Measurable (S i) := by
    have h1 : S i = fun ω => ⨆ k : ℕ, ENNReal.ofReal
        (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) := funext (hS i)
    rw [h1]
    exact Measurable.iSup fun k =>
      (((hPi (k + 1) i).sub (hPi k i)).norm.const_mul _).ennreal_ofReal
  have h1 (ω : Ω) : (⨆ k : ℕ, ENNReal.ofReal
      (√(k : ℝ) * |⟪P k ω, u⟫_ℝ - ⟪P (k + 1) ω, u⟫_ℝ|)) ≤ ∑ i, S i ω * ENNReal.ofReal |u i| := by
    refine iSup_le fun k => ?_
    have h2 : √(k : ℝ) * |⟪P k ω, u⟫_ℝ - ⟪P (k + 1) ω, u⟫_ℝ| ≤
        ∑ i, √((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i| * |u i| := by
      have h3 : ⟪P k ω, u⟫_ℝ - ⟪P (k + 1) ω, u⟫_ℝ = ∑ i, (P k ω i - P (k + 1) ω i) * u i := by
        rw [← inner_sub_left, PiLp.inner_apply]
        exact sum_congr rfl fun i _ => mul_comm _ _
      have h4 : √(k : ℝ) ≤ √((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      rw [h3]
      refine (mul_le_mul h4 (abs_sum_le_sum_abs _ _) (abs_nonneg _)
        (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_sub_comm, mul_assoc]
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), hS]
    exact mul_le_mul' (le_iSup (fun k : ℕ => ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|)) k) le_rfl
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
  rw [lintegral_finsetSum _ fun i _ => (hSm i).mul_const _]
  refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
  rw [lintegral_mul_const _ (hSm i)]
  refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ?_) ENNReal.ofReal_lt_top
  simp only [hS]
  exact ha i

 
theorem aemeasurable_of_tendsto_realizedCovariance (hP : ∀ n, Measurable (P n))
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 (U ω))) :
    AEMeasurable U μ := by
  have h1 : AEMeasurable (fun ω i j => U ω i j) μ := by
    refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => ?_
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n =>
      ((measurable_realizedCovariance (n := n) fun k _ => hP k).eval_matrix (i := i)
        (j := j)).aemeasurable) ?_
    filter_upwards [hV] with ω hω
    exact ((continuous_id.matrix_elem i j).tendsto _).comp hω
  exact h1

variable [DecidableEq ι] [IsProbabilityMeasure μ]





theorem vectorConditionalLimit_of_realizedCovariance (hP : Martingale P 𝒢 μ)
    (hP' : Integrable P' μ) (hlim : Tendsto (fun n => eLpNorm (P n - P') 1 μ) atTop (𝓝 0))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 (U ω))) :
    VectorConditionalLimit μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) • (P' ω - P n ω))
      (randomVectorNormal U) := by
  have hPm (n : ℕ) : Measurable (P n) := ((hP.stronglyAdapted n).mono (𝒢.le n)).measurable
  have hUm : AEMeasurable U μ := aemeasurable_of_tendsto_realizedCovariance hPm hV
  have hU0 : ∀ᵐ ω ∂μ, (U ω).PosSemidef := by
    filter_upwards [hV] with ω hω
    exact posSemidef_of_tendsto (fun n => posSemidef_realizedCovariance P n ω) hω
  refine VectorConditionalLimit.congr_limit (K := randomVectorNormal (hUm.mk U)) ?_ ?_
  swap
  · filter_upwards [hUm.ae_eq_mk] with ω hω
    exact randomVectorNormal_congr hω.symm
  refine (vectorConditionalLimit_iff_inner (fun n => 𝒢.le n)
    (fun n => ((hP'.aestronglyMeasurable.sub (hP.integrable n).aestronglyMeasurable).const_smul
      (√(n : ℝ))).aemeasurable) (measurable_randomVectorNormal hUm.measurable_mk)).2 fun u => ?_
  have hL (x : EuclideanSpace ℝ ι) : ⟪x, -u⟫_ℝ = -⟪x, u⟫_ℝ := inner_neg_right _ _
  have h1 := crimaldi_martingale (V' := fun ω => ⟪P' ω, -u⟫_ℝ)
    (U := fun ω => u.ofLp ⬝ᵥ (U ω *ᵥ u.ofLp)) (martingale_inner hP (-u)) (hP'.inner_const (-u))
    ?_ (lintegral_iSup_inner_ne_top hPm ha (-u)) ?_ ?_
  · have h2 : (fun (n : ℕ) ω => √(n : ℝ) * (⟪P n ω, -u⟫_ℝ - ⟪P' ω, -u⟫_ℝ)) =
        fun (n : ℕ) ω => ⟪√(n : ℝ) • (P' ω - P n ω), u⟫_ℝ := by
      funext n ω
      rw [real_inner_smul_left, inner_sub_left, hL, hL]
      ring
    rw [h2] at h1
    refine h1.congr_limit ?_
    filter_upwards [hU0, hUm.ae_eq_mk] with ω h3 h4
    rw [randomVectorNormal_congr h4.symm, randomVectorNormal_map_inner h3]
  · have h2 : Tendsto (fun n => ENNReal.ofReal ‖u‖ * eLpNorm (P n - P') 1 μ) atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖u‖) hlim
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (((martingale_inner hP (-u)).integrable n).aestronglyMeasurable.sub
          (hP'.inner_const (-u)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_) 1
    rw [Pi.sub_apply, Pi.sub_apply, ← inner_sub_left, mul_comm]
    exact (norm_inner_le_norm _ _).trans (by rw [norm_neg])
  · filter_upwards [hU0] with ω hω
    simpa using hω.dotProduct_mulVec_nonneg u.ofLp
  · filter_upwards [hV] with ω hω
    obtain ⟨h2, h3⟩ := tail_of_tendsto_realizedCovariance hω u
    refine (ENNReal.tendsto_ofReal h3).congr fun n => ?_
    have h4 : Summable fun k => ⟪P (n + k) ω - P (n + k + 1) ω, u⟫_ℝ ^ 2 :=
      ((summable_nat_add_iff n).2 h2).congr fun k => by rw [add_comm k n]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h4]
    congr 1
    refine tsum_congr fun k => ?_
    rw [← inner_sub_left, hL, neg_sq]





theorem ae_tendsto_studentized_of_posDef (hP : Martingale P 𝒢 μ) (hP' : Integrable P' μ)
    (hlim : Tendsto (fun n => eLpNorm (P n - P') 1 μ) atTop (𝓝 0))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 (U ω)))
    {κ : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hκ : ∀ n, IsVectorCondLaw μ (𝒢 n)
      (fun ω => √(n : ℝ) • whitening (realizedCovariance P n ω) (P' ω - P n ω)) (κ n)) :
    ∀ᵐ ω ∂μ, (U ω).PosDef → Tendsto (fun n => κ n ω) atTop
      (𝓝 ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩) := by
  have hPm (n : ℕ) : Measurable (P n) := ((hP.stronglyAdapted n).mono (𝒢.le n)).measurable
  have hS : NullMeasurableSet {ω | (U ω).det ≠ 0} μ :=
    ((continuous_id.matrix_det.measurable.comp_aemeasurable
      (aemeasurable_of_tendsto_realizedCovariance hPm hV)).nullMeasurable
        (measurableSet_singleton 0)).compl
  have hU0 : ∀ᵐ ω ∂μ, (U ω).PosSemidef := by
    filter_upwards [hV] with ω hω
    exact posSemidef_of_tendsto (fun n => posSemidef_realizedCovariance P n ω) hω
  have h1 := (vectorConditionalLimit_of_realizedCovariance hP hP' hlim ha hV).known_linear_on
    (fun n => 𝒢.le n)
    (fun n => ((hP'.aestronglyMeasurable.sub (hP.integrable n).aestronglyMeasurable).const_smul
      (√(n : ℝ))).aemeasurable)
    (A := fun n ω => whitening (realizedCovariance P n ω)) (A' := fun ω => whitening (U ω))
    (K' := fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩)
    (fun n => (measurable_whitening.comp (measurable_realizedCovariance fun k hk =>
      ((hP.stronglyAdapted k).mono (𝒢.mono hk)).measurable)).stronglyMeasurable) hS ?_
    measurable_const ?_ (κ' := κ) (by simpa only [map_smul] using hκ)
  · filter_upwards [h1] with ω h2 h3 using h2 h3.det_pos.ne'
  · filter_upwards [hV, hU0] with ω h2 h3 h4
    exact tendsto_whitening_realizedCovariance (h3.posDef_iff_det_ne_zero.2 h4) h2
  · filter_upwards [hU0] with ω h3 h4
    exact (randomVectorNormal_map_whitening (h3.posDef_iff_det_ne_zero.2 h4)).symm




theorem vectorConditionalLimit_studentized (hP : Martingale P 𝒢 μ) (hP' : Integrable P' μ)
    (hlim : Tendsto (fun n => eLpNorm (P n - P') 1 μ) atTop (𝓝 0))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) ∂μ ≠ ∞)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 (U ω)))
    (hU : ∀ᵐ ω ∂μ, (U ω).PosDef) :
    VectorConditionalLimit μ (fun n => 𝒢 n)
      (fun n ω => √(n : ℝ) • whitening (realizedCovariance P n ω) (P' ω - P n ω))
      fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := fun κ hκ => by
  filter_upwards [ae_tendsto_studentized_of_posDef hP hP' hlim ha hV hκ, hU] with ω h1 h2
  exact h1 h2

end CovarianceLoss.GaussianInterval
