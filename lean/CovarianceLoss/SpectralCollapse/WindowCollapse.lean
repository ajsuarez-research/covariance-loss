import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CovarianceLoss.SpectralCollapse.EventLimsup
import CovarianceLoss.SpectralCollapse.LimitCovariance
import CovarianceLoss.SpectralCollapse.TangentRecursion

















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
open CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace NNReal

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {a : ℝ} {U : Matrix E m ℝ} [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E) (hU : Uᵀ * U = 1)
  (hP : U * Uᵀ = simplexProjector E) {L : ℝ}

 
theorem limitVar_tangentRecursion (A : Matrix m m ℝ) (hL : 1 ≤ L) (t : EuclideanSpace ℝ m) :
    (tangentRecursion S ha q₀ p hU hP).limitVar (toEuclideanCLM (n := m) (𝕜 := ℝ) A) L t =
      t.ofLp ⬝ᵥ limitCovariance A (tangentCovariance (p : EuclideanSpace ℝ E) U) L *ᵥ t.ofLp := by
  rw [quadForm_limitCovariance hL, GainRecursion.limitVar]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  congr 1
  rw [← integral_inner_noise_sq S ha q₀ p hU hP, GainRecursion.projMoment]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [map_mul, toEuclideanCLM_algPow]
  rfl

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem tangentCovariance_posDef_openSimplex (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) :
    (tangentCovariance (p : EuclideanSpace ℝ E) U).PosDef := by
  have := nonempty_of_openSimplex p
  exact tangentCovariance_posDef p.2.1 p.2.2 hU (tangent_transpose_mul_ones hU hP)

 
theorem tendsto_law_freshTerm (A : Matrix m m ℝ) (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ =>
      ((Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).map
        ((tangentRecursion S ha q₀ p hU hP).freshTerm (toEuclideanCLM (n := m) (𝕜 := ℝ) A)
          ⌊(n : ℝ) / L⌋₊ n)).toProbabilityMeasure) atTop
      (𝓝 (multivariateGaussian 0
        (limitCovariance A (tangentCovariance (p : EuclideanSpace ℝ E) U) L)).toProbabilityMeasure)
          := by
  set R := tangentRecursion S ha q₀ p hU hP with hR
  set A' := toEuclideanCLM (n := m) (𝕜 := ℝ) A with hA'
  have hS := (tangentCovariance_posDef_openSimplex p hU hP).posSemidef
  have hV := posSemidef_limitCovariance (A := A) hS hL
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (R.tendsto_law_inner_freshTerm A' hL t) 1
  simp only [Measure.coe_toProbabilityMeasure] at h1 ⊢
  have h2 : charFun (gaussianReal 0 (R.limitVar A' L t).toNNReal) 1 =
      charFun (multivariateGaussian 0
        (limitCovariance A (tangentCovariance (p : EuclideanSpace ℝ E) U) L)) t := by
    rw [charFun_multivariateGaussian hV, charFun_gaussianReal,
      Real.coe_toNNReal _ (R.limitVar_nonneg A' hL t), hR, hA',
      limitVar_tangentRecursion S ha q₀ p hU hP A hL t]
    simp
  rw [← h2]
  refine h1.congr fun n => ?_
  have h3 := R.stronglyMeasurable_freshTerm A' ⌊(n : ℝ) / L⌋₊ n
  have h4 : Measurable fun ω => ⟪t, R.freshTerm A' ⌊(n : ℝ) / L⌋₊ n ω⟫ :=
    ((innerSL ℝ t).continuous.comp_stronglyMeasurable h3).measurable
  rw [charFun_apply_real, charFun_apply, integral_map h3.measurable.aemeasurable (by fun_prop),
    integral_map h4.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [real_inner_comm, Complex.ofReal_one, one_mul]




theorem limsup_measureReal_state_le (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) (hL : 1 ≤ L) {r : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < maxEigenvalue (limitCovariance (tangentGain (S.kernel p) U)
      (tangentCovariance (p : EuclideanSpace ℝ E) U) L)) :
    limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r}) atTop ≤
        2 * stdCDF ((r + 1) / √(maxEigenvalue (limitCovariance (tangentGain (S.kernel p) U)
          (tangentCovariance (p : EuclideanSpace ℝ E) U) L))) - 1 := by
  set A := tangentGain (S.kernel p) U with hA
  set V := limitCovariance A (tangentCovariance (p : EuclideanSpace ℝ E) U) L with hVdef
  have hV : V.IsHermitian := isHermitian_limitCovariance
    (tangentCovariance_posDef_openSimplex p hU hP).isHermitian hL
  have hm : Nonempty m := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [maxEigenvalue_eq hV, Real.iSup_of_isEmpty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨u, hu1, -, hu⟩ := exists_unit_eigenvector hV
  have hvar := limitVar_tangentRecursion S ha q₀ p hU hP A hL u
  rw [← hVdef, hu] at hvar
  have hmain := (tangentRecursion S ha q₀ p hU hP).limsup_measureReal_path_le_stdCDF
    (toEuclideanCLM (n := m) (𝕜 := ℝ) A)
    (hasLocalGain_tangentRecursion S ha q₀ p hU hP hcont) hL hu1.le (by rwa [hvar]) hr
  rw [hvar] at hmain
  simpa only [norm_tangentRecursion_path] using hmain

omit [MeasurableSpace E] [MeasurableSingletonClass E] in


theorem tendsto_maxEigenvalue_window (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom)) (h0 : lam ≠ 0)
    (hre : lam.re ≤ 1 / 2) :
    Tendsto (fun L => maxEigenvalue (limitCovariance (tangentGain (S.kernel p) U)
      (tangentCovariance (p : EuclideanSpace ℝ E) U) L)) atTop atTop := by
  obtain ⟨w, hw, h⟩ := exists_left_eigenvector hlam
  exact tendsto_maxEigenvalue_limitCovariance (tangentCovariance_posDef_openSimplex p hU hP) hw h h0
    hre



theorem tendsto_measureReal_state_le_of_window (hcont : ContinuousAt S.kernel p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom)) (h0 : lam ≠ 0)
    (hre : lam.re ≤ 1 / 2) (r : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r})
      atTop (𝓝 0) := by
  set f : ℕ → ℝ → ℝ := fun n r => (Measure.infinitePi fun _ : ℕ =>
    vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r} with hf
  have hmono (n : ℕ) : f n r ≤ f n (max r 0) :=
    measureReal_mono fun ω hω => le_trans (Set.mem_ofPred_eq ▸ hω) (le_max_left _ _)
  have hr : 0 ≤ max r 0 := le_max_right _ _
  have hlim := tendsto_maxEigenvalue_window S p hU hP hlam h0 hre
  have h1 : Tendsto (fun L => 2 * stdCDF ((max r 0 + 1) / √(maxEigenvalue (limitCovariance
      (tangentGain (S.kernel p) U) (tangentCovariance (p : EuclideanSpace ℝ E) U) L))) - 1) atTop
        (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := max r 0 + 1)).div_atTop
      (Real.tendsto_sqrt_atTop.comp hlim)
    have h3 := ((continuous_stdCDF.tendsto 0).comp h2).const_mul 2 |>.sub_const 1
    rw [stdCDF_zero] at h3
    norm_num at h3
    exact h3
  have h2 : limsup (fun n => f n (max r 0)) atTop ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 1, hlim.eventually_gt_atTop 0] with L hL hpos
    exact limsup_measureReal_state_le S ha q₀ p hcont hU hP hL hr hpos
  have h3 : Tendsto (fun n => f n (max r 0)) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := 1) fun n => measureReal_le_one)
        (Eventually.of_forall fun n => measureReal_nonneg)) h2
      (isBoundedUnder_of ⟨1, fun n => measureReal_le_one⟩)
      (isBoundedUnder_of ⟨0, fun n => measureReal_nonneg⟩)
  exact squeeze_zero (fun n => measureReal_nonneg) hmono h3

end CovarianceLoss.SpectralCollapse
