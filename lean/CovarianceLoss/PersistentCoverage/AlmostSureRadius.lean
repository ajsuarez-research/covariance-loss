import CovarianceLoss.PersistentCoverage.OrderedLimits
import CovarianceLoss.PersistentCoverage.TangentCoverage
















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct Ring

universe u

section Path

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {γ : Measure H} [IsGaussian γ]
  {L : ℕ → Measure H} {α : ℝ}



theorem tendsto_normQuantile_of_wasserstein [∀ n, IsProbabilityMeasure (L n)]
    (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : Tendsto (fun n => wassersteinTwo (L n) γ) atTop (𝓝 0)) :
    Tendsto (fun n => normQuantile (L n) α) atTop (𝓝 (normQuantile γ α)) := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [(tendsto_normCDF_of_wasserstein hγ hγ0 hW t).eventually
      (gt_mem_nhds (normCDF_lt hα ht))] with n hn
    exact not_le.1 fun h => not_le.2 hn ((normQuantile_le_iff hα t).1 h)
  · obtain ⟨s, hs, hst⟩ := exists_between ht
    filter_upwards [(tendsto_normCDF_of_wasserstein hγ hγ0 hW s).eventually
      (lt_mem_nhds (lt_normCDF hγ hγ0 hα hs))] with n hn
    exact ((normQuantile_le_iff hα s).2 hn.le).trans_lt hst

omit [CompleteSpace H] [IsGaussian γ] in
 
theorem tendsto_wassersteinTwo_map_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {T : ℕ → H →L[ℝ] G}
    {T₀ : H →L[ℝ] G} (h2 : ∫⁻ y, ‖y‖ₑ ^ 2 ∂γ ≠ ∞)
    (hW : Tendsto (fun n => wassersteinTwo (L n) γ) atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 T₀)) :
    Tendsto (fun n => wassersteinTwo ((L n).map (T n)) (γ.map T₀)) atTop (𝓝 0) := by
  have hempty {X : ℕ → ℝ≥0∞} (hX : Tendsto X atTop (𝓝 0)) (ε : ℝ≥0∞) (hε : 0 < ε) :
      Tendsto (fun n => Measure.dirac () {_ω : Unit | ε ≤ X n}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hX.eventually (gt_mem_nhds hε)] with n hn
    have h3 : {_ω : Unit | ε ≤ X n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (h : ε ≤ _) => absurd h (not_le.2 hn)
    rw [h3, measure_empty]
  have h1 := tendsto_measure_wassersteinTwo_map (S := Measure.dirac ()) (L := fun n _ => L n)
    (T := fun n _ => T n) (T₀ := T₀) h2 (hempty hW)
    (fun ε hε => hempty (tendsto_iff_edist_tendsto_0.1 hT) ε hε)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [(h1 ε hε).eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra h3
  have h4 : {_ω : Unit | ε ≤ wassersteinTwo ((L n).map (T n)) (γ.map T₀)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => (not_le.1 h3).le
  rw [h4, measure_univ] at hn
  exact lt_irrefl _ hn

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {Φ : E → H}
  {P : Measure E}




theorem ae_tendsto_credibleRadius (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hΦ : StronglyMeasurable Φ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) γ) atTop (𝓝 0)) :
    0 < normQuantile γ α ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
        √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop (𝓝 (normQuantile γ α)) := by
  refine ⟨normQuantile_pos hγ hγ0 hα, ?_⟩
  filter_upwards [hW] with ω hω
  refine (tendsto_normQuantile_of_wasserstein hγ hγ0 hα hω).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hM : IsProbabilityMeasure ((continuation (R.future n) (samplePrefix n ω)).map
      (R.terminalFeature Φ n (samplePrefix n ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      (R.stronglyMeasurable_terminalFeature hΦ n _).measurable.aemeasurable).2 inferInstance
  rw [scaledFeatureLaw_eq_map hΦ, normQuantile_map (Real.sqrt_pos.2 (by exact_mod_cast hn)),
    credibleRadius_eq_ballRadius hΦ]

end Path

section Simplex

variable {E : Type u} [Fintype E] [DecidableEq E] [Nontrivial E] [MeasurableSpace E]
  [MeasurableSingletonClass E] (S : PersistentSmoother E) {p : openSimplex E} {a : ℝ} (ha : 0 < a)
  (q₀ : openSimplex E) (hcont : ContinuousAt S.kernel p)
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
    Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
  {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

include hcont hA hq hα

 
theorem ae_tendsto_ball_tangent :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n : ℕ => n * (S.rule ha q₀).credibleRadius (coordinate E) α n
        (samplePrefix n ω) ^ 2) atTop (𝓝 (ballQuantile S p α)) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hG : (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U).PosDef := by
    rw [← isPosDef_coordOp_iff hU hP, coordOp_continuation]
    exact isPosDef_continuationOp S p hA
  have h1 := (ae_tendsto_credibleRadius (S.rule ha q₀) (P := vecLaw (p : EuclideanSpace ℝ E))
    (Φ := coordFeature U) integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef hG) (stronglyMeasurable_coordFeature U) hα (by
      simpa only [scaledFeatureLaw_coordFeature] using
        conditional_continuation_limit S ha q₀ hcont hP hq)).2
  have h2 : ballQuantile S p α = normQuantile (multivariateGaussian 0
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) α ^ 2 := by
    rw [ballQuantile, ← weightedChiSq_tangentEigenvalues hU hP hG.isHermitian
      (coordOp_continuation S p hU hP), lawQuantile_weightedChiSq hG.posSemidef hα]
  filter_upwards [h1] with ω hω
  rw [h2]
  refine (hω.pow 2).congr fun n => ?_
  rw [credibleRadius_coordinate _ ha hP, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]



theorem ae_tendsto_tangentQuantile {G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E}
    (hpd : ∀ n, 0 < n → ∀ x, IsPosDef (G n x))
    (hG : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => ‖G n (samplePrefix n ω) - continuationOp S p‖ₑ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => tangentQuantile (S.rule ha q₀) G α n (samplePrefix n ω)) atTop
        (𝓝 (chiSqQuantile E α)) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  set g := tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U with hg
  have hgp : g.PosDef := by
    rw [← isPosDef_coordOp_iff hU hP, hg, coordOp_continuation]
    exact isPosDef_continuationOp S p hA
  have hmap : (multivariateGaussian 0 g).map (whitening g) =
      multivariateGaussian 0 (1 : Matrix _ _ ℝ) := by
    rw [multivariateGaussian_map_whitening hgp.posSemidef, normalizedCovariance_self hgp]
  have h2γ : ∫⁻ y, ‖y‖ₑ ^ 2 ∂(multivariateGaussian 0 g) ≠ ∞ := by
    have h3 := (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 g)).eLpNorm_lt_top
    have h4 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      aestronglyMeasurable_id).1 h3
    simpa using h4.ne
  filter_upwards [conditional_continuation_limit S ha q₀ hcont hP hq, hG] with ω h1 h2
  have h3 : Tendsto (fun n => (coordOp hU hP).symm (G n (samplePrefix n ω))) atTop (𝓝 g) := by
    refine tendsto_of_coordOp hU hP ?_
    simpa only [StarAlgEquiv.apply_symm_apply, hg, coordOp_continuation] using h2
  have h4 : Tendsto (fun n => whitening ((coordOp hU hP).symm (G n (samplePrefix n ω)))) atTop
      (𝓝 (whitening g)) := by
    refine (continuousWithinAt_whitening hgp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact posDef_symm hU hP (hpd n hn _)
  have h5 : Tendsto (fun n => wassersteinTwo (tangentLaw (S.rule ha q₀) U n (samplePrefix n ω))
      (multivariateGaussian 0 g)) atTop (𝓝 0) := by
    simpa only [tangentLaw, S.stateVec_rule] using h1
  have h6 := tendsto_wassersteinTwo_map_clm h2γ h5 h4
  rw [hmap] at h6
  have hprob (n : ℕ) : IsProbabilityMeasure ((tangentLaw (S.rule ha q₀) U n (samplePrefix n ω)).map
      (whitening ((coordOp hU hP).symm (G n (samplePrefix n ω))))) :=
    (Measure.isProbabilityMeasure_map_iff (ContinuousLinearMap.continuous _).aemeasurable).2
      inferInstance
  have h7 := (tendsto_normQuantile_of_wasserstein integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef PosDef.one) hα h6).pow 2
  rw [chiSqQuantile, lawQuantile_chiSq hα]
  refine h7.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← tangentQuantile_eq hU hP, ellipsoidQuantile_eq _ U _ (posDef_symm hU hP (hpd n hn _)) hα]



theorem ae_tendsto_tangentQuantile_plugin :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => tangentQuantile (S.rule ha q₀) (pluginOp S ha q₀) α n (samplePrefix n ω))
        atTop (𝓝 (chiSqQuantile E α)) :=
  ae_tendsto_tangentQuantile S ha q₀ hcont hA hq hα (fun _ hn x => isPosDef_pluginOp S ha q₀ hn x)
    (ae_tendsto_pluginOp S ha q₀ hcont hq)

end Simplex

end CovarianceLoss.PersistentCoverage
