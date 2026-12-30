import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.Interior.BallTransfer
import CovarianceLoss.Interior.VectorLimit
import CovarianceLoss.SpectralCollapse.CredibleBall













namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a B : ℝ}
  {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P]

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology H] in


theorem credibleRadius_eq_ballRadius (hΦ : StronglyMeasurable Φ) (α : ℝ) (n : ℕ)
    (x : Fin n → E) : R.credibleRadius Φ α n x =
      ballRadius ((continuation (R.future n) x).map (R.terminalFeature Φ n x))
        (∫ z, Φ z ∂R.opinion n x) α := by
  have hm := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  rw [HarmonicRule.credibleRadius, ballRadius]
  congr 1
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    map_measureReal_apply hm (measurableSet_le (by fun_prop) (by fun_prop))]
  rfl

omit [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology H] in


theorem scaledFeatureLaw_eq_map (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    (R.scaledFeatureLaw Φ n x : Measure H) =
      ((continuation (R.future n) x).map (R.terminalFeature Φ n x)).map
        fun z => √n • (z - ∫ y, Φ y ∂R.opinion n x) := by
  have hF : Measurable fun u : H => √n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [Measure.map_map hF (R.stronglyMeasurable_terminalFeature hΦ n x).measurable]
  rfl

omit [StandardBorelSpace E] [Nonempty E] in





theorem credibleBall_coverage_limit {γ γ' : Measure H} [IsGaussian γ] [IsGaussian γ']
    (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) (hγ' : ∫ x, x ∂γ' = 0)
    (hγ0' : γ' ≠ Measure.dirac 0) (hΦ : StronglyMeasurable Φ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : VanishesInProbability P fun n x =>
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H) γ)
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) γ') :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (normCDF γ' (normQuantile γ α))) := by
  have hM (n : ℕ) (ω : ℕ → E) : IsProbabilityMeasure
      ((continuation (R.future n) (samplePrefix n ω)).map
        (R.terminalFeature Φ n (samplePrefix n ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      (R.stronglyMeasurable_terminalFeature hΦ n _).measurable.aemeasurable).2 inferInstance
  have hs : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL (t : ℝ) := tendstoInMeasure_normCDF_of_wasserstein
    (S := Measure.infinitePi fun _ : ℕ => P)
    (L := fun n ω => (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H)) hγ hγ0 hW t
  simp only [scaledFeatureLaw_eq_map hΦ] at hL
  obtain ⟨h1, h2⟩ := gaussian_coverage_limit hγ hγ0 hγ' hγ0' hα hs hL hZ
  simp only [← credibleRadius_eq_ballRadius hΦ] at h1 h2
  refine ⟨h1, h2.congr fun n => ?_⟩
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, HarmonicRule.credibleBall, Set.mem_ofPred_eq,
    norm_sub_rev]

omit [StandardBorelSpace E] [Nonempty E] in



theorem credibleBall_coverage {γ : Measure H} [IsGaussian γ] (hγ : ∫ x, x ∂γ = 0)
    (hγ0 : γ ≠ Measure.dirac 0) (hΦ : StronglyMeasurable Φ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hW : VanishesInProbability P fun n x =>
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H) γ)
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) γ) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop (𝓝 (1 - α)) := by
  have h := credibleBall_coverage_limit hγ hγ0 hγ hγ0 hΦ hα hW hZ
  rwa [normCDF_normQuantile hγ hγ0 hα] at h

end Hilbert

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : E → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

omit [StandardBorelSpace E] [Nonempty E] in


theorem multivariateGaussian_ne_dirac (hi : MemLp Φ 2 P)
    (hS : ∀ i j, cov[(Φ · i), (Φ · j); P] = S i j) {t : EuclideanSpace ℝ ι}
    (ht : 0 < Var[fun y => ⟪t, Φ y⟫; P]) : multivariateGaussian 0 S ≠ Measure.dirac 0 := by
  intro h0
  have h1 := map_inner_multivariateGaussian hi hS t
  have hm : Measurable fun z : EuclideanSpace ℝ ι => ⟪t, z⟫ := by fun_prop
  rw [h0, Measure.map_dirac' hm, inner_zero_right] at h1
  have h2 : Var[fun y => ⟪t, Φ y⟫; P].toNNReal ≠ 0 := (Real.toNNReal_pos.2 ht).ne'
  have h3 := nullSingletonClass_gaussianReal (μ := 0) h2
  have h4 : gaussianReal 0 Var[fun y => ⟪t, Φ y⟫; P].toNNReal {0} = 0 := measure_singleton _
  rw [← h1, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h4
  exact one_ne_zero h4







theorem gaussian_limit_and_ball_coverage (ha : 0 < a) (hΦ : Measurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hS : ∀ i j, cov[(Φ · i), (Φ · j); P] = S i j) {t : EuclideanSpace ℝ ι}
    (ht : 0 < Var[fun y => ⟪t, Φ y⟫; P])
    (hV : ∀ t, ConvergesInProbability P (fun n x => Var[fun y => ⟪t, Φ y⟫; R.opinion n x])
      Var[fun y => ⟪t, Φ y⟫; P])
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) :
    (VanishesInProbability P fun n x =>
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure (EuclideanSpace ℝ ι))
        (multivariateGaussian 0 S)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile (multivariateGaussian 0 S) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop (𝓝 (1 - α)) := by
  have hi : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hW := vanishes_wassersteinTwo_euclidean ha hΦ hB hS hV hΩ
  have hZ := R.tendstoInDistribution_of_centering hΦ.stronglyMeasurable hc
    (tendstoInDistribution_empiricalMean hΦ hi hS (HasLaw.id (μ := multivariateGaussian 0 S)))
  exact ⟨hW, fun α hα => credibleBall_coverage integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac hi hS ht) hΦ.stronglyMeasurable hα hW hZ⟩

end Euclidean

end CovarianceLoss.Interior
