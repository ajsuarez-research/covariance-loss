import CovarianceLoss.PersistentCoverage.ContinuationEllipsoid
import CovarianceLoss.PersistentCoverage.RandomShape



















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

 
theorem convergesInProbability_congr_pos {E : Type*} [MeasurableSpace E] {P : Measure E}
    {X Y : ∀ n, (Fin n → E) → ℝ} {c : ℝ} (hX : ConvergesInProbability P X c)
    (h : ∀ n, 0 < n → ∀ x, X n x = Y n x) : ConvergesInProbability P Y c := by
  intro ε hε
  refine (hX ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [h n hn]

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ} {G V : Matrix m m ℝ} {a : ℝ}
  {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P]
  {M : ∀ n, (Fin n → E) → Matrix m m ℝ} {α : ℝ}

 
theorem whitened_limits [Nonempty m] (hG : G.PosDef) (hVG : (V - G).PosSemidef)
    (hW : VanishesInProbability P fun n x =>
      wassersteinTwo (tangentLaw R U n x) (multivariateGaussian 0 G))
    (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        (R.stateVec n (samplePrefix n ω) - massVec P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P) (multivariateGaussian 0 V))
    (hpd : ∀ n, 0 < n → ∀ x, (M n x).PosDef)
    (hM : ∀ i j, ConvergesInProbability P (fun n x => M n x i j) (G i j))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability P
        (fun n x => normQuantile ((tangentLaw R U n x).map (whitening (M n x))) α)
        (normQuantile (multivariateGaussian 0 (1 : Matrix m m ℝ)) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ‖whitening (M n (samplePrefix n ω))
          (√n • tangentCoord U (R.stateVec n (samplePrefix n ω) - massVec P))‖ ≤
            normQuantile ((tangentLaw R U n (samplePrefix n ω)).map
              (whitening (M n (samplePrefix n ω)))) α}) atTop
        (𝓝 (normCDF (multivariateGaussian 0 (normalizedCovariance G V))
          (normQuantile (multivariateGaussian 0 (1 : Matrix m m ℝ)) α))) ∧
      ConvergesInProbability P
        (fun n x => normCDF ((tangentLaw R U n x).map (whitening (M n x)))
          (normQuantile ((tangentLaw R U n x).map (whitening (M n x))) α)) (1 - α) := by
  have hVp : V.PosSemidef := by
    have h1 := hVG.add hG.posSemidef
    rwa [sub_add_cancel] at h1
  have hN : (normalizedCovariance G V).PosDef := by
    have h1 := (PosDef.one (n := m) (R := ℝ)).posSemidef_add
      (posSemidef_normalizedCovariance_sub_one hG hVG)
    rwa [sub_add_cancel] at h1
  have hm1 : (multivariateGaussian 0 G).map (whitening G) =
      multivariateGaussian 0 (1 : Matrix m m ℝ) := by
    rw [multivariateGaussian_map_whitening hG.posSemidef, normalizedCovariance_self hG]
  have hm2 : (multivariateGaussian 0 V).map (whitening G) =
      multivariateGaussian 0 (normalizedCovariance G V) := multivariateGaussian_map_whitening hVp
  have hM' (i j : m) : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => M n (samplePrefix n ω) i j) atTop fun _ => G i j := by
    have h1 := hM i j
    rw [convergesInProbability_iff] at h1
    exact h1
  have hT := tendstoInMeasure_whitening (μ := Measure.infinitePi fun _ : ℕ => P)
    (M := fun n ω => M n (samplePrefix n ω)) hG
    ((eventually_gt_atTop 0).mono fun n hn ω => hpd n hn _) hM'
  have hTm (n : ℕ) : AEMeasurable (fun ω : ℕ → E => whitening (M n (samplePrefix n ω)))
      (Measure.infinitePi fun _ : ℕ => P) :=
    ((measurable_of_countable fun x : Fin n → E => whitening (M n x)).comp
      (measurable_samplePrefix n)).aemeasurable
  obtain ⟨h1, h2, -, h4⟩ := coverage_of_random_shape
    (S := Measure.infinitePi fun _ : ℕ => P)
    (L := fun n ω => tangentLaw R U n (samplePrefix n ω)) (T₀ := whitening G)
    (T := fun n ω => whitening (M n (samplePrefix n ω))) (γ := multivariateGaussian 0 G)
    (γ' := multivariateGaussian 0 V) integral_id_multivariateGaussian
    integral_id_multivariateGaussian
    (by rw [hm1]; exact multivariateGaussian_ne_dirac_of_posDef PosDef.one)
    (by rw [hm2]; exact multivariateGaussian_ne_dirac_of_posDef hN) hα hW hZ hT hTm
  rw [hm1] at h1 h2
  rw [hm2] at h2
  exact ⟨convergesInProbability_iff.2 h1, h2, convergesInProbability_iff.2 h4⟩

omit [IsProbabilityMeasure P] in
 
theorem ellipsoidQuantile_tendsto (hpd : ∀ n, 0 < n → ∀ x, (M n x).PosDef)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {r : ℝ} (h : ConvergesInProbability P
      (fun n x => normQuantile ((tangentLaw R U n x).map (whitening (M n x))) α) r) :
    ConvergesInProbability P (ellipsoidQuantile R U M α) (r ^ 2) := by
  have h1 := h.comp₂ h (φ := fun z => z.1 * z.2) (by fun_prop)
  rw [pow_two]
  refine convergesInProbability_congr_pos h1 fun n hn x => ?_
  rw [ellipsoidQuantile_eq _ U M (hpd n hn x) hα, pow_two]

 
theorem ellipsoid_coverage_tendsto (hpd : ∀ n, 0 < n → ∀ x, (M n x).PosDef)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {l : ℝ}
    (h : Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ‖whitening (M n (samplePrefix n ω))
        (√n • tangentCoord U (R.stateVec n (samplePrefix n ω) - massVec P))‖ ≤
          normQuantile ((tangentLaw R U n (samplePrefix n ω)).map
            (whitening (M n (samplePrefix n ω)))) α}) atTop (𝓝 l)) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | massVec P ∈ continuationEllipsoid R U M α n (samplePrefix n ω)}) atTop (𝓝 l) := by
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  exact (mem_ellipsoid_iff R U M (hpd n hn _) hα (massVec_nonneg P) (sum_massVec P)).symm

omit [IsProbabilityMeasure P] in
 
theorem ellipsoid_content_tendsto [Nonempty E] (ha : 0 < a)
    (hpd : ∀ n, 0 < n → ∀ x, (M n x).PosDef) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : ConvergesInProbability P
      (fun n x => normCDF ((tangentLaw R U n x).map (whitening (M n x)))
        (normQuantile ((tangentLaw R U n x).map (whitening (M n x))) α)) (1 - α)) :
    ConvergesInProbability P (fun n x => (continuation (R.future n) x).real
      {y | terminalVec R n x y ∈ continuationEllipsoid R U M α n x}) (1 - α) :=
  convergesInProbability_congr_pos h fun n hn x =>
    (content_ellipsoid_eq R U M ha (hpd n hn x) hα).symm

end CovarianceLoss.PersistentCoverage
