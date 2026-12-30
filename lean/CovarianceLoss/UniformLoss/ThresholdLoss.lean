import CovarianceLoss.PosteriorBarycenter
import CovarianceLoss.UniformLoss.ThresholdDistance















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling

open scoped ENNReal

universe u

section Indicator

variable {E : Type u} {f : E → ℝ} {A : Set E}

 
noncomputable def thresholdFeature (f : E → ℝ) (t : ℝ) : E → ℝ :=
  {x | f x ≤ t}.indicator fun _ => 1

theorem norm_indicator_one_le (A : Set E) (y : E) : ‖A.indicator (fun _ => (1 : ℝ)) y‖ ≤ 1 := by
  refine (norm_indicator_le_norm_self (fun _ : E => (1 : ℝ)) y).trans ?_
  simp

theorem norm_thresholdFeature_le (f : E → ℝ) (t : ℝ) (y : E) : ‖thresholdFeature f t y‖ ≤ 1 :=
  norm_indicator_one_le _ y

variable [MeasurableSpace E]

theorem stronglyMeasurable_indicator_one (hA : MeasurableSet A) :
    StronglyMeasurable (A.indicator fun _ => (1 : ℝ)) :=
  stronglyMeasurable_const.indicator hA

theorem stronglyMeasurable_thresholdFeature (hf : Measurable f) (t : ℝ) :
    StronglyMeasurable (thresholdFeature f t) :=
  stronglyMeasurable_indicator_one (measurableSet_le hf measurable_const)

theorem integral_indicator_eq_real (hA : MeasurableSet A) (P : Measure E) :
    ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂P = P.real A := by
  rw [integral_indicator hA]
  simp

theorem memLp_indicator_one (hA : MeasurableSet A) (P : Measure E) [IsFiniteMeasure P] (p : ℝ≥0∞) :
    MemLp (A.indicator fun _ => (1 : ℝ)) p P :=
  MemLp.of_bound (stronglyMeasurable_indicator_one hA).aestronglyMeasurable 1
    (ae_of_all _ (norm_indicator_one_le A))

end Indicator

theorem integral_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y W : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hW : Integrable W μ)
    (h : ∀ ω, X ω ≤ 2 * Y ω + 2 * W ω) :
    ∫ ω, X ω ∂μ ≤ 2 * ∫ ω, Y ω ∂μ + 2 * ∫ ω, W ω ∂μ := by
  have h1 : Integrable (fun ω => 2 * Y ω + 2 * W ω) μ := (hY.const_mul 2).add (hW.const_mul 2)
  refine (integral_mono hX h1 h).trans (le_of_eq ?_)
  rw [integral_add (hY.const_mul 2) (hW.const_mul 2), integral_const_mul, integral_const_mul]

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {A B : Set E}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

 
noncomputable def limitLaw (n : ℕ) (x : Fin n → E) : Kernel (CoupledPath (Fin n → E) E) E :=
  (R.posteriorMean ha n x).comap observations measurable_observations

instance limitLaw_markov (n : ℕ) (x : Fin n → E) : IsMarkovKernel (R.limitLaw ha n x) := by
  unfold limitLaw
  infer_instance

 
theorem map_latent_zero (n : ℕ) (x : Fin n → E) :
    (R.jointLaw ha n x).map (latent 0) = stickLaw (a + n) (by positivity) (R.opinion n x) := by
  refine (path_initial_latent (R.coupledStep ha n) (R.latentKernel ha n 0) x).trans ?_
  simp only [latentKernel, stickKernel_apply, Nat.cast_zero, add_zero, R.future_zero]

 
theorem limitLaw_real_ae_eq (n : ℕ) (x : Fin n → E) (hA : MeasurableSet A) :
    (fun ω => (R.limitLaw ha n x ω).real A) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[fun ω => (initialMeasure (Fin n → E) E ω).real A |
        ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] := by
  have hΦ := stronglyMeasurable_indicator_one hA
  have hi := (memLp_indicator_one hA (R.opinion n x) 1).integrable le_rfl
  have h1 := (R.jointLaw_integrable ha n x hΦ hi).2.2.2.2.2.2
  have h2 := R.posteriorMean_feature ha n x hΦ hi
  rw [← R.jointLaw_observations ha n x] at h2
  have h3 := ae_of_ae_map measurable_observations.aemeasurable h2
  simp only [integral_indicator_eq_real hA] at h1 h3
  filter_upwards [h1, h3] with ω h4 h5
  rw [← h4]
  exact h5.2.symm



theorem featureLoss_indicator (n : ℕ) (x : Fin n → E) (hA : MeasurableSet A) :
    R.featureLoss (A.indicator fun _ => (1 : ℝ)) n x =
      ∫ ω, n * ((R.limitLaw ha n x ω).real A - (initialMeasure (Fin n → E) E ω).real A) ^ 2
        ∂R.jointLaw ha n x := by
  have hΦ := stronglyMeasurable_indicator_one hA
  have h1 := (R.jointLaw_hilbert ha n x hΦ
    (memLp_indicator_one hA (R.opinion n x) 2)).2.2.2.2.2.1
  rw [R.featureLoss_eq_joint ha hΦ n x, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [R.limitLaw_real_ae_eq ha n x hA] with ω h2
  simp only [integral_indicator_eq_real hA] at h2 ⊢
  rw [← h2, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem featureLoss_threshold (n : ℕ) (x : Fin n → E) (hf : Measurable f) (t : ℝ) :
    R.featureLoss (thresholdFeature f t) n x =
      ∫ ω, n * ((R.limitLaw ha n x ω).real {y | f y ≤ t} -
        (initialMeasure (Fin n → E) E ω).real {y | f y ≤ t}) ^ 2 ∂R.jointLaw ha n x :=
  R.featureLoss_indicator ha n x (measurableSet_le hf measurable_const)

include ha in
 
theorem featureLoss_indicator_le (n : ℕ) (x : Fin n → E) (hA : MeasurableSet A) :
    R.featureLoss (A.indicator fun _ => (1 : ℝ)) n x ≤ (R.opinion n x).real A := by
  have hΦ := stronglyMeasurable_indicator_one hA
  have hi := memLp_indicator_one hA (R.opinion n x) 2
  have h1 := (R.jointLaw_hilbert ha n x hΦ hi).2.2.2.2.1
  rw [← R.featureLoss_eq_joint ha hΦ n x] at h1
  have h2 : 0 ≤ n / (a + n + 1) * featureVariance (R.opinion n x) (A.indicator fun _ => (1 : ℝ)) -
      R.featureLoss (A.indicator fun _ => (1 : ℝ)) n x := by
    rw [← h1]
    exact integral_nonneg fun ω => sq_nonneg _
  have h3 : featureVariance (R.opinion n x) (A.indicator fun _ => (1 : ℝ)) ≤
      (R.opinion n x).real A := by
    have h4 (y : E) : ‖A.indicator (fun _ => (1 : ℝ)) y‖ ^ 2 =
        A.indicator (fun _ => (1 : ℝ)) y := by
      by_cases hy : y ∈ A <;> simp [hy]
    rw [featureVariance, integral_congr_ae (ae_of_all _ h4), integral_indicator_eq_real hA]
    exact sub_le_self _ (sq_nonneg _)
  have h5 : (n : ℝ) / (a + n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h6 : 0 ≤ (n : ℝ) / (a + n + 1) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h3 h6
  have h8 := mul_le_of_le_one_left (measureReal_nonneg (μ := R.opinion n x) (s := A)) h5
  linarith

theorem integrable_sq_real_sub (n : ℕ) (x : Fin n → E) (hA : MeasurableSet A) :
    Integrable (fun ω => n * ((R.limitLaw ha n x ω).real A -
      (initialMeasure (Fin n → E) E ω).real A) ^ 2) (R.jointLaw ha n x) := by
  have h1 : Measurable fun ω => (R.limitLaw ha n x ω).real A -
      (initialMeasure (Fin n → E) E ω).real A :=
    ((R.limitLaw ha n x).measurable_coe hA).ennreal_toReal.sub
      ((initialMeasure (Fin n → E) E).measurable_coe hA).ennreal_toReal
  refine Integrable.const_mul (Integrable.of_bound (h1.pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)) _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (UniformLoss.abs_real_sub_real_le_one _ _ A)

include ha in
 
theorem featureLoss_indicator_le_of_subset (n : ℕ) (x : Fin n → E) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : A ⊆ B) :
    R.featureLoss (A.indicator fun _ => (1 : ℝ)) n x ≤
        2 * R.featureLoss (B.indicator fun _ => (1 : ℝ)) n x +
          2 * ((R.opinion n x).real B - (R.opinion n x).real A) ∧
      R.featureLoss (B.indicator fun _ => (1 : ℝ)) n x ≤
        2 * R.featureLoss (A.indicator fun _ => (1 : ℝ)) n x +
          2 * ((R.opinion n x).real B - (R.opinion n x).real A) := by
  have hD : MeasurableSet (B \ A) := hB.diff hA
  have h1 (P : Measure E) [IsProbabilityMeasure P] : P.real (B \ A) = P.real B - P.real A :=
    measureReal_sdiff h hA
  have h2 := R.featureLoss_indicator_le ha n x hD
  have hiA := R.integrable_sq_real_sub ha n x hA
  have hiB := R.integrable_sq_real_sub ha n x hB
  have hiD := R.integrable_sq_real_sub ha n x hD
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [h1] at h2
  rw [R.featureLoss_indicator ha n x hA, R.featureLoss_indicator ha n x hB]
  rw [R.featureLoss_indicator ha n x hD] at h2
  constructor
  · have h3 := integral_le_two_mul_add hiA hiB hiD fun ω => by
      rw [h1, h1]
      nlinarith [mul_nonneg hn (sq_nonneg (((R.limitLaw ha n x ω).real B -
        (initialMeasure (Fin n → E) E ω).real B) + ((R.limitLaw ha n x ω).real B -
          (R.limitLaw ha n x ω).real A - ((initialMeasure (Fin n → E) E ω).real B -
            (initialMeasure (Fin n → E) E ω).real A))))]
    linarith
  · have h3 := integral_le_two_mul_add hiB hiA hiD fun ω => by
      rw [h1, h1]
      nlinarith [mul_nonneg hn (sq_nonneg (((R.limitLaw ha n x ω).real A -
        (initialMeasure (Fin n → E) E ω).real A) - ((R.limitLaw ha n x ω).real B -
          (R.limitLaw ha n x ω).real A - ((initialMeasure (Fin n → E) E ω).real B -
            (initialMeasure (Fin n → E) E ω).real A))))]
    linarith

include ha in
 
theorem featureLoss_threshold_le_add (n : ℕ) (x : Fin n → E) (hf : Measurable f) (t u : ℝ) :
    R.featureLoss (thresholdFeature f t) n x ≤ 2 * R.featureLoss (thresholdFeature f u) n x +
      2 * |(R.opinion n x).real {y | f y ≤ t} - (R.opinion n x).real {y | f y ≤ u}| := by
  have hA (v : ℝ) : MeasurableSet {y | f y ≤ v} := measurableSet_le hf measurable_const
  rcases le_total t u with h | h
  · have h1 : {y | f y ≤ t} ⊆ {y | f y ≤ u} := fun y (hy : f y ≤ t) => hy.trans h
    refine (R.featureLoss_indicator_le_of_subset ha n x (hA t) (hA u) h1).1.trans ?_
    rw [abs_sub_comm]
    linarith [le_abs_self ((R.opinion n x).real {y | f y ≤ u} -
      (R.opinion n x).real {y | f y ≤ t}), show R.featureLoss (thresholdFeature f u) n x =
        R.featureLoss ({y | f y ≤ u}.indicator fun _ => (1 : ℝ)) n x from rfl]
  · have h1 : {y | f y ≤ u} ⊆ {y | f y ≤ t} := fun y (hy : f y ≤ u) => hy.trans h
    refine (R.featureLoss_indicator_le_of_subset ha n x (hA u) (hA t) h1).2.trans ?_
    linarith [le_abs_self ((R.opinion n x).real {y | f y ≤ t} -
      (R.opinion n x).real {y | f y ≤ u}), show R.featureLoss (thresholdFeature f u) n x =
        R.featureLoss ({y | f y ≤ u}.indicator fun _ => (1 : ℝ)) n x from rfl]

end CovarianceLoss.GaussianInterval.HarmonicRule
