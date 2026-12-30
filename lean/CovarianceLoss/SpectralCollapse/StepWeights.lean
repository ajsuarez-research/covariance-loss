import CovarianceLoss.FeatureCovariance
import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.Intervention.PolicyRule











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

section Mix

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {q : Measure E} {c : ℝ} {Φ : E → H}

 
noncomputable def mixDirac (c : ℝ) (q : Measure E) (y : E) : Measure E :=
  ENNReal.ofReal (1 - c) • q + ENNReal.ofReal c • Measure.dirac y

theorem isProbabilityMeasure_mixDirac [IsProbabilityMeasure q] (h0 : 0 ≤ c) (h1 : c ≤ 1) (y : E) :
    IsProbabilityMeasure (mixDirac c q y) := by
  refine ⟨?_⟩
  rw [mixDirac, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, Intervention.ofReal_one_sub_add h0 h1]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem integrable_mixDirac (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ q) (y : E) :
    Integrable Φ (mixDirac c q y) :=
  (hi.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac' hΦ (by simp)).smul_measure ENNReal.ofReal_ne_top)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem memLp_mixDirac (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) (y : E) :
    MemLp Φ 2 (mixDirac c q y) :=
  (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2
    (integrable_mixDirac (hΦ.norm.pow 2) hi.norm.integrable_sq y)

 
theorem integral_mixDirac (h0 : 0 ≤ c) (h1 : c ≤ 1) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ q) (y : E) :
    ∫ z, Φ z ∂(mixDirac c q y) = (1 - c) • ∫ z, Φ z ∂q + c • Φ y := by
  rw [mixDirac, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac' hΦ (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hΦ,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]

 
theorem featureVariance_mixDirac (h0 : 0 ≤ c) (h1 : c ≤ 1) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) [IsFiniteMeasure q] (y : E) :
    featureVariance (mixDirac c q y) Φ =
      (1 - c) * featureVariance q Φ + c * (1 - c) * ‖Φ y - ∫ z, Φ z ∂q‖ ^ 2 := by
  have h2 := integral_mixDirac h0 h1 (hΦ.norm.pow 2) hi.norm.integrable_sq y
  simp only [Pi.pow_apply, smul_eq_mul] at h2
  rw [featureVariance, featureVariance, h2, integral_mixDirac h0 h1 hΦ (hi.integrable one_le_two),
    norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (Φ y)]
  ring

variable [IsProbabilityMeasure q]



theorem integral_featureVariance_mixDirac (h0 : 0 ≤ c) (h1 : c ≤ 1) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) :
    ∫ y, featureVariance (mixDirac c q y) Φ ∂q = (1 - c ^ 2) * featureVariance q Φ := by
  have h2 : Integrable (fun y => ‖Φ y - ∫ z, Φ z ∂q‖ ^ 2) q :=
    (hi.sub (memLp_const _)).norm.integrable_sq
  simp_rw [featureVariance_mixDirac h0 h1 hΦ hi]
  rw [integral_add (integrable_const _) (h2.const_mul _), integral_const, integral_const_mul,
    ← featureVariance_eq hi, probReal_univ, one_smul]
  ring

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem integral_featureCovariance_mixDirac (h0 : 0 ≤ c) (h1 : c ≤ 1) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) (u v : H) :
    ∫ y, ⟪featureCovariance (mixDirac c q y) Φ u, v⟫ ∂q =
      (1 - c ^ 2) * ⟪featureCovariance q Φ u, v⟫ := by
  have hs (z : H) : StronglyMeasurable fun x => ⟪z, Φ x⟫ := stronglyMeasurable_const.inner hΦ
  have hf (z : H) : MemLp (fun x => ⟪z, Φ x⟫) 2 q := hi.const_inner (𝕜 := ℝ) z
  have hd (z : H) (y : E) : ⟪featureCovariance (mixDirac c q y) Φ z, z⟫ =
      featureVariance (mixDirac c q y) fun x => ⟪z, Φ x⟫ := by
    have := isProbabilityMeasure_mixDirac (q := q) h0 h1 y
    exact featureCovariance_diagonal (memLp_mixDirac hΦ hi y) z
  have hint (z : H) :
      Integrable (fun y => featureVariance (mixDirac c q y) fun x => ⟪z, Φ x⟫) q := by
    simp_rw [featureVariance_mixDirac h0 h1 (hs z) (hf z)]
    exact (integrable_const _).add
      (((hf z).sub (memLp_const _)).norm.integrable_sq.const_mul _)
  have he (y : E) : ⟪featureCovariance (mixDirac c q y) Φ u, v⟫ =
      (featureVariance (mixDirac c q y) (fun x => ⟪u + v, Φ x⟫) -
        featureVariance (mixDirac c q y) (fun x => ⟪u, Φ x⟫) -
        featureVariance (mixDirac c q y) (fun x => ⟪v, Φ x⟫)) / 2 := by
    rw [real_polarize _ (featureCovariance_positive _ Φ) u v, hd, hd, hd]
  simp_rw [he]
  have h2 : Integrable (fun y => featureVariance (mixDirac c q y) (fun x => ⟪u + v, Φ x⟫) -
      featureVariance (mixDirac c q y) (fun x => ⟪u, Φ x⟫)) q := (hint _).sub (hint _)
  rw [integral_div, integral_sub h2 (hint _), integral_sub (hint _) (hint _),
    integral_featureVariance_mixDirac h0 h1 (hs _) (hf _),
    integral_featureVariance_mixDirac h0 h1 (hs _) (hf _),
    integral_featureVariance_mixDirac h0 h1 (hs _) (hf _),
    real_polarize _ (featureCovariance_positive q Φ) u v, featureCovariance_diagonal hi,
    featureCovariance_diagonal hi, featureCovariance_diagonal hi]
  ring

end Mix

 
structure StepWeights where
   
  toFun : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ toFun i
  le_one : ∀ i, toFun i ≤ 1

namespace StepWeights

instance : CoeFun StepWeights fun _ => ℕ → ℝ := ⟨StepWeights.toFun⟩

 
noncomputable def ofRefresh {a : ℝ} (ha : 0 ≤ a) (u : ℕ → ℝ) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) : StepWeights where
  toFun i := (1 - u i) / (a + i + 1)
  nonneg i := div_nonneg (sub_nonneg.2 (h1 i)) (by positivity)
  le_one i := by
    rw [div_le_one (by positivity)]
    linarith [h0 i, Nat.cast_nonneg (α := ℝ) i]

theorem ofRefresh_apply {a : ℝ} (ha : 0 ≤ a) (u : ℕ → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (i : ℕ) : ofRefresh ha u h0 h1 i = (1 - u i) / (a + i + 1) :=
  rfl

theorem sq_mem (w : StepWeights) (i : ℕ) : 0 ≤ 1 - w i ^ 2 ∧ 1 - w i ^ 2 ≤ 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ (w.nonneg i) (w.le_one i)), sub_le_self _ (sq_nonneg _)⟩



theorem sum_sq_mul_prod (w : StepWeights) (n K : ℕ) :
    ∑ k ∈ range K, w (n + k) ^ 2 * ∏ j ∈ range k, (1 - w (n + j) ^ 2) =
      1 - ∏ j ∈ range K, (1 - w (n + j) ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, prod_range_succ]
    ring



theorem multipliable (w : StepWeights) (n : ℕ) : Multipliable fun k => 1 - w (n + k) ^ 2 := by
  refine ⟨_, tendsto_atTop_ciInf (fun s t hst => ?_) ⟨0, ?_⟩⟩
  · exact prod_le_prod_of_subset_of_le_one₀ hst (fun i _ => (w.sq_mem _).1)
      fun i _ _ => (w.sq_mem _).2
  · rintro _ ⟨s, rfl⟩
    exact prod_nonneg fun i _ => (w.sq_mem _).1



noncomputable def tailFactor (w : StepWeights) (n : ℕ) : ℝ := 1 - ∏' k, (1 - w (n + k) ^ 2)

theorem tendsto_prod (w : StepWeights) (n : ℕ) :
    Tendsto (fun K => ∏ j ∈ range K, (1 - w (n + j) ^ 2)) atTop (𝓝 (1 - w.tailFactor n)) := by
  rw [tailFactor, sub_sub_cancel]
  exact (w.multipliable n).hasProd.tendsto_prod_nat

universe u

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)

 
noncomputable def opinion : ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ Q₀
  | n + 1 => Intervention.blend (fun _ => w n) measurable_const
      ((opinion n).comap (fun x => (Fin.init x : Fin n → E)) (Intervention.Policy.measurable_init n))
      (Kernel.deterministic (fun x => x (Fin.last n)) (measurable_pi_apply _))

theorem opinion_zero (x : Fin 0 → E) : w.opinion Q₀ 0 x = Q₀ := rfl

theorem opinion_snoc (n : ℕ) (x : Fin n → E) (y : E) :
    w.opinion Q₀ (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      mixDirac (w n) (w.opinion Q₀ n x) y := by
  rw [opinion, Intervention.blend_apply, Kernel.comap_apply, Kernel.deterministic_apply,
    Fin.init_snoc, Fin.snoc_last, mixDirac]

instance markov_opinion [IsProbabilityMeasure Q₀] : ∀ n, IsMarkovKernel (w.opinion Q₀ n)
  | 0 => by
    rw [opinion]
    infer_instance
  | n + 1 => by
    have := markov_opinion n
    rw [opinion]
    exact Intervention.isMarkovKernel_blend _ (fun _ => w.nonneg n) (fun _ => w.le_one n) _ _



theorem opinion_ofRefresh [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 ≤ a) (u : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) (n : ℕ) :
    ((Intervention.Policy.mix (Intervention.Weights.const u h0 h1)
      Intervention.Policy.refresh).rule Q₀ ha).opinion n = (ofRefresh ha u h0 h1).opinion Q₀ n := by
  set R := (Intervention.Policy.mix (Intervention.Weights.const u h0 h1)
    Intervention.Policy.refresh).rule Q₀ ha with hR
  induction n with
  | zero => rfl
  | succ n ih =>
    ext1 x
    have hx : x = Fin.snoc (α := fun _ => E) (Fin.init x : Fin n → E) (x (Fin.last n)) :=
      (Fin.snoc_init_self (α := fun _ => E) x).symm
    have hs : R.smoothing n ((Fin.init x : Fin n → E), x (Fin.last n)) =
        ENNReal.ofReal (1 - u n) • Measure.dirac (x (Fin.last n)) +
          ENNReal.ofReal (u n) • R.opinion n (Fin.init x : Fin n → E) :=
      (Intervention.Policy.mixture (Intervention.Weights.const u h0 h1)
        Intervention.Policy.refresh Q₀ ha).smoothing_eq n _ _
    have hg : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
    have hg1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
    have h2 : ENNReal.ofReal (1 - (a + n + 1)⁻¹) + ENNReal.ofReal (a + n + 1)⁻¹ *
        ENNReal.ofReal (u n) = ENNReal.ofReal (1 - (1 - u n) / (a + n + 1)) := by
      rw [← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add (sub_nonneg.2 hg1)
        (mul_nonneg hg (h0 n))]
      congr 1
      ring
    have h3 : ENNReal.ofReal (a + n + 1)⁻¹ * ENNReal.ofReal (1 - u n) =
        ENNReal.ofReal ((1 - u n) / (a + n + 1)) := by
      rw [← ENNReal.ofReal_mul hg]
      congr 1
      ring
    rw [hx, R.update, opinion_snoc, hs, ← ih, mixDirac, ofRefresh_apply, smul_add, smul_smul,
      smul_smul, h3, add_left_comm, ← add_smul, h2, add_comm]

end StepWeights

end CovarianceLoss.SpectralCollapse
