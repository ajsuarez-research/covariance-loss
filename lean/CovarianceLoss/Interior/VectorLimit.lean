import CovarianceLoss.FeatureLaws
import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.IntegrableContinuation
import CovarianceLoss.Interior.Projections
import Mathlib.Probability.Distributions.Gaussian.Multivariate












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a B : ℝ}
  {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {Φ : E → H}



theorem map_inner_scaledFeatureLaw [CompleteSpace H] [SecondCountableTopology H] (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (t : H) (n : ℕ) (x : Fin n → E) :
    (R.scaledFeatureLaw Φ n x : Measure H).map (fun z => ⟪t, z⟫) =
      centredErrorLaw (R.terminalLaw fun y => ⟪t, Φ y⟫) n x := by
  have hf : Measurable fun y => ⟪t, Φ y⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
  have hi := integrable_of_norm_le hΦ hB (R.opinion n x)
  have hm := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hF : Measurable fun u : H => √n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [centredErrorLaw, R.integral_terminalLaw ha hf (abs_inner_le_of_norm_le hB t),
    R.terminalLaw_inner_eq ha.le hΦ hB t n x (R.tendsto_terminalFeature ha n x hΦ hi),
    Measure.map_map (by fun_prop) (by fun_prop), HarmonicRule.scaledFeatureLaw,
    Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) (hF.comp hm)]
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [real_inner_smul_right, inner_sub_right, integral_inner hi]

variable [FiniteDimensional ℝ H]





theorem exists_wassersteinTwo_feature_lt (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {ν : Measure H} [IsProbabilityMeasure ν]
    {v : H → ℝ≥0} (hv : ∀ t, ν.map (fun z => ⟪t, z⟫) = gaussianReal 0 (v t))
    (hvB : ∀ t, (v t : ℝ) ≤ (‖t‖ * B) ^ 2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : Finset H, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E,
      R.featureLoss Φ n x ≤ δ →
      (∀ t ∈ T, |Var[fun y => ⟪t, Φ y⟫; R.opinion n x] - v t| ≤ δ) →
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H) ν < ε := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  obtain ⟨T, η, hη, hT⟩ := exists_finset_wassersteinTwo_lt ν ⟨3 * B ^ 4, by positivity⟩ hε
  have hf (t : H) : Measurable fun y => ⟪t, Φ y⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
  have hκ (t : H) (n : ℕ) : IsMarkovKernel (R.terminalLaw (fun y => ⟪t, Φ y⟫) n) :=
    R.isMarkovKernel_terminalLaw (hf t) n
  have h1 (t : H) := exists_wassersteinTwo_lt ha.le (R.terminalBounds ha (hf t)
    (abs_inner_le_of_norm_le hB t)) (hvB t) hη
  choose d hd M hM using h1
  have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ ∀ t ∈ T, δ ≤ d t ∧ ‖t‖ ^ 2 * δ ≤ d t := by
    refine Eventually.and self_mem_nhdsWithin ((eventually_all_finset T).2 fun t _ => ?_)
    have h3 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h4 := h3.const_mul (‖t‖ ^ 2)
    rw [mul_zero] at h4
    exact (h3.eventually_le_const (hd t)).and (h4.eventually_le_const (hd t))
  obtain ⟨δ, hδ, hδT⟩ := h2.exists
  refine ⟨T, δ, hδ, T.sup M, fun n hn x hL hV => hT _ inferInstance
    (R.scaledFeature_fourth ha n x hΦ hB).1 fun t ht => ?_⟩
  rw [map_inner_scaledFeatureLaw ha hΦ hB, hv]
  exact hM t n ((Finset.le_sup ht).trans hn) x ((hV t ht).trans (hδT t ht).1)
    ((R.futureLoss_inner_le ha.le hΦ hB t n x).trans
      ((mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (hδT t ht).2))

variable {P : Measure E} [IsProbabilityMeasure P]





theorem vanishes_wassersteinTwo_feature (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {ν : Measure H} [IsProbabilityMeasure ν]
    (hν : ∀ t, ν.map (fun z => ⟪t, z⟫) = gaussianReal 0 Var[fun y => ⟪t, Φ y⟫; P].toNNReal)
    (hV : ∀ t, ConvergesInProbability P (fun n x => Var[fun y => ⟪t, Φ y⟫; R.opinion n x])
      Var[fun y => ⟪t, Φ y⟫; P])
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H) ν := by
  intro ε hε
  have hvar (t : H) : ((Var[fun y => ⟪t, Φ y⟫; P].toNNReal : ℝ≥0) : ℝ) =
      Var[fun y => ⟪t, Φ y⟫; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  obtain ⟨T, δ, hδ, N, hN⟩ := exists_wassersteinTwo_feature_lt R ha hΦ hB hν (fun t => by
    rw [hvar]
    exact variance_le_sq_of_abs_le (stronglyMeasurable_inner_left hΦ t).measurable
      (abs_inner_le_of_norm_le hB t)) hε
  have hδ' : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  have h1 := (hΩ _ hδ').add (tendsto_finsetSum T fun t _ => hV t _ hδ')
  rw [Finset.sum_const_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le T _)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le,
    sub_zero] at hcon
  refine absurd hω (not_le.2 (hN n hn _ ?_ fun t ht => ?_))
  · exact (le_abs_self _).trans ((ENNReal.ofReal_lt_ofReal_iff hδ).1 hcon.1).le
  · rw [hvar]
    exact ((ENNReal.ofReal_lt_ofReal_iff hδ).1 (hcon.2 t ht)).le

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : E → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem map_inner_multivariateGaussian (hi : MemLp Φ 2 P)
    (hS : ∀ i j, cov[(Φ · i), (Φ · j); P] = S i j) (t : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).map (fun z => ⟪t, z⟫) =
      gaussianReal 0 Var[fun y => ⟪t, Φ y⟫; P].toNNReal := by
  have hS' : S.PosSemidef := by
    convert posSemidef_covariance (fun i => hi.eval_piLp i) using 1
    ext i j
    exact (hS i j).symm
  have hV : Var[fun y => ⟪t, Φ y⟫; P] = t ⬝ᵥ S *ᵥ t := by
    convert variance_fun_sum_mul (fun i => hi.eval_piLp i) t using 2
    · simp [PiLp.inner_apply, mul_comm]
    · simp only [hS]
      rfl
  rw [(measurePreserving_inner_multivariateGaussian hS' t).map_eq, hV, inner_zero_right]





theorem vanishes_wassersteinTwo_euclidean (ha : 0 < a) (hΦ : Measurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hS : ∀ i j, cov[(Φ · i), (Φ · j); P] = S i j)
    (hV : ∀ t, ConvergesInProbability P (fun n x => Var[fun y => ⟪t, Φ y⟫; R.opinion n x])
      Var[fun y => ⟪t, Φ y⟫; P])
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure (EuclideanSpace ℝ ι))
        (multivariateGaussian 0 S) :=
  vanishes_wassersteinTwo_feature ha hΦ.stronglyMeasurable hB
    (map_inner_multivariateGaussian (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)) hS)
    hV hΩ

end Euclidean

end CovarianceLoss.Interior
