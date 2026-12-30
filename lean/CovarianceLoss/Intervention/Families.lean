import CovarianceLoss.Intervention.Coverage
import CovarianceLoss.Intervention.Hastings












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace lp InnerProductSpace

universe u

section Cooling

variable {E : Type u} [MeasurableSpace E]

 
theorem Weights.used_le_sum (w : Weights E) {v : ℕ → ℝ} (h : ∀ i x, w.toFun i x ≤ v i) (n : ℕ)
    (x : Fin n → E) : w.used n x ≤ ∑ i ∈ range n, v i := by
  rw [Weights.used, sum_range]
  exact sum_le_sum fun i _ => h i _

 
theorem tendsto_sum_div {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, v i) / n) atTop (𝓝 0) := by
  simpa only [div_eq_inv_mul] using hv.cesaro

 
theorem tendsto_cooling (C : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun i : ℕ => min 1 (C * ((i : ℝ) + 1) ^ (-β))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_rpow_neg_atTop hβ).comp h1).const_mul C
  rw [mul_zero] at h2
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h2

end Cooling

section Finite

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E] [Nonempty E]
  {a : ℝ} {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]




theorem Mixture.tendsto_coverage_of_finite (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (Φ : E → H) {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫_ℝ ∈
        equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫_ℝ) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  obtain ⟨T, hT⟩ := exists_eq_apply_pointFeature Φ
  have he : (fun y => (0 : H) + T (pointFeature y)) = Φ := funext fun y => by rw [zero_add, hT]
  have h := M.finiteOperators.tendsto_coverage (P := P) ha hm hmn stronglyMeasurable_pointFeature
    (fun y => (norm_pointFeature y).le) 0 T (ℓ := ℓ) (by rwa [he]) hα
  have he' (y : E) : (0 : H) + T (pointFeature y) = Φ y := congrFun he y
  simpa only [he'] using h

end Finite

section Tails

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [Nonempty E]
  {a : ℝ} {R : HarmonicRule E a} {M : Mixture R} {m : ℕ → ℝ} {P : Measure E}
  [IsProbabilityMeasure P] {L : ℝ}

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [Nonempty E] in
 
theorem exists_eq_indicator_compl (A : Finset E) : ∃ T : ℓ²(E, ℝ) →L[ℝ] ℝ,
    ∀ x, 1 + T (pointFeature x) = (A : Set E)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
  classical
  refine ⟨-∑ y ∈ A, innerSL ℝ (pointFeature y), fun x => ?_⟩
  simp only [neg_apply, sum_apply, innerSL_apply_apply, inner_pointFeature]
  have h (y : E) : (pointFeature x : ℓ²(E, ℝ)) y = if y = x then 1 else 0 := by
    split_ifs with hy
    · rw [hy, pointFeature, lp.single_apply_self]
    · rw [pointFeature, lp.single_apply_ne _ _ _ hy]
  simp only [h, sum_ite_eq']
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]




theorem Mixture.BoundedOperators.tendsto_coverage_tail (S : M.BoundedOperators pointFeature L)
    (ha : 0 < a) (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (A : Finset E) (h0 : 0 < P.real A) (h1 : P.real A < 1) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | P.real (A : Set E)ᶜ ∈
      equalTailed (R.terminalLaw ((A : Set E)ᶜ.indicator fun _ => (1 : ℝ)) n
        (samplePrefix n ω)) α}) atTop (𝓝 (ENNReal.ofReal (1 - α))) := by
  obtain ⟨T, hT⟩ := exists_eq_indicator_compl A
  have hA : MeasurableSet (A : Set E) := A.measurableSet
  have hmean' : ∫ y, (A : Set E)ᶜ.indicator (fun _ => (1 : ℝ)) y ∂P = P.real (A : Set E)ᶜ := by
    rw [integral_indicator_const _ hA.compl, smul_eq_mul, mul_one]
  have hmean : ∫ y, (1 + T (pointFeature y)) ∂P = P.real (A : Set E)ᶜ := by
    simp only [hT, hmean']
  have hf : StronglyMeasurable fun y : E => 1 + T (pointFeature y) := .of_discrete
  have hB (y : E) : ‖1 + T (pointFeature y)‖ ≤ 1 := by
    rw [hT]
    by_cases hy : y ∈ (A : Set E)ᶜ
    · rw [Set.indicator_of_mem hy, norm_one]
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact zero_le_one
  have hℓ : 0 < ⟪(1 : ℝ), featureCovariance P (fun y => 1 + T (pointFeature y)) 1⟫_ℝ := by
    have h2 := memLp_two_of_norm_le hf hB P
    rw [real_inner_comm, inner_featureCovariance h2]
    simp only [hmean, Real.inner_apply, mul_one]
    have h3 : ∀ y, (1 + T (pointFeature y)) * (1 + T (pointFeature y)) =
        1 + T (pointFeature y) := fun y => by
      rw [hT]
      by_cases hy : y ∈ (A : Set E)ᶜ
      · rw [Set.indicator_of_mem hy, mul_one]
      · rw [Set.indicator_of_notMem hy, mul_zero]
    simp only [h3, hmean, probReal_compl_eq_one_sub hA]
    nlinarith
  have h := S.tendsto_coverage (P := P) ha hm hmn stronglyMeasurable_pointFeature
    (fun y => (norm_pointFeature y).le) 1 T hℓ hα
  simpa only [hT, hmean', Real.inner_apply, one_mul] using h

end Tails

section Metropolis

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
  (K : ∀ n, Kernel ((Fin n → E) × E) E) [∀ n, IsMarkovKernel (K n)] (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {a : ℝ}



theorem withinBudget_hastings_of_le [Nonempty E] (ha : 0 ≤ a) {v : ℕ → ℝ}
    (hv : ∀ n x y, (K n (x, y)).real {y}ᶜ ≤ v n) :
    (hastingsMixture K Q₀ ha).WithinBudget fun n => ∑ i ∈ range n, v i := by
  refine (proposalWeights K).used_le_sum fun n x => ?_
  obtain ⟨y₀⟩ := (inferInstance : Nonempty E)
  refine ENNReal.toReal_le_of_le_ofReal (measureReal_nonneg.trans (hv n x y₀))
    (iSup_le fun y => ?_)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hv n x y)

variable {P : Measure E} [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]





theorem tendsto_coverage_hastings_of_symm [Nonempty E] (ha : 0 < a)
    (hsymm : ∀ n x y z, K n (x, y) {z} = K n (x, z) {y}) {m : ℕ → ℝ}
    (hm : (hastingsMixture K Q₀ ha.le).WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (c₀ : H) (T : ℓ²(E, ℝ) →L[ℝ] H) {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P (fun y => c₀ + T (pointFeature y)) ℓ⟫_ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, (c₀ + T (pointFeature y)) ∂P⟫_ℝ ∈
        equalTailed (((Policy.hastings K).rule Q₀ ha.le).terminalLaw
          (fun y => ⟪ℓ, c₀ + T (pointFeature y)⟫_ℝ) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) :=
  (hastingsOperators K Q₀ ha.le hsymm).tendsto_coverage ha hm hmn
    stronglyMeasurable_pointFeature (fun y => (norm_pointFeature y).le) c₀ T hℓ hα



theorem tendsto_coverage_hastings_of_finite {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype E] [Nonempty E] (K : ∀ n, Kernel ((Fin n → E) × E) E)
    [∀ n, IsMarkovKernel (K n)] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {P : Measure E}
    [IsProbabilityMeasure P] (ha : 0 < a) {m : ℕ → ℝ}
    (hm : (hastingsMixture K Q₀ ha.le).WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (Φ : E → H) {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫_ℝ ∈
        equalTailed (((Policy.hastings K).rule Q₀ ha.le).terminalLaw (fun y => ⟪ℓ, Φ y⟫_ℝ) n
          (samplePrefix n ω)) α}) atTop (𝓝 (ENNReal.ofReal (1 - α))) :=
  (hastingsMixture K Q₀ ha.le).tendsto_coverage_of_finite ha hm hmn Φ hℓ hα




theorem tendsto_coverage_hastings_tail_of_cooling [Nonempty E] (ha : 0 < a)
    (hsymm : ∀ n x y z, K n (x, y) {z} = K n (x, z) {y}) {C β : ℝ} (hβ : 0 < β)
    (hK : ∀ (i : ℕ) x y, (K i (x, y)).real {y}ᶜ ≤ min 1 (C * ((i : ℝ) + 1) ^ (-β))) (A : Finset E)
    (h0 : 0 < P.real A) (h1 : P.real A < 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | P.real (A : Set E)ᶜ ∈
      equalTailed (((Policy.hastings K).rule Q₀ ha.le).terminalLaw
        ((A : Set E)ᶜ.indicator fun _ => (1 : ℝ)) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) :=
  (hastingsOperators K Q₀ ha.le hsymm).tendsto_coverage_tail ha
    (withinBudget_hastings_of_le K Q₀ ha.le hK) (tendsto_sum_div (tendsto_cooling C hβ)) A h0 h1 hα

end Metropolis

end CovarianceLoss.Intervention
