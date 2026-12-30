import CovarianceLoss.FixedKernel.Exchangeability
import CovarianceLoss.RefiningStrategies.OneStep


















namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Intervention CovarianceLoss.FixedKernel
open scoped ENNReal Topology

universe u

section Repeat

 
def repeatEvent (E : Type*) (n : ℕ) : Set (ℕ → E) :=
  {ω | ω n ∈ Set.range (samplePrefix n ω)}

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]

theorem measurableSet_repeat_pair (n : ℕ) :
    MeasurableSet {p : (Fin n → E) × E | p.2 ∈ Set.range p.1} := by
  have h : {p : (Fin n → E) × E | p.2 ∈ Set.range p.1} = ⋃ i, {p | p.1 i = p.2} := by
    ext p
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_snd

theorem measurableSet_repeatEvent (n : ℕ) : MeasurableSet (repeatEvent E n) :=
  (measurable_samplePrefix n).prodMk (measurable_pi_apply n) (measurableSet_repeat_pair n)

variable {P P' : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E}



theorem measure_repeatEvent [SFinite P] {n : ℕ} [IsSFiniteKernel (Q n)]
    (h : HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) :
    P (repeatEvent E n) =
      ∫⁻ ω, Q n (samplePrefix n ω) (Set.range (samplePrefix n ω)) ∂P := by
  have hf : Measurable (Function.uncurry fun (x : Fin n → E) (y : E) =>
      (Set.range x).indicator (1 : E → ℝ≥0∞) y) :=
    measurable_one.indicator (measurableSet_repeat_pair (E := E) n)
  have h1 := lintegral_next h hf
  simp only [lintegral_indicator_one (Set.finite_range _).measurableSet] at h1
  rw [← h1, ← lintegral_indicator_one (measurableSet_repeatEvent n)]
  rfl

 
theorem mutuallySingular_of_repeatEvent (h : ∀ n, P (repeatEvent E n) = 0)
    (h' : ⨅ n, P' (repeatEvent E n)ᶜ = 0) : P ⟂ₘ P' := by
  refine ⟨⋃ n, repeatEvent E n, .iUnion fun n => measurableSet_repeatEvent n,
    measure_iUnion_null h, le_antisymm ?_ zero_le⟩
  rw [← h']
  exact le_iInf fun n => measure_mono (Set.compl_subset_compl.2 (Set.subset_iUnion _ n))

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀] [NullSingletonClass Q₀]

omit [IsProbabilityMeasure Q₀] in


theorem measure_repeatEvent_eq_zero [SFinite P] [∀ n, IsSFiniteKernel (Q n)]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hQ : ∀ n x, Q n x ≪ Q₀) (n : ℕ) : P (repeatEvent E n) = 0 := by
  rw [measure_repeatEvent (h n)]
  simp only [hQ n _ ((Set.finite_range _).measure_zero Q₀), lintegral_zero]

variable [Nonempty E] {a : ℝ}



theorem polya_repeatEvent (ha : 0 < a) (n : ℕ) :
    (polyaRule Q₀ ha).workingLaw (repeatEvent E n) = ENNReal.ofReal (n / (a + n)) := by
  have hQ := (polyaRule Q₀ ha).markov_opinion n
  rw [measure_repeatEvent ((polyaRule Q₀ ha).workingLaw_predicts n)]
  have h1 (x : Fin n → E) : (polyaRule Q₀ ha).opinion n x (Set.range x) =
      ENNReal.ofReal (n / (a + n)) := by
    rw [← polya_real_range (Q₀ := Q₀) ha n x, ofReal_measureReal]
  simp only [h1, lintegral_const, measure_univ, mul_one]



theorem mutuallySingular_polya [SFinite P] [∀ n, IsSFiniteKernel (Q n)] (ha : 0 < a)
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hQ : ∀ n x, Q n x ≪ Q₀) : P ⟂ₘ (polyaRule Q₀ ha).workingLaw := by
  refine mutuallySingular_of_repeatEvent (measure_repeatEvent_eq_zero h hQ) ?_
  have h1 (n : ℕ) : (polyaRule Q₀ ha).workingLaw (repeatEvent E n)ᶜ =
      ENNReal.ofReal (1 - n / (a + n)) := by
    rw [prob_compl_eq_one_sub (measurableSet_repeatEvent n), polya_repeatEvent ha,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - n / (a + n))) atTop (𝓝 0) := by
    have h3 := (tendsto_natCast_div_add_atTop a).const_sub 1
    rw [sub_self] at h3
    have h4 := (ENNReal.continuous_ofReal.tendsto _).comp h3
    rw [ENNReal.ofReal_zero] at h4
    exact h4.congr fun n => by rw [Function.comp_apply, add_comm a]
  refine le_antisymm (ge_of_tendsto' h2 fun n => ?_) zero_le
  rw [← h1]
  exact iInf_le _ n

variable {J : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
  (𝒜 : RefiningPartition Q₀ J)




theorem mutuallySingular_rule_polya (ha : 0 < a) :
    (𝒜.rule ha).workingLaw ⟂ₘ (polyaRule Q₀ ha).workingLaw := by
  have hQ := (𝒜.rule ha).markov_opinion
  exact mutuallySingular_polya ha (𝒜.rule ha).workingLaw_predicts
    fun n x => rule_absolutelyContinuous 𝒜 ha n x

end Repeat





theorem theorem4 {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [StandardBorelSpace E] [Nonempty E] {J : Type*} [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
    (𝒜 : RefiningPartition Q₀ J) {a : ℝ} (ha : 0 < a) (hU : Tendsto (mesh 𝒜) atTop (𝓝 0)) :
    (∀ ω : ℕ → E, Tendsto (fun n => boundedLipschitz ((𝒜.rule ha).opinion n (samplePrefix n ω))
      ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) atTop (𝓝 0)) ∧
    ((∀ z, Q₀ {z} = 0) → (𝒜.rule ha).workingLaw ⟂ₘ (polyaRule Q₀ ha).workingLaw) := by
  refine ⟨tendsto_boundedLipschitz_samplePrefix 𝒜 ha hU, fun h => ?_⟩
  have : NullSingletonClass Q₀ := ⟨h⟩
  exact mutuallySingular_rule_polya 𝒜 ha

end CovarianceLoss.RefiningStrategies
