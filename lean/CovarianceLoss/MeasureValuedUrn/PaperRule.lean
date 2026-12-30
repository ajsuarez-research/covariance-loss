import CovarianceLoss.FixedKernel.EmpiricalError
import CovarianceLoss.FixedKernel.Exchangeability
import CovarianceLoss.FixedKernel.IndependentDraws
import CovarianceLoss.MeasureValuedUrn.Printed











namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open CovarianceLoss.FixedKernel
open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {K : Kernel E E} [IsMarkovKernel K]

theorem isCanonical_of_isMarkovKernel (K : Kernel E E) [IsMarkovKernel K] : IsCanonical K :=
  fun _ => Or.inr measure_univ

 
theorem zeroSet_eq_empty (K : Kernel E E) [IsMarkovKernel K] : zeroSet K = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx =>
    one_ne_zero ((measure_univ (μ := K x)).symm.trans hx)

theorem urnMass_eq (a : ℝ) (K : Kernel E E) [IsMarkovKernel K] {n : ℕ} (x : Fin n → E) :
    urnMass a K x = a + n := by
  simp only [urnMass, probReal_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

 
theorem urnKernel_eq_cellOpinion (ha : 0 < a) (q : Measure E) (n : ℕ) :
    urnKernel a q K n = cellOpinion q K a n := by
  ext x : 1
  have hn : (0 : ℝ) < a + n := by positivity
  rw [urnKernel_apply, urnLaw, cellOpinion_apply, urnMass_eq, smul_add, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), Finset.smul_sum, inv_mul_eq_div]

 
theorem isMeasureValuedUrn_iff_isUrnLaw (ha : 0 < a) {q : Measure E} {P : Measure (ℕ → E)} :
    IsMeasureValuedUrn P (fun n ω => ω n) a q K ↔ IsUrnLaw q K a P := by
  refine forall_congr' fun n => ?_
  rw [urnKernel_eq_cellOpinion ha]
  exact Iff.rfl

variable [StandardBorelSpace E] [Nonempty E] {R : HarmonicRule E a} {A : Set E}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem opinionMean_indicator (h : UsesKernel R K) (ha : 0 < a) (hA : MeasurableSet A) (n : ℕ)
    (ω : ℕ → E) : opinionMean R (A.indicator fun _ => (1 : ℝ)) n ω =
      predictive a (R.opinion 0 Fin.elim0) K (fun n ω => ω n) A n ω := by
  change ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(R.opinion n (samplePrefix n ω)) = _
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, h.opinion_eq ha, predictive,
    ← urnKernel_apply, urnKernel_eq_cellOpinion ha]
  rfl

 
theorem isMeasureValuedUrn_workingLaw (h : UsesKernel R K) (ha : 0 < a) :
    IsMeasureValuedUrn R.workingLaw (fun n ω => ω n) a (R.opinion 0 Fin.elim0) K := by
  refine (isMeasureValuedUrn_iff (isCanonical_of_isMarkovKernel K).isFiniteMeasure ha
    fun n => measurable_pi_apply n).2 fun n A hA => ?_
  have h1 := condExp_next R (f := A.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hA)
    (abs_indicator_one_le A) n
  refine h1.trans (ae_of_all _ fun ω => ?_)
  exact (opinionMean_indicator h ha hA n ω).trans
    (predictive_eq (X := fun n (ω : ℕ → E) => ω n) (ν := R.opinion 0 Fin.elim0)
      (isCanonical_of_isMarkovKernel K).isFiniteMeasure ha A n ω)

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem isDirectedBy_occupation (h : UsesKernel R K) (ha : 0 < a) :
    IsDirectedBy R.workingLaw (fun n ω => ω n) R.occupation :=
  ⟨R.measurable_occupation, h.hasCondDistrib_drawSequence ha⟩

omit [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  [IsMarkovKernel K] in
 
theorem cellMean_indicator (K : Kernel E E) (hA : MeasurableSet A) (x : E) :
    cellMean K (A.indicator fun _ => (1 : ℝ)) x = (K x).real A := by
  rw [cellMean, integral_indicator_const _ hA, smul_eq_mul, mul_one]

omit [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
 
theorem variance_indicator_one (P : Measure E) [IsProbabilityMeasure P] (hA : MeasurableSet A) :
    Var[A.indicator fun _ => (1 : ℝ); P] = P.real A * (1 - P.real A) := by
  have h1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 P :=
    MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (ae_of_all _ (abs_indicator_one_le A))
  have h2 : (A.indicator fun _ => (1 : ℝ)) ^ 2 = A.indicator fun _ => (1 : ℝ) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [variance_eq_sub h1, h2, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  ring



theorem ae_variances (h : UsesKernel R K) (ha : 0 < a) (hA : MeasurableSet A) :
    ∀ᵐ ω ∂R.workingLaw, limitVariance (R.opinion 0 Fin.elim0) K A (R.occupation ω) =
        Var[cellMean K (A.indicator fun _ => (1 : ℝ)); (R.occupation ω : Measure E)] ∧
      averageVariance (R.opinion 0 Fin.elim0) K A (R.occupation ω) =
        errorVariance R K (A.indicator fun _ => (1 : ℝ)) ω := by
  have h1 : (R.opinion 0 Fin.elim0) (zeroSet K) = 0 := by rw [zeroSet_eq_empty, measure_empty]
  filter_upwards [(isMeasureValuedUrn_workingLaw h ha).ae_limitVariance_eq_variance
    (isCanonical_of_isMarkovKernel K) ha (fun n => measurable_pi_apply n)
      (isDirectedBy_occupation h ha) h1 hA] with ω hω
  have h2 : cellMean K (A.indicator fun _ => (1 : ℝ)) = fun x => (K x).real A :=
    funext (cellMean_indicator K hA)
  refine ⟨by rw [hω, h2], ?_⟩
  rw [averageVariance, hω, errorVariance, variance_indicator_one _ hA, h2]




theorem limits_indicator (h : UsesKernel R K) (ha : 0 < a) (hA : MeasurableSet A) :
    ConvergesConditionally R.workingLaw (fun n => prefixFiltration E n)
      (fun n ω => √(n : ℝ) * (opinionMean R (A.indicator fun _ => (1 : ℝ)) n ω -
        ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(R.occupation ω : Measure E)))
          (randomNormal 0 fun ω =>
            Var[cellMean K (A.indicator fun _ => (1 : ℝ)); (R.occupation ω : Measure E)]) ∧
    ConvergesStably R.workingLaw (empiricalError R (A.indicator fun _ => (1 : ℝ)))
      (normalKernel (measurable_errorVariance (R := R) (K := K) (measurable_const.indicator hA)
        (abs_indicator_one_le A))) := by
  have hp : 0 < (R.opinion 0 Fin.elim0).real (zeroSet K)ᶜ := by
    rw [zeroSet_eq_empty, Set.compl_empty, probReal_univ]
    exact one_pos
  obtain ⟨h1, h2, -⟩ := (isMeasureValuedUrn_workingLaw h ha).limits
    (isCanonical_of_isMarkovKernel K) ha (fun n => measurable_pi_apply n)
      (isDirectedBy_occupation h ha) hp hA
  have hv := ae_variances h ha hA
  constructor
  · intro κ hκ
    have h3 := h1 κ fun n => by
      have h4 := hκ n
      simp only [opinionMean_indicator h ha hA, integral_indicator_const _ hA, smul_eq_mul,
        mul_one] at h4
      exact h4
    filter_upwards [h3, randomNormal_congr (Z := 0) EventuallyEq.rfl
      (hv.mono fun ω hω => hω.1)] with ω h4 h5
    rw [← h5]
    exact h4
  · intro W hW φ
    have h3 := h2 W hW φ
    have h4 : ∫ ω, W ω * ∫ z, φ z ∂(normalKernel ((measurable_averageVariance
        (R.opinion 0 Fin.elim0) K hA).comp (isDirectedBy_occupation h ha).measurable) ω)
          ∂R.workingLaw = ∫ ω, W ω * ∫ z, φ z ∂(normalKernel (measurable_errorVariance (R := R)
            (K := K) (measurable_const.indicator hA) (abs_indicator_one_le A)) ω)
              ∂R.workingLaw := by
      refine integral_congr_ae ?_
      filter_upwards [hv] with ω h5
      rw [normalKernel_apply, normalKernel_apply, Function.comp_apply, h5.2]
    rw [← h4]
    refine h3.congr fun n => ?_
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [empiricalError, opinionMean_indicator h ha hA]

end CovarianceLoss.MeasureValuedUrn
