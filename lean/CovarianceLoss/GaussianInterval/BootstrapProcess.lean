import CovarianceLoss.GaussianInterval.BayesianBootstrap
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.UrnLimit












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

section Atoms

variable {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E)

 
noncomputable def weightedAtoms (w : Fin n → ℝ) : Measure E :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

theorem measurable_weightedAtoms : Measurable (weightedAtoms x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [weightedAtoms, sum_apply, smul_apply, smul_eq_mul]
  fun_prop

variable {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
include hw

theorem weightedAtoms_univ : weightedAtoms x w univ = ENNReal.ofReal (∑ i, w i) := by
  simp only [weightedAtoms, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ => hw i).symm

 
theorem weightedAtoms_real_cell {J : Type*} [DecidableEq J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c) (j : J) :
    (weightedAtoms x w).real (c ⁻¹' {j}) =
      ∑ i ∈ Finset.univ.filter (fun i => c (x i) = j), w i := by
  have h (i : Fin n) : ENNReal.ofReal (w i) * Measure.dirac (x i) (c ⁻¹' {j}) =
      if c (x i) = j then ENNReal.ofReal (w i) else 0 := by
    rw [Measure.dirac_apply' _ (hc (measurableSet_singleton j))]
    by_cases hi : c (x i) = j
    · rw [ite_eq_left hi, indicator_of_mem (show x i ∈ c ⁻¹' {j} from hi), Pi.one_apply, mul_one]
    · rw [ite_eq_right hi, indicator_of_notMem (show x i ∉ c ⁻¹' {j} from hi), mul_zero]
  rw [Measure.real]
  simp only [weightedAtoms, sum_apply, smul_apply, smul_eq_mul, h]
  rw [← Finset.sum_filter, ENNReal.toReal_sum fun i _ => ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (hw i)

theorem integral_weightedAtoms {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ) :
    ∫ y, Φ y ∂(weightedAtoms x w) = ∑ i, w i • Φ (x i) := by
  have h (i : Fin n) : Integrable Φ (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
    (integrable_dirac' hΦ eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [weightedAtoms, integral_finsetSum_measure fun i _ => h i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hΦ, ENNReal.toReal_ofReal (hw i)]

end Atoms

 
noncomputable def empiricalLaw {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) :
    Measure E :=
  weightedAtoms x fun _ => (n : ℝ)⁻¹

theorem nat_mul_inv_self (n : ℕ) [NeZero n] : (n : ℝ) * (n : ℝ)⁻¹ = 1 :=
  mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n))

instance isProbabilityMeasure_empiricalLaw {E : Type*} [MeasurableSpace E] {n : ℕ} [NeZero n]
    (x : Fin n → E) : IsProbabilityMeasure (empiricalLaw x) := ⟨by
  rw [empiricalLaw, weightedAtoms_univ x fun _ => by positivity, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nat_mul_inv_self, ENNReal.ofReal_one]⟩

 
theorem map_gammaNormalized_unitExponentials (n : ℕ) :
    (unitExponentials n).map gammaNormalized = gammaNormalizedLaw fun _ : Fin n => 1 := by
  have h : gammaMeasure0 1 1 = expMeasure 1 := ite_eq_right one_ne_zero
  rw [gammaNormalizedLaw, gammaVectorMeasure, h, unitExponentials]

section Bootstrap

variable {E : Type*} [MeasurableSpace E] [Nonempty E] {n : ℕ} (x : Fin n → E)

open scoped Classical in
 
noncomputable def bootstrapMeasure (w : Fin n → ℝ) : ProbabilityMeasure E :=
  ⟨if weightedAtoms x w univ = 1 then weightedAtoms x w
    else Measure.dirac (Classical.arbitrary E), by
    split
    · exact ⟨by assumption⟩
    · infer_instance⟩

theorem measurable_bootstrapMeasure : Measurable (bootstrapMeasure x) := by
  classical
  have hm := (Measure.measurable_coe MeasurableSet.univ).comp (measurable_weightedAtoms x)
  exact (Measurable.ite (measurableSet_eq_fun hm measurable_const) (measurable_weightedAtoms x)
    measurable_const).subtype_mk

theorem bootstrapMeasure_eq {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    (bootstrapMeasure x w : Measure E) = weightedAtoms x w := by
  change (if weightedAtoms x w univ = 1 then weightedAtoms x w
    else Measure.dirac (Classical.arbitrary E)) = _
  exact ite_eq_left (by rw [weightedAtoms_univ x hw, h1, ENNReal.ofReal_one])

variable [NeZero n]

theorem sum_one_pos (n : ℕ) [NeZero n] : 0 < ∑ _i : Fin n, (1 : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_pos.2 (NeZero.pos n)

 
theorem ae_bootstrapMeasure_eq : ∀ᵐ w ∂(gammaNormalizedLaw fun _ : Fin n => 1),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (bootstrapMeasure x w : Measure E) = weightedAtoms x w := by
  filter_upwards [ae_nonneg_gammaNormalizedLaw fun _ : Fin n => zero_le_one,
    ae_sum_gammaNormalizedLaw (fun _ : Fin n => zero_le_one) (sum_one_pos n)] with w h0 h1
  exact ⟨h0, h1, bootstrapMeasure_eq x h0 h1⟩

variable [StandardBorelSpace E]



theorem map_bootstrapMeasure :
    (gammaNormalizedLaw fun _ : Fin n => 1).map (bootstrapMeasure x) =
      stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x) := by
  have := isProbabilityMeasure_gammaNormalizedLaw fun _ : Fin n => zero_le_one (α := ℝ)
  refine law_eq_of_partitions fun I c hc => ?_
  classical
  have h1 : cellVector c ∘ bootstrapMeasure x =ᵐ[gammaNormalizedLaw fun _ : Fin n => 1]
      fun w j => ∑ i ∈ Finset.univ.filter (fun i => (c ∘ x) i = j), w i := by
    filter_upwards [ae_bootstrapMeasure_eq x] with w hw
    funext j
    rw [Function.comp_apply, cellVector, cell, hw.2.2, weightedAtoms_real_cell x hw.1 hc]
    rfl
  rw [Measure.map_map (measurable_cellVector hc) (measurable_bootstrapMeasure x),
    Measure.map_congr h1, gammaNormalizedLaw_merge (fun _ => zero_le_one) (sum_one_pos n),
    map_cellVector_stickLaw _ _ hc]
  refine congrArg gammaNormalizedLaw (funext fun j => ?_)
  rw [empiricalLaw, weightedAtoms_real_cell x (fun _ => by positivity) hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (nat_mul_inv_self n).symm

 
theorem map_bootstrapMeasure_unitExponentials :
    (unitExponentials n).map (fun e => bootstrapMeasure x (gammaNormalized e)) =
      stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x) := by
  rw [← map_bootstrapMeasure x, ← map_gammaNormalized_unitExponentials,
    Measure.map_map (measurable_bootstrapMeasure x) measurable_gammaNormalized]
  rfl

end Bootstrap

end CovarianceLoss.GaussianInterval
