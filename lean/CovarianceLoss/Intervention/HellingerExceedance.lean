import CovarianceLoss.Intervention.CountableLimit
import CovarianceLoss.Intervention.CountableState
import CovarianceLoss.Intervention.ExceedanceBounds











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace lp

universe u

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E]

section Formula

variable [Fintype E]

 
theorem hellingerDist_sq_eq_sum {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : ∀ x, 0 < p.real {x}) : hellingerDist p q ^ 2 =
      2⁻¹ * ∑ x, (√(p.real {x}) - √(q.real {x})) ^ 2 := by
  have hac : q ≪ p := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have h1 : s = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => (hp x).ne' ?_
      rw [Measure.real, measure_mono_null (Set.singleton_subset_iff.2 hx) hs, ENNReal.toReal_zero]
    rw [h1, measure_empty]
  rw [hellingerDist, Real.sq_sqrt ENNReal.toReal_nonneg, sqHellinger_comm,
    sqHellinger_eq_ofReal_integral_of_ac hac, ENNReal.toReal_ofReal (by positivity),
    integral_fintype (by exact .of_finite)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h2 : (q.rnDeriv p x).toReal * p.real {x} = q.real {x} := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul, rnDeriv_mul_singleton hac]
  have h3 : √(q.real {x}) = √((q.rnDeriv p x).toReal) * √(p.real {x}) := by
    rw [← h2, Real.sqrt_mul ENNReal.toReal_nonneg]
  have h4 : √(p.real {x}) ^ 2 = p.real {x} := Real.sq_sqrt measureReal_nonneg
  rw [h3, smul_eq_mul]
  linear_combination (-(1 - √((q.rnDeriv p x).toReal)) ^ 2) * h4

 
theorem hellingerDist_sq_eq_sum_div {p q : Measure E} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : ∀ x, 0 < p.real {x}) : hellingerDist p q ^ 2 =
      2⁻¹ * ∑ x, (p.real {x} - q.real {x}) ^ 2 / (√(p.real {x}) + √(q.real {x})) ^ 2 := by
  rw [hellingerDist_sq_eq_sum hp]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : 0 < √(p.real {x}) := Real.sqrt_pos.2 (hp x)
  have h2 : 0 ≤ √(q.real {x}) := Real.sqrt_nonneg _
  have h3 : √(p.real {x}) ^ 2 = p.real {x} := Real.sq_sqrt measureReal_nonneg
  have h4 : √(q.real {x}) ^ 2 = q.real {x} := Real.sq_sqrt measureReal_nonneg
  rw [eq_div_iff (by positivity), ← mul_pow]
  congr 1
  linear_combination h3 - h4

end Formula

 
theorem norm_sq_integral_pointFeature_sub [Countable E] (q p : Measure E) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] : HasSum (fun x => (q.real {x} - p.real {x}) ^ 2)
      (‖∫ x, pointFeature x ∂q - ∫ x, pointFeature x ∂p‖ ^ 2) := by
  have h1 (r : Measure E) [IsProbabilityMeasure r] (x : E) :
      (∫ y, pointFeature y ∂r : ℓ²(E, ℝ)) x = r.real {x} := by
    rw [← inner_pointFeature, real_inner_comm, inner_integral_pointFeature]
    have h2 : (fun y => (pointFeature x : ℓ²(E, ℝ)) y) = ({x} : Set E).indicator fun _ => 1 := by
      classical
      funext y
      rw [pointFeature, lp.single_apply]
      by_cases h : y = x
      · subst h
        simp
      · simp [h]
    rw [h2, integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, mul_one]
  refine (hasSum_sq _).congr_fun fun x => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, h1, h1]



theorem hellingerDist_sq_le [Fintype E] {p q : Measure E} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {b : ℝ} (hb : 0 < b) (hp : ∀ x, b ≤ p.real {x}) :
    hellingerDist p q ^ 2 ≤
      ‖∫ x, pointFeature x ∂q - ∫ x, pointFeature x ∂p‖ ^ 2 / (2 * b) := by
  rw [hellingerDist_sq_eq_sum_div fun x => hb.trans_le (hp x),
    ← (norm_sq_integral_pointFeature_sub q p).tsum_eq, tsum_fintype, mul_comm 2 b, ← div_div,
    div_eq_inv_mul _ (2 : ℝ), sum_div]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
  have h1 : b ≤ (√(p.real {x}) + √(q.real {x})) ^ 2 := by
    have h2 : √(p.real {x}) ^ 2 = p.real {x} := Real.sq_sqrt measureReal_nonneg
    nlinarith [hp x, Real.sqrt_nonneg (p.real {x}), Real.sqrt_nonneg (q.real {x}),
      mul_nonneg (Real.sqrt_nonneg (p.real {x})) (Real.sqrt_nonneg (q.real {x}))]
  rw [← neg_sub (q.real {x}), neg_sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hb h1

 
def Mixture.BoundedOperators.mono {a : ℝ} {R : HarmonicRule E a} {M : Mixture R} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : E → H} {L L' : ℝ}
    (S : M.BoundedOperators Ψ L) (h : L ≤ L') : M.BoundedOperators Ψ L' where
  op := S.op
  norm_op_le i x := (S.norm_op_le i x).trans h
  criterion := S.criterion





theorem exists_hellinger_exceedance_bound {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
      (R : HarmonicRule E a) (M : Mixture R) (P : Measure E) [IsProbabilityMeasure P],
      M.WithinBudget m → (∀ x, b ≤ P.real {x}) →
        (∀ n : ℕ, ∫ ω, hellingerDist P (R.opinion n (samplePrefix n ω)) ^ 4
          ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C / (n + 1) ^ 2) ∧
        ∀ ε : ℝ, 0 < ε → ∫⁻ ω, exceedances
          (fun n ω => hellingerDist P (R.opinion n (samplePrefix n ω))) ε ω
            ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ENNReal.ofReal (C / ε ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_moment_bounds.{u, u} ha 1 √(1 / b) hm
  refine ⟨max (C / (4 * b ^ 2)) (2 * √(C / (4 * b ^ 2))), le_max_of_le_left (by positivity),
    fun E _ _ _ R M P _ hbud hP => ?_⟩
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty E := ⟨y₀⟩
  have hcard : (Fintype.card E : ℝ) ≤ 1 / b := by
    have h1 := sum_le_sum fun (x : E) (_ : x ∈ univ) => hP x
    have h2 : ∑ x, P.real {x} = 1 := by
      have h3 := (indicator_mass_series P MeasurableSet.univ).2
      rwa [Set.indicator_univ, tsum_fintype, probReal_univ] at h3
    rw [h2, sum_const, card_univ, nsmul_eq_mul] at h1
    rwa [le_div_iff₀ hb]
  have hS : M.BoundedOperators pointFeature √(1 / b) :=
    M.finiteOperators.mono (Real.sqrt_le_sqrt hcard)
  obtain ⟨-, h4, -⟩ := h E ℓ²(E, ℝ) R M pointFeature P hbud hS stronglyMeasurable_pointFeature
    fun y => (norm_pointFeature y).le
  have hdiv : 0 ≤ C / (4 * b ^ 2) := by positivity
  have hmeas (n : ℕ) : Measurable fun ω : ℕ → E =>
      hellingerDist P (R.opinion n (samplePrefix n ω)) := by
    have h1 : Measurable fun x : Fin n → E => hellingerDist P (R.opinion n x) := .of_discrete
    exact h1.comp (measurable_samplePrefix n)
  have hint (n : ℕ) : Integrable (fun ω : ℕ → E =>
      hellingerDist P (R.opinion n (samplePrefix n ω)) ^ 4)
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound ((hmeas n).pow_const 4).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hellingerDist_nonneg 4)]
    exact pow_le_one₀ hellingerDist_nonneg hellingerDist_le_one
  have h5 (n : ℕ) : ∫ ω, hellingerDist P (R.opinion n (samplePrefix n ω)) ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C / (4 * b ^ 2) / (n + 1) ^ 2 := by
    have h6 (ω : ℕ → E) : hellingerDist P (R.opinion n (samplePrefix n ω)) ^ 4 ≤
        (4 * b ^ 2)⁻¹ * ‖meanError R pointFeature P n ω‖ ^ 4 := by
      have h7 := pow_le_pow_left₀ (sq_nonneg _)
        (hellingerDist_sq_le (q := R.opinion n (samplePrefix n ω)) hb hP) 2
      rw [← pow_mul] at h7
      refine h7.trans_eq ?_
      rw [meanError, div_pow, ← pow_mul, mul_pow, inv_mul_eq_div]
      norm_num
    refine (integral_mono (hint n) ((integrable_norm_meanError_pow R P
      stronglyMeasurable_pointFeature (fun y => (norm_pointFeature y).le) n 4).const_mul _)
      h6).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h4 n) (by positivity)).trans_eq ?_
    field_simp
  refine ⟨fun n => (h5 n).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun ε hε => ?_⟩
  exact (lintegral_exceedances_le hmeas (fun n ω => hellingerDist_nonneg) hint hdiv h5 hε).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end CovarianceLoss.Intervention
