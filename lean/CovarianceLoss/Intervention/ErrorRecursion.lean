import CovarianceLoss.Intervention.MeanSquare
import CovarianceLoss.Intervention.StateUpdate














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology lp

universe u

section Step

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {M : Mixture R}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : E → H} {B L : ℝ}
  {P : Measure E} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
 
theorem integral_opinion_snoc (ha : 0 ≤ a) (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B)
    (n : ℕ) (x : Fin n → E) (y : E) :
    ∫ z, Ψ z ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)) =
      (1 - (a + n + 1)⁻¹) • ∫ z, Ψ z ∂(R.opinion n x) +
        (a + n + 1)⁻¹ • ∫ z, Ψ z ∂(R.smoothing n (x, y)) := by
  have h0 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [R.update, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]

variable [CompleteSpace H]



theorem Mixture.BoundedOperators.average_smoothing_sub (S : M.BoundedOperators Ψ L)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ∫ y, ∫ z, Ψ z ∂(R.smoothing n (x, y)) ∂P - ∫ y, Ψ y ∂(R.opinion n x) =
      -((∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P) - M.weight n x •
        ((∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P) -
          S.op n x (∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P))) := by
  have hi : Integrable Ψ P := Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have hiK : Integrable (fun y => ∫ z, Ψ z ∂(R.smoothing n (x, y))) P :=
    Integrable.of_bound ((hΨ.integral_kernel (κ := R.smoothing n)).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable B (ae_of_all _ fun y => by
        have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
        rwa [probReal_univ, mul_one] at h)
  rw [← S.nextMean_displacement hΨ hB, nextMean]
  simp only [HarmonicRule.displacement]
  rw [integral_sub hiK hi]
  abel



theorem Mixture.BoundedOperators.integral_error_snoc (S : M.BoundedOperators Ψ L) (ha : 0 ≤ a)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ∫ y, (∫ z, Ψ z ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)) - ∫ z, Ψ z ∂P) ∂P =
      (1 - (a + n + 1)⁻¹) • (∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P) +
        ((a + n + 1)⁻¹ * M.weight n x) •
          ((∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P) -
            S.op n x (∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P)) := by
  have hiK : Integrable (fun y => ∫ z, Ψ z ∂(R.smoothing n (x, y))) P :=
    Integrable.of_bound ((hΨ.integral_kernel (κ := R.smoothing n)).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable B (ae_of_all _ fun y => by
        have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
        rwa [probReal_univ, mul_one] at h)
  have h1 := S.average_smoothing_sub (P := P) hΨ hB n x
  rw [sub_eq_iff_eq_add] at h1
  have h2 : Integrable (fun y => (a + n + 1)⁻¹ • ∫ z, Ψ z ∂(R.smoothing n (x, y))) P := hiK.smul _
  have h3 : Integrable (fun y => (1 - (a + n + 1)⁻¹) • ∫ z, Ψ z ∂(R.opinion n x) +
      (a + n + 1)⁻¹ • ∫ z, Ψ z ∂(R.smoothing n (x, y))) P := (integrable_const _).add h2
  simp only [integral_opinion_snoc ha hΨ hB]
  rw [integral_sub h3 (integrable_const _), integral_add (integrable_const _) h2, integral_const,
    integral_const, integral_smul, h1, probReal_univ, one_smul, one_smul]
  module




theorem Mixture.BoundedOperators.scaledError_succ (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    Mixture.scaledError R Ψ P (n + 1) ω = Mixture.scaledError R Ψ P n ω +
      (M.weight n (samplePrefix n ω) / (a + n)) • (Mixture.scaledError R Ψ P n ω -
        S.op n (samplePrefix n ω) (Mixture.scaledError R Ψ P n ω)) +
          Mixture.noise R Ψ P n ω := by
  have hc : a + n ≠ 0 := by positivity
  have h1 := S.average_smoothing_sub (P := P) hΨ hB n (samplePrefix n ω)
  rw [sub_eq_iff_eq_add] at h1
  rw [Mixture.noise, nextMean, h1, Mixture.scaledError, smul_sub,
    R.smul_opinion_succ ha.le hΨ hB n ω, Mixture.scaledError, map_smul]
  set D := ∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Ψ y ∂P with hD
  have h2 : ∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) = D + ∫ y, Ψ y ∂P := by
    rw [hD, sub_add_cancel]
  rw [← smul_sub, smul_smul, div_mul_cancel₀ _ hc, h2]
  push_cast
  module

end Step

section Families

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {B : ℝ} {P : Measure E}
  [IsProbabilityMeasure P]



theorem scaledError_succ_refresh (w : Weights E) (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    Mixture.scaledError ((Policy.mix w Policy.refresh).rule Q₀ ha.le) Φ P (n + 1) ω =
      Mixture.scaledError ((Policy.mix w Policy.refresh).rule Q₀ ha.le) Φ P n ω +
        (w.toFun n (samplePrefix n ω) / (a + n)) •
          Mixture.scaledError ((Policy.mix w Policy.refresh).rule Q₀ ha.le) Φ P n ω +
        (1 - w.toFun n (samplePrefix n ω)) • (Φ (ω n) - ∫ y, Φ y ∂P) := by
  set R := (Policy.mix w Policy.refresh).rule Q₀ ha.le
  set M := Policy.mixture w Policy.refresh Q₀ ha.le
  have hi : Integrable Φ P := Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 (y : E) : ∫ z, Φ z ∂(R.smoothing n (samplePrefix n ω, y)) = Φ y +
      w.toFun n (samplePrefix n ω) • (∫ z, Φ z ∂(R.opinion n (samplePrefix n ω)) - Φ y) := by
    have h2 := M.displacement_eq hΦ hB n (samplePrefix n ω) y
    rw [HarmonicRule.displacement, sub_eq_iff_eq_add'] at h2
    exact h2
  have h3 : Mixture.noise R Φ P n ω =
      (1 - w.toFun n (samplePrefix n ω)) • (Φ (ω n) - ∫ y, Φ y ∂P) := by
    have h5 : Integrable (fun y => w.toFun n (samplePrefix n ω) •
        (∫ z, Φ z ∂(R.opinion n (samplePrefix n ω)) - Φ y)) P :=
      ((integrable_const _).sub hi).smul _
    simp only [Mixture.noise, nextMean, h1]
    rw [integral_add hi h5, integral_smul, integral_sub (integrable_const _) hi, integral_const,
      probReal_univ, one_smul]
    module
  have h4 := (Policy.refresh_boundedOperators w Q₀ ha.le hΦ hB).scaledError_succ (P := P) ha hΦ hB
    n ω
  rw [h4, h3]
  simp only [Policy.refresh_boundedOperators, zero_apply, sub_zero]
  rfl

end Families

section Countable

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]

 
theorem noise_pointFeature (n : ℕ) (ω : ℕ → E) {c : ℝ≥0}
    (hc : ∀ y, ∑' x, (R.smoothing n).sectR (samplePrefix n ω) x {y} ≤ c) :
    Mixture.noise R pointFeature P n ω =
      transposeOp ((R.smoothing n).sectR (samplePrefix n ω)) hc
        (pointFeature (ω n) - ∫ y, pointFeature y ∂P) := by
  rw [map_sub, transposeOp_pointFeature, ← ContinuousLinearMap.integral_comp_comm _
    (integrable_pointFeature P), Mixture.noise, nextMean]
  simp only [transposeOp_pointFeature, Kernel.sectR_apply]

end Countable



theorem not_summable_second_moment_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ¬ Summable fun n : ℕ => min 1 (C / (ε ^ 2 * ((n : ℝ) + 1))) := by
  have hc : 0 < C / ε ^ 2 := by positivity
  intro h
  have h1 : ∀ᶠ n : ℕ in atTop, min 1 (C / (ε ^ 2 * ((n : ℝ) + 1))) =
      C / ε ^ 2 * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop ⌈C / ε ^ 2⌉₊] with n hn
    have h2 : C / ε ^ 2 ≤ n := Nat.ceil_le.1 hn
    rw [← div_div, min_eq_right ((div_le_one (by positivity)).2 (by linarith)), Nat.cast_succ,
      div_eq_mul_inv]
  have h2 : Summable fun n : ℕ => C / ε ^ 2 * ((n + 1 : ℕ) : ℝ)⁻¹ :=
    (summable_congr_atTop h1).1 h
  have h3 := (summable_mul_left_iff hc.ne').1 h2
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h3)

end CovarianceLoss.Intervention
