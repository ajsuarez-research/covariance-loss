import CovarianceLoss.CountableVariation
import CovarianceLoss.Intervention.Coverage












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Countable

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

 
theorem rnDeriv_mul_singleton {p ν : Measure E} [IsFiniteMeasure p] [SigmaFinite ν] (h : p ≪ ν)
    (x : E) : p.rnDeriv ν x * ν {x} = p {x} := by
  have h1 := Measure.withDensity_rnDeriv_eq p ν h
  have h2 : ν.withDensity (p.rnDeriv ν) {x} = p {x} := by rw [h1]
  rwa [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton] at h2



theorem Mixture.ae_tendsto_tvDist {a : ℝ} {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ}
    {P : Measure E} [IsProbabilityMeasure P] (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (R.opinion n (samplePrefix n ω)) P) atTop (𝓝 0) := by
  have h (x : E) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => (R.opinion n (samplePrefix n ω)).real {x}) atTop (𝓝 (P.real {x})) := by
    have h1 := M.ae_tendsto_opinion (P := P) ha hm hmn
      (g := ({x} : Set E).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator (measurableSet_singleton x)) ⟨1, fun y => by
        by_cases hy : y ∈ ({x} : Set E)
        · rw [Set.indicator_of_mem hy, abs_one]
        · rw [Set.indicator_of_notMem hy, abs_zero]
          exact zero_le_one⟩
    simpa only [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, mul_one]
      using h1
  filter_upwards [ae_all_iff.2 h] with ω hω
  simpa [mul_div_cancel₀] using (tendsto_half_tvDist hω).const_mul 2

end Countable

section TraceNorm

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {B : ℝ}

theorem integral_sub_eq_rnDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E → F} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    (q p : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    ∫ y, g y ∂q - ∫ y, g y ∂p = ∫ y, ((q.rnDeriv (q + p) y).toReal -
      (p.rnDeriv (q + p) y).toReal) • g y ∂(q + p) := by
  have hq : q ≪ q + p := Measure.AbsolutelyContinuous.rfl.add_right p
  have hp : p ≪ q + p := by
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right q
  have hi (r : Measure E) [IsProbabilityMeasure r] (hr : r ≪ q + p) :
      Integrable (fun y => (r.rnDeriv (q + p) y).toReal • g y) (q + p) :=
    (integrable_rnDeriv_smul_iff hr).2
      (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC))
  simp only [sub_smul]
  rw [integral_sub (hi q hq) (hi p hp), integral_rnDeriv_smul hq, integral_rnDeriv_smul hp]

theorem traceNormLE_integral_rankOne_sub_tvDist (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (q p : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    TraceNormLE (∫ y, rankOne ℝ (Φ y) (Φ y) ∂q - ∫ y, rankOne ℝ (Φ y) (Φ y) ∂p)
      (B ^ 2 * tvDist q p) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure q
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀)
  have hq : q ≪ q + p := Measure.AbsolutelyContinuous.rfl.add_right p
  have hp : p ≪ q + p := by
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right q
  have hr : StronglyMeasurable fun y => rankOne ℝ (Φ y) (Φ y) := stronglyMeasurable_rankOne hΦ
  have hrB (y : E) : ‖rankOne ℝ (Φ y) (Φ y)‖ ≤ B ^ 2 := by
    rw [norm_rankOne, pow_two]
    exact mul_le_mul (hB y) (hB y) (norm_nonneg _) hB0
  have hd : Integrable (fun y => (q.rnDeriv (q + p) y).toReal - (p.rnDeriv (q + p) y).toReal)
      (q + p) := Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  rw [integral_sub_eq_rnDeriv hr hrB, tvDist_eq_integral_abs_sub_rnDeriv hq hp,
    ← integral_const_mul]
  refine traceNormLE_integral (hd.smul_bdd _ hr.aestronglyMeasurable (ae_of_all _ hrB))
    (hd.abs.const_mul _) fun y => ?_
  refine traceNormLE_mono (traceNormLE_smul_abs (traceNormLE_rankOne _ _) _) ?_
  rw [mul_comm, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hB y) (hB y) (norm_nonneg _) hB0) (abs_nonneg _)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]




theorem traceNormLE_featureCovariance_sub_tvDist (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (q p : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    TraceNormLE (featureCovariance q Φ - featureCovariance p Φ) (3 * B ^ 2 * tvDist q p) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure q
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀)
  have h1 := traceNormLE_integral_rankOne_sub_tvDist hΦ hB q p
  have hn (r : Measure E) [IsProbabilityMeasure r] : ‖∫ y, Φ y ∂r‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := r) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h2 : TraceNormLE (rankOne ℝ (∫ y, Φ y ∂q) (∫ y, Φ y ∂q) -
      rankOne ℝ (∫ y, Φ y ∂p) (∫ y, Φ y ∂p)) (2 * B * (tvDist q p * B)) :=
    traceNormLE_mono (traceNormLE_rankOne_sub _ _) (mul_le_mul (by linarith [hn q, hn p])
      (norm_integral_sub_le_tvDist hΦ hB) (norm_nonneg _) (by positivity))
  have he : featureCovariance q Φ - featureCovariance p Φ =
      (∫ y, rankOne ℝ (Φ y) (Φ y) ∂q - ∫ y, rankOne ℝ (Φ y) (Φ y) ∂p) -
      (rankOne ℝ (∫ y, Φ y ∂q) (∫ y, Φ y ∂q) - rankOne ℝ (∫ y, Φ y ∂p) (∫ y, Φ y ∂p)) := by
    rw [featureCovariance_eq_integral_sub hΦ hB, featureCovariance_eq_integral_sub hΦ hB]
    abel
  rw [he]
  refine traceNormLE_mono (traceNormLE_sub h1 h2) (le_of_eq (by ring))

end TraceNorm

end CovarianceLoss.Intervention
