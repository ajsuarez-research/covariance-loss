import CovarianceLoss.GaussianInterval.UrnMixtureLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling HarmonicRule
open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) (hQA : Q₀.real A < 1) {k : ℕ} (hk : 0 < k)

omit [StandardBorelSpace E] [DecidablePred (· ∈ A)] in
include hQA in
theorem prior_compl_pos (ha : 0 < a) (hA : MeasurableSet A) : 0 < a * Q₀.real Aᶜ := by
  rw [probReal_compl_eq_one_sub hA]
  exact mul_pos ha (by linarith)

include hk in


theorem cond_opinion_triggerRule (hb : 0 < a * Q₀.real Aᶜ) [IsProbabilityMeasure Q₀[|Aᶜ]] {n : ℕ}
    {x : Fin n → E} (hx : hitCount A x = 0) :
    ((triggerRule Q₀ ha hA k).opinion n x)[|Aᶜ] = (polyaRule Q₀[|Aᶜ] hb).opinion n x := by
  rw [triggerRule_opinion_of_lt Q₀ ha hA (hx.trans_lt hk), cond_opinion_polyaRule Q₀ ha hA hb hx]

include hk in
 
theorem smul_cond_opinion_triggerRule (hb : 0 < a * Q₀.real Aᶜ) {n : ℕ} {x : Fin n → E}
    (hx : hitCount A x = 0) :
    ENNReal.ofReal (a + n - a * Q₀.real A) • ((triggerRule Q₀ ha hA k).opinion n x)[|Aᶜ] =
      ENNReal.ofReal a • Q₀.restrict Aᶜ + ∑ i, Measure.dirac (x i) := by
  have h1 : a + n - a * Q₀.real A = a * Q₀.real Aᶜ + n := by
    rw [probReal_compl_eq_one_sub hA]
    ring
  have h2 : Q₀ Aᶜ ≠ 0 := fun h =>
    (pos_of_mul_pos_right hb ha.le).ne' ((measureReal_eq_zero_iff).2 h)
  have := cond_isProbabilityMeasure h2
  rw [cond_opinion_triggerRule Q₀ ha hA hk hb hx, h1, smul_opinion_polyaRule]
  congr 1
  rw [ProbabilityTheory.cond, smul_smul, ENNReal.ofReal_mul ha.le, ofReal_measureReal, mul_assoc,
    ENNReal.mul_inv_cancel h2 (measure_ne_top _ _), mul_one]

include hQA hk in



theorem ae_tendsto_traceNorm_cond_triggerRule {P : Measure E} [IsProbabilityMeasure P]
    (hPA : P A = 0) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => traceNorm
        (featureCovariance (((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω))[|Aᶜ]) Φ -
          featureCovariance P Φ)) atTop (𝓝 0) ∧
      Tendsto (fun n => traceNorm
        (featureCovariance ((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) Φ -
          featureCovariance P Φ)) atTop (𝓝 0) := by
  have hb := prior_compl_pos Q₀ hQA ha hA
  have hA1 : Q₀.real Aᶜ ≠ 0 := (pos_of_mul_pos_right hb ha.le).ne'
  have := cond_isProbabilityMeasure fun h : Q₀ Aᶜ = 0 => hA1 ((measureReal_eq_zero_iff).2 h)
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_traceNorm_urn (P := P) Q₀[|Aᶜ] hb hΦ hB,
    ae_tendsto_traceNorm_triggerRule Q₀ ha hΦ hB hA hk hPA] with ω hω h1 h2
  refine ⟨h1.congr fun n => ?_, h2⟩
  rw [cond_opinion_triggerRule Q₀ ha hA hk hb (hω n)]

end CovarianceLoss.GaussianInterval
