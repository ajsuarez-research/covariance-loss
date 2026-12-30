import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.SingleLevelCoverage

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.DistinctLimits

open HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (A : HarmonicRule E a)
  (hA : ∀ n (x : Fin n → E), Function.Injective x → A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)

include hA hg hg1

omit [Nonempty E] in
theorem fitted_sign {n : ℕ} {x : Fin n → E} (hi : Function.Injective x)
    (hq : ∫ z, g z ∂Q₀ = 0) :
    A.predictiveMean g n x = n / (a+n) * empMean g n x ∧
    |√n * (A.predictiveMean g n x - empMean g n x)| ≤ a * (√n / (a+n)) ∧
    Var[g; A.opinion n x] = 1 - A.predictiveMean g n x ^ 2 ∧ Var[g; A.opinion n x] ≤ 1 := by
  have hb := abs_le_one_of_sq_eq_one hg1
  have he : A.predictiveMean g n x = n / (a+n) * empMean g n x := by
    rw [predictiveMean, hA n x hi,
      integral_polyaRule_opinion Q₀ ha hg.stronglyMeasurable (integrable_of_abs_le hg hb), hq,
      smul_zero, zero_add, smul_eq_mul, empMean]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    field_simp
  have hv := A.variance_opinion_of_sq_eq_one hg hg1 n x
  refine ⟨he, ?_, hv, hv.le.trans (sub_le_self _ (sq_nonneg _))⟩
  have h : √n * (A.predictiveMean g n x - empMean g n x) =
      -(a * (√n / (a+n))) * empMean g n x := by
    rw [he]
    field_simp
    ring
  rw [h, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a * (√n / (a+n)))]
  exact mul_le_of_le_one_right (by positivity) (abs_empMean_le zero_le_one hb n x)

variable {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P] (hP : ∫ z, g z ∂P = 0)

omit [Nonempty E] in
theorem ae_displacement :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => √n * (A.predictiveMean g n (samplePrefix n ω) -
        empMean g n (samplePrefix n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_injective_samplePrefix P,
    ae_tendsto_displacement_urnExitRule (P := P) Q₀ ha hg (z := 1) hg1] with ω hi hm
  exact hm.congr fun n => by
    rw [predictiveMean, hA n _ (hi n), urnExitRule_opinion_of_injective Q₀ ha hg (hi n)]

omit [Nonempty E] in
include hP in
theorem ae_distinct :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → E)) atTop
        (distinctHistories (A.predictiveMean g)) := by
  filter_upwards [ae_injective_samplePrefix P,
    ae_tendsto_predictiveMean_urnExitRule Q₀ ha hg (z := 1) hg1 hP] with ω hi hm
  refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
    tendsto_comap_iff.2 ?_⟩, tendsto_principal.2 (Eventually.of_forall hi)⟩
  exact hm.congr fun n => by
    change (urnExitRule Q₀ ha hg 1).predictiveMean g n _ = A.predictiveMean g n _
    rw [predictiveMean, predictiveMean, hA n _ (hi n),
      urnExitRule_opinion_of_injective Q₀ ha hg (hi n)]

omit [Nonempty E] in
include hP in
theorem ae_mean_variance :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => A.predictiveMean g n (samplePrefix n ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => Var[g; A.opinion n (samplePrefix n ω)]) atTop (𝓝 1) := by
  filter_upwards [ae_injective_samplePrefix P,
    ae_tendsto_predictiveMean_urnExitRule Q₀ ha hg (z := 1) hg1 hP,
    ae_tendsto_variance_urnExitRule Q₀ ha hg (z := 1) hg1 hP] with ω hi hm hv
  have he (n : ℕ) : (urnExitRule Q₀ ha hg 1).opinion n (samplePrefix n ω) =
      A.opinion n (samplePrefix n ω) :=
    (urnExitRule_opinion_of_injective Q₀ ha hg (hi n)).trans (hA n _ (hi n)).symm
  exact ⟨hm.congr fun n => by rw [predictiveMean, predictiveMean, he],
    hv.congr fun n => by rw [he]⟩

omit [Nonempty E] in
include hP in
theorem mean_tilt (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
      {x | η ≤ |A.predictiveMean g n x|}) atTop (𝓝 0) := by
  refine (tendsto_localTilt_predictiveMean_urnExitRule Q₀ ha hg (z := 1) hg1 hP h hη).congr
    fun n => measure_congr ?_
  filter_upwards [ae_injective_pi (localTilt P (score P g) n h) n] with x hi
  simp only [predictiveMean, urnExitRule_opinion_of_injective Q₀ ha hg hi,
    hA n x hi]

omit [Nonempty E] in
include hP in
theorem variance_tilt (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
      {x | η ≤ |Var[g; A.opinion n x] - 1|}) atTop (𝓝 0) := by
  refine (tendsto_localTilt_variance_urnExitRule Q₀ ha hg (z := 1) hg1 hP h hη).congr
    fun n => measure_congr ?_
  filter_upwards [ae_injective_pi (localTilt P (score P g) n h) n] with x hi
  simp only [urnExitRule_opinion_of_injective Q₀ ha hg hi,
    hA n x hi]

end CovarianceLoss.GaussianInterval.DistinctLimits
