import CovarianceLoss.ContinuationMaximal
import CovarianceLoss.Intervention.WorkingLimit
import CovarianceLoss.GaussianInterval.CeilingConditions
import CovarianceLoss.GaussianInterval.TriggerClock






















namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicPath CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.ContinuationLimit
open scoped Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {g : E → ℝ} {B : ℝ}



noncomputable def laterVarianceChange (g : E → ℝ) (n : ℕ) (x : Fin n → E) (y : ℕ → E) : ℝ :=
  ⨆ k, |Var[g; R.opinion (n + k) (joinedHistory x k y)] - Var[g; R.opinion n x]|



noncomputable def predictableVariance (g : E → ℝ) (n K : ℕ) (x : Fin n → E) (y : ℕ → E) : ℝ :=
  n * ∑ k ∈ range K, ((a + n + k + 1) ^ 2)⁻¹ * smoothedVariance R g (n + k) (joinedHistory x k y)

section Supremum

 
theorem abs_laterVariance_sub_le (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ) (x : Fin n → E)
    (k : ℕ) (y : ℕ → E) :
    |Var[g; R.opinion (n + k) (joinedHistory x k y)] - Var[g; R.opinion n x]| ≤ B ^ 2 := by
  have h1 := variance_le_sq_of_abs_le (P := R.opinion (n + k) (joinedHistory x k y)) hg hB
  have h2 := variance_le_sq_of_abs_le (P := R.opinion n x) hg hB
  have h3 := variance_nonneg g (R.opinion (n + k) (joinedHistory x k y))
  have h4 := variance_nonneg g (R.opinion n x)
  rw [abs_le]
  constructor <;> linarith

theorem bddAbove_laterVariance_sub (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ) (x : Fin n → E)
    (y : ℕ → E) : BddAbove (Set.range fun k =>
      |Var[g; R.opinion (n + k) (joinedHistory x k y)] - Var[g; R.opinion n x]|) :=
  ⟨B ^ 2, by
    rintro _ ⟨k, rfl⟩
    exact abs_laterVariance_sub_le R hg hB n x k y⟩

 
theorem abs_laterVariance_sub_le_change (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ)
    (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    |Var[g; R.opinion (n + k) (joinedHistory x k y)] - Var[g; R.opinion n x]| ≤
      laterVarianceChange R g n x y :=
  le_ciSup (bddAbove_laterVariance_sub R hg hB n x y) k

theorem laterVarianceChange_mem (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ) (x : Fin n → E)
    (y : ℕ → E) : 0 ≤ laterVarianceChange R g n x y ∧ laterVarianceChange R g n x y ≤ B ^ 2 :=
  ⟨Real.iSup_nonneg fun _ => abs_nonneg _,
    ciSup_le fun k => abs_laterVariance_sub_le R hg hB n x k y⟩

 
theorem measurable_laterVarianceChange (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ)
    (x : Fin n → E) : Measurable (laterVarianceChange R g n x) :=
  Measurable.iSup fun k => continuous_abs.measurable.comp (((R.measurable_variance_opinion hg hB
    (n + k)).comp (measurable_joinedHistory x k)).sub_const _)

theorem integrable_laterVarianceChange (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ)
    (x : Fin n → E) (μ : Measure (ℕ → E)) [IsFiniteMeasure μ] :
    Integrable (laterVarianceChange R g n x) μ := by
  refine Integrable.of_bound (measurable_laterVarianceChange R hg hB n x).aestronglyMeasurable
    (B ^ 2) (ae_of_all _ fun y => ?_)
  obtain ⟨h1, h2⟩ := laterVarianceChange_mem R hg hB n x y
  rwa [Real.norm_eq_abs, abs_of_nonneg h1]

variable [StandardBorelSpace E] [Nonempty E]



theorem tendsto_integral_partialSups_variance (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ z, |g z| ≤ B) (n : ℕ) (x : Fin n → E) :
    Tendsto (fun K => ∫ y, partialSups (fun k => |Var[g; R.future n k (withStart x k y)] -
        Var[g; R.opinion n x]|) K ∂(continuation (R.future n) x)) atTop
      (𝓝 (∫ y, laterVarianceChange R g n x y ∂(continuation (R.future n) x))) := by
  refine integral_tendsto_of_tendsto_of_monotone
    (fun K => (R.continuation_variance_maximal ha hg hB n x K).1)
    (integrable_laterVarianceChange R hg hB n x _)
    (ae_of_all _ fun y => (partialSups _).monotone) (ae_of_all _ fun y => ?_)
  have h1 := bddAbove_laterVariance_sub R hg hB n x y
  have h2 := tendsto_atTop_ciSup (partialSups fun k =>
    |Var[g; R.opinion (n + k) (joinedHistory x k y)] - Var[g; R.opinion n x]|).monotone
      (bddAbove_range_partialSups.2 h1)
  rwa [ciSup_partialSups_eq h1] at h2



theorem integral_laterVarianceChange_le (ha : 0 < a) (hg : Measurable g) (hB : ∀ z, |g z| ≤ B)
    (n : ℕ) (x : Fin n → E) :
    ∫ y, laterVarianceChange R g n x y ∂(continuation (R.future n) x) ≤ 6 * B ^ 2 / √(a + n) :=
  le_of_tendsto' (tendsto_integral_partialSups_variance R ha hg hB n x) fun K =>
    (R.continuation_variance_maximal ha hg hB n x K).2

end Supremum

section Row

 
theorem smoothedVariance_le_variance (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n : ℕ)
    (x : Fin n → E) : smoothedVariance R g n x ≤ Var[g; R.opinion n x] := by
  obtain ⟨h1, -, h2, h3, -⟩ := invariant_variance (R.invariant n x)
    (memLp_two_of_abs_le (q := R.opinion n x) hg hB)
  rw [h2, featureVariance_eq_variance h1, featureVariance_eq_variance
    (memLp_two_of_abs_le hg hB), sub_nonneg] at h3
  exact h3

 
theorem predictableVariance_mem (ha : 0 < a) (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n K : ℕ)
    (x : Fin n → E) (y : ℕ → E) :
    0 ≤ predictableVariance R g n K x y ∧ predictableVariance R g n K x y ≤ B ^ 2 := by
  have h1 (k : ℕ) := smoothedVariance_mem R hg hB (n + k) (joinedHistory x k y)
  have h2 := sum_scaled_gain_le (s := a + n) (n := n) (by positivity) (by linarith) K
  refine ⟨mul_nonneg n.cast_nonneg (sum_nonneg fun k _ => mul_nonneg (by positivity) (h1 k).1), ?_⟩
  calc predictableVariance R g n K x y
      ≤ (∑ k ∈ range K, (n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹) * B ^ 2 := by
        rw [predictableVariance, mul_sum, sum_mul]
        refine sum_le_sum fun k _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1 k).2 (by positivity)
    _ ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg B) h2

theorem measurable_predictableVariance (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n K : ℕ)
    (x : Fin n → E) : Measurable (predictableVariance R g n K x) :=
  (Finset.measurable_fun_sum _ fun k _ => ((Intervention.measurable_smoothedVariance R hg hB
    (n + k)).comp (measurable_joinedHistory x k)).const_mul _).const_mul _

theorem integrable_max_predictableVariance_sub_one (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ z, |g z| ≤ B) (n K : ℕ) (x : Fin n → E) (μ : Measure (ℕ → E)) [IsFiniteMeasure μ] :
    Integrable (fun y => max (predictableVariance R g n K x y - 1) 0) μ := by
  refine Integrable.of_bound (((measurable_predictableVariance R hg hB n K x).sub_const 1).max
    measurable_const).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun y => ?_)
  have h1 := (predictableVariance_mem R ha hg hB n K x y).2
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (sq_nonneg B)



theorem max_predictableVariance_sub_one_le (ha : 0 < a) (hg : Measurable g) (hB : ∀ z, |g z| ≤ B)
    (n K : ℕ) (x : Fin n → E) (y : ℕ → E) :
    max (predictableVariance R g n K x y - 1) 0 ≤
      max (Var[g; R.opinion n x] - 1) 0 + laterVarianceChange R g n x y := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = max (Var[g; R.opinion n x] - 1) 0 +
    laterVarianceChange R g n x y := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact add_nonneg (le_max_right _ _) (laterVarianceChange_mem R hg hB n x y).1
  have h1 (k : ℕ) : smoothedVariance R g (n + k) (joinedHistory x k y) ≤ 1 + e := by
    have h2 := smoothedVariance_le_variance R hg hB (n + k) (joinedHistory x k y)
    have h3 := (le_abs_self _).trans (abs_laterVariance_sub_le_change R hg hB n x k y)
    linarith [le_max_left (Var[g; R.opinion n x] - 1) 0]
  have h4 := sum_scaled_gain_le (s := a + n) (n := n) (by positivity) (by linarith) K
  have h5 : predictableVariance R g n K x y ≤ 1 + e := by
    calc predictableVariance R g n K x y
        ≤ (∑ k ∈ range K, (n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹) * (1 + e) := by
          rw [predictableVariance, mul_sum, sum_mul]
          refine sum_le_sum fun k _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (h1 k) (by positivity)
      _ ≤ 1 + e := mul_le_of_le_one_left (by linarith) h4
  rw [← he]
  exact max_le (by linarith) he0



theorem integral_max_predictableVariance_sub_one_le (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ z, |g z| ≤ B) (n K : ℕ) (x : Fin n → E) :
    ∫ y, max (predictableVariance R g n K x y - 1) 0 ∂(continuation (R.future n) x) ≤
      max (Var[g; R.opinion n x] - 1) 0 +
        ∫ y, laterVarianceChange R g n x y ∂(continuation (R.future n) x) := by
  have h1 := integrable_laterVarianceChange R hg hB n x (continuation (R.future n) x)
  have h2 := integral_mono
    (integrable_max_predictableVariance_sub_one R ha hg hB n K x (continuation (R.future n) x))
    ((integrable_const (max (Var[g; R.opinion n x] - 1) 0)).add h1)
    fun y => max_predictableVariance_sub_one_le R ha hg hB n K x y
  simp only [Pi.add_apply] at h2
  rwa [integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul] at h2

variable [StandardBorelSpace E] [Nonempty E]



theorem sum_stepVariance_ae_eq (ha : 0 < a) (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) (n K : ℕ)
    (x : Fin n → E) :
    ∀ᵐ y ∂(continuation (R.future n) x), ∑ k ∈ range K, stepVariance (continuation (R.future n) x)
      (futureFiltration E x) (pathMean (R.future n) g x) (∫ z, g z ∂(R.opinion n x)) n k y =
        predictableVariance R g n K x y := by
  have hp := (R.harmonicSteps n).harmonicPath (by positivity) hg hB x
  simp_rw [R.future_zero] at hp
  filter_upwards [ae_all_iff.2 (hp.stepVariance_ae_eq n)] with y hy
  rw [predictableVariance, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hy k, pathVariance_eq (R.harmonicSteps n) hg hB x k y, mul_assoc]
  rfl



theorem integral_max_predictableVariance_sub_one_le_div (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ z, |g z| ≤ B) (n K : ℕ) (x : Fin n → E) :
    ∫ y, max (predictableVariance R g n K x y - 1) 0 ∂(continuation (R.future n) x) ≤
      max (Var[g; R.opinion n x] - 1) 0 + 6 * B ^ 2 / √(a + n) :=
  (integral_max_predictableVariance_sub_one_le R ha hg hB n K x).trans
    (add_le_add le_rfl (integral_laterVarianceChange_le R ha hg hB n x))



theorem tendsto_integral_max_predictableVariance_sub_one (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ z, |g z| ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (K : ℕ → ℕ)
    (x : ∀ j, Fin (n j) → E)
    (hceil : Tendsto (fun j => max (Var[g; R.opinion (n j) (x j)] - 1) 0) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, max (predictableVariance R g (n j) (K j) (x j) y - 1) 0
      ∂(continuation (R.future (n j)) (x j))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => √(a + n j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.comp hn))
  have h2 := hceil.add (h1.const_div_atTop (6 * B ^ 2))
  rw [add_zero] at h2
  exact squeeze_zero (fun j => integral_nonneg fun y => le_max_right _ _)
    (fun j => integral_max_predictableVariance_sub_one_le_div R ha hg hB (n j) (K j) (x j)) h2

end Row

end CovarianceLoss.NormalCompletion
