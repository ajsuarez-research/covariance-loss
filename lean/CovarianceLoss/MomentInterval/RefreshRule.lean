import CovarianceLoss.MomentInterval.StepCoverage
import CovarianceLoss.PersistentCoverage.RefreshFamily












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval.PersistentSmoother CovarianceLoss.CovarianceOrder
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open scoped Topology NNReal ENNReal

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {c a : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
  [MeasurableSpace E] [MeasurableSingletonClass E]




theorem refresh_momentCoverage [Nonempty E] (ha : 0 < a) (hc : 1 / 2 < c) (q₀ p : openSimplex E)
    {f : E → ℝ} (hf : ∃ x y, f x ≠ f y) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ momentInterval
        (((refresh c h0 h1).rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (2 * c - 1))) := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have h2 := StepWeights.gain_momentCoverage (w := refreshSteps h0 h1 ha)
    (Q₀ := vecLaw (q₀ : EuclideanSpace ℝ E)) (P := vecLaw (p : EuclideanSpace ℝ E)) ha hc
    (refreshSteps_apply h0 h1 ha) (measurable_of_countable f) hB
    (by rw [featureVariance_vecLaw]; exact variance_vecLaw_pos p hf) hα
  refine h2.congr fun n => ?_
  rw [StepWeights.momentCoverage, integral_vecLaw]
  simp only [terminalLaw_refresh]



theorem mem_momentInterval_refresh [Nonempty E] (ha : 0 < a) (q₀ : openSimplex E) (f : E → ℝ)
    (α : ℝ) (n : ℕ) (x : Fin n → E) (y : ℝ) :
    y ∈ momentInterval (((refresh c h0 h1).rule ha q₀).terminalLaw f n x) α ↔
      |∑ e, f e * ((refresh c h0 h1).state ha q₀ n x : EuclideanSpace ℝ E) e - y| ≤
        normalQuantile (1 - α / 2) * √((1 - ∏' k : ℕ, (1 - (c / (a + (n + k : ℕ) + 1)) ^ 2)) *
          Var[f; vecLaw ((refresh c h0 h1).state ha q₀ n x : EuclideanSpace ℝ E)]) := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have hf : Measurable f := measurable_of_countable f
  have h2 : (refreshSteps h0 h1 ha).opinion (vecLaw (q₀ : EuclideanSpace ℝ E)) n x =
      vecLaw ((refresh c h0 h1).state ha q₀ n x : EuclideanSpace ℝ E) := by
    rw [← opinion_refresh]
    rfl
  rw [terminalLaw_refresh, mem_momentInterval_iff, StepWeights.integral_terminalLaw _ _ hf hB,
    StepWeights.variance_terminalLaw _ _ hf hB, h2, integral_vecLaw, featureVariance_vecLaw]
  rfl

omit h0 h1 in
 
theorem variance_indicator_vecLaw (q : openSimplex E) (y : E) :
    Var[fun e => if e = y then (1 : ℝ) else 0; vecLaw (q : EuclideanSpace ℝ E)] =
      (q : EuclideanSpace ℝ E) y * (1 - (q : EuclideanSpace ℝ E) y) := by
  have hm : ∑ e, (if e = y then (1 : ℝ) else 0) * (q : EuclideanSpace ℝ E) e =
      (q : EuclideanSpace ℝ E) y := by simp
  have h2 (x : E) : (q : EuclideanSpace ℝ E) x * ((if x = y then (1 : ℝ) else 0) -
      (q : EuclideanSpace ℝ E) y) ^ 2 = (if x = y then (q : EuclideanSpace ℝ E) x *
        (1 - 2 * (q : EuclideanSpace ℝ E) y) else 0) +
          (q : EuclideanSpace ℝ E) x * (q : EuclideanSpace ℝ E) y ^ 2 := by
    split_ifs <;> ring
  rw [variance_vecLaw, hm]
  simp only [h2]
  rw [sum_add_distrib, ← sum_mul, q.2.2, sum_ite_eq' univ y]
  simp only [mem_univ, ite_true]
  ring





theorem refresh_point_momentCoverage [Nontrivial E] (ha : 0 < a) (hc : 1 / 2 < c)
    (q₀ p : openSimplex E) (y : E) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | |((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) y -
          (p : EuclideanSpace ℝ E) y| ≤ normalQuantile (1 - α / 2) *
        √((1 - ∏' k : ℕ, (1 - (c / (a + (n + k : ℕ) + 1)) ^ 2)) *
          (((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) y *
            (1 - ((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) y)))})
      atTop (𝓝 (limitCoverage α (2 * c - 1))) := by
  obtain ⟨z, hz⟩ := exists_ne y
  have hs (v : EuclideanSpace ℝ E) : ∑ e, (if e = y then (1 : ℝ) else 0) * v e = v y := by simp
  have h2 := refresh_momentCoverage h0 h1 ha hc q₀ p (f := fun e => if e = y then (1 : ℝ) else 0)
    ⟨y, z, by simp [hz]⟩ hα
  refine h2.congr fun n => ?_
  congr 1
  ext ω
  change _ ∈ momentInterval _ _ ↔
    |((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) y -
        (p : EuclideanSpace ℝ E) y| ≤ normalQuantile (1 - α / 2) *
      √((1 - ∏' k : ℕ, (1 - (c / (a + (n + k : ℕ) + 1)) ^ 2)) *
        (((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) y *
          (1 - ((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) y)))
  rw [mem_momentInterval_refresh, variance_indicator_vecLaw, hs, hs]

end CovarianceLoss.PersistentCoverage
