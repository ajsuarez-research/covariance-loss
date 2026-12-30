import CovarianceLoss.ClippedBranch
import CovarianceLoss.ClippedMixture

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

open scoped BoundedContinuousFunction

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a c : ℝ}
  (R : HarmonicRule E a) {g : E → ℝ}

theorem branch_integral (ha : 0 < a) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (n : ℕ) (x : Fin n → E) (f : ℝ →ᵇ ℝ) :
    Measurable (fun y => ∫ z, f z ∂(branchLaw R hg n x y : Measure ℝ)) ∧
    (∫ z, f z ∂centredErrorLaw (R.terminalLaw g) n x) =
      ∫ y, ∫ z, f z ∂(branchLaw R hg n x y : Measure ℝ) ∂R.opinion n x := by
  have := R.isMarkovKernel_terminalLaw hg
  let T : C(ℝ, ℝ) := ⟨fun z => √n * (z - R.predictiveMean g n x), by fun_prop⟩
  have he (y : E) :
      (∫ z, f z ∂(branchLaw R hg n x y : Measure ℝ)) =
       ∫ z, f.compContinuous T z ∂R.terminalLaw g (n+1) (Fin.snoc (α := fun _ => E) x y) := by
    exact integral_map T.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [he]
  constructor
  · exact ((f.compContinuous T).continuous.stronglyMeasurable.integral_kernel
      (κ := R.terminalLaw g (n+1))).measurable.comp ((measurable_prefixStep n).comp measurable_prodMk_left)
  · rw [centredErrorLaw, R.integral_terminalLaw ha hg (abs_le_one_of_sq_eq_one hg1)]
    exact (integral_map T.continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable).trans (terminalLaw_integral R hg n x (f.compContinuous T))

variable [MeasurableEq E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)

include hg1 in
theorem exists_repeat_bound {n : ℕ} {x : Fin n → E} (hn : 0 < n) (hi : Function.Injective x)
    (f : ℝ →ᵇ ℝ) :
    let A := rule Q₀ ha hc hg
    let b := ∫ z, f z ∂(clippedNormal c : Measure ℝ)
    ∃ y ∈ range x, ‖(∫ z, f z ∂centredErrorLaw (A.terminalLaw g) n x) - b‖ ≤
      a / (a+n) * (2 * ‖f‖) + ‖(∫ z, f z ∂(branchLaw A hg n x y : Measure ℝ)) - b‖ := by
  intro A b
  have := A.markov_opinion n
  let D := fun y => (∫ z, f z ∂(branchLaw A hg n x y : Measure ℝ)) - b
  obtain ⟨hm, he⟩ := branch_integral A ha hg hg1 n x f
  have hb (y : E) : ‖D y‖ ≤ 2 * ‖f‖ :=
    (norm_sub_le _ _).trans ((add_le_add (f.norm_integral_le_norm _) (f.norm_integral_le_norm _)).trans_eq
      (two_mul _).symm)
  have hD : StronglyMeasurable D := (hm.sub measurable_const).stronglyMeasurable
  have hiD (μ : Measure E) [IsProbabilityMeasure μ] : Integrable D μ :=
    Integrable.of_bound hD.aestronglyMeasurable _ (ae_of_all _ hb)
  have he' : (∫ z, f z ∂centredErrorLaw (A.terminalLaw g) n x) - b =
      ∫ y, D y ∂(A.opinion n x) := by
    have h1 := Integrable.of_bound (μ := A.opinion n x) hm.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun y => f.norm_integral_le_norm _)
    unfold D
    rw [he, integral_sub h1 (integrable_const b), integral_const, probReal_univ, one_smul]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖D (x j)‖)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨x j, mem_range_self _, ?_⟩
  rw [he', show A.opinion n x = _ from rule_opinion Q₀ ha hc hg hi,
    integral_polyaRule_opinion Q₀ ha hD (hiD Q₀)]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a / (a+n)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (a+n)⁻¹)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const (μ := Q₀)
      (ae_of_all _ hb)).trans_eq (by rw [probReal_univ, mul_one])) (by positivity)
  · have hs : ‖∑ i, D (x i)‖ ≤ n * ‖D (x j)‖ := by
      simpa using (norm_sum_le_of_le Finset.univ hj)
    rw [inv_mul_le_iff₀ (by positivity : 0 < a+n)]
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (norm_nonneg _))

end CovarianceLoss.GaussianInterval.Clipped
