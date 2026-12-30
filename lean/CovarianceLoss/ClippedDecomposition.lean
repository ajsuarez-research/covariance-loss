import CovarianceLoss.ClippedCoupling
import CovarianceLoss.ClippedAverage

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableEq E]
  {a c : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ y, g y ^ 2 = 1)

include hg1

theorem decompose_rule {n : ℕ} {x : Fin n → E} (hi : Function.Injective x) :
    let R := rule Q₀ ha hc hg
    ∃ ρ : Measure ℝ, ρ univ = ENNReal.ofReal (a / (a+n)) ∧
      centredErrorLaw (R.terminalLaw g) n x =
        ρ + ∑ i, ENNReal.ofReal (a+n)⁻¹ • (branchLaw R hg n x (x i) : Measure ℝ) := by
  intro R
  have := R.isMarkovKernel_terminalLaw hg
  let u : E → Fin (n+1) → E := fun y => Fin.snoc (α := fun _ => E) x y
  let κ := R.terminalLaw g (n+1)
  let T : ℝ → ℝ := fun z => √n * (z - R.predictiveMean g n x)
  let L : E → Measure ℝ := fun y => κ (u y)
  have hu : Measurable u := (measurable_prefixStep n).comp measurable_prodMk_left
  have hL : Measurable L := κ.measurable.comp hu
  have hT : Measurable T := by unfold T; fun_prop
  have h : centredErrorLaw (R.terminalLaw g) n x = ((R.opinion n x).bind L).map T := by
    rw [centredErrorLaw, R.integral_terminalLaw ha hg (abs_le_one_of_sq_eq_one hg1),
      terminalLaw_mixture R hg, Kernel.comp_apply, opinionStep_snoc,
      Measure.bind_map hu.aemeasurable κ.measurable.aemeasurable]
    rfl
  refine ⟨((ENNReal.ofReal (a / (a+n)) • Q₀).bind L).map T, ?_, ?_⟩
  · rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, Measure.bind_apply
      MeasurableSet.univ hL.aemeasurable, lintegral_smul_measure]
    simp only [L, κ, measure_univ, lintegral_one, smul_eq_mul, mul_one]
  rw [h, show R.opinion n x = (polyaRule Q₀ ha).opinion n x from
    rule_opinion Q₀ ha hc hg hi, polyaRule_opinion]
  ext S hS
  rw [Measure.map_apply hT hS, Measure.bind_apply (hT hS) hL.aemeasurable, lintegral_add_measure,
    lintegral_finsetSum_measure, add_apply, Measure.map_apply hT hS, Measure.bind_apply
      (hT hS) hL.aemeasurable, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply]
  exact congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal (a+n)⁻¹ • t)
    (Measure.map_apply (μ := L (x i)) hT hS).symm

theorem rule_cost_le {n : ℕ} {x : Fin n → E} (hi : Function.Injective x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {d : ℝ≥0∞}
    (hd : ∀ i, wassersteinTwo (branchLaw (rule Q₀ ha hc hg) hg n x (x i)) ν ≤ d) :
    let w := ENNReal.ofReal (a / (a+n))
    wassersteinTwo (centredErrorLaw ((rule Q₀ ha hc hg).terminalLaw g) n x) ν ^ 2 ≤
      2 * ((3 * w) ^ (1 / 2 : ℝ) + w * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν) + d ^ 2 := by
  intro w
  let R := rule Q₀ ha hc hg
  have := R.isMarkovKernel_terminalLaw hg
  obtain ⟨ρ, hw, hm⟩ := decompose_rule Q₀ ha hc hg hg1 hi
  have h := averaged_coupling _ ν ρ (fun i => branchLaw R hg n x (x i)) _ hm
    (centred_fourth R ha hg hg1 n x) hd
  rw [hw] at h
  exact h

end CovarianceLoss.GaussianInterval.Clipped
