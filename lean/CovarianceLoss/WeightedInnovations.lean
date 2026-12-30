import CovarianceLoss.GaussianSum
import Mathlib.Analysis.InnerProductSpace.Basic

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

variable {ι : Type*} [Fintype ι]

noncomputable def block (w : ι → H) (e : ι → ℝ) : H := ∑ i, e i • w i

noncomputable def blockLaw (w : ι → H) (P : Measure ℝ) : Measure H :=
  (Measure.pi fun _ : ι ↦ P).map (block w)

theorem measurable_block (w : ι → H) : Measurable (block w) := by
  unfold block
  fun_prop

instance block_probability (w : ι → H) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (blockLaw w P) :=
  ⟨by rw [blockLaw, Measure.map_apply (measurable_block w) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem inner_block (w : ι → H) (u : H) (e : ι → ℝ) :
    ⟪u, block w e⟫ = ∑ i, ⟪u, w i⟫ * e i := by
  simp [block, inner_sum, real_inner_smul_right, mul_comm]

theorem variance_block (w : ι → H) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hv : Var[id; P] = 1) (u : H) :
    Var[fun y ↦ ⟪u, y⟫; blockLaw w P] = ∑ i, ⟪u, w i⟫ ^ 2 := by
  have h := variance_sum_pi (μ := fun _ : ι ↦ P)
    (X := fun i z ↦ ⟪u, w i⟫ * id z) (fun i ↦ hP.const_mul _)
  simp only [variance_const_mul, hv, mul_one] at h
  rw [blockLaw, variance_map (by fun_prop) (measurable_block w).aemeasurable]
  refine Eq.trans ?_ h
  exact variance_congr (ae_of_all _ fun x ↦ by
    simp only [Function.comp_apply, Finset.sum_apply, inner_block, id_eq])

theorem gaussian_block (w : ι → H) (u : H) :
    (blockLaw w (gaussianReal 0 1)).map (fun y ↦ ⟪u, y⟫) =
      gaussianReal 0 (∑ i, (⟪u, w i⟫ ^ 2).toNNReal) := by
  rw [blockLaw, Measure.map_map (by fun_prop) (measurable_block w)]
  have he : (fun y ↦ ⟪u, y⟫) ∘ block w =
      (fun t : ι → ℝ ↦ ∑ i, t i) ∘ (fun x i ↦ ⟪u, w i⟫ * x i) := funext (inner_block w u)
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (f := fun i z ↦ ⟪u, w i⟫ * z) (fun _ ↦ by fun_prop)]
  have hi (i : ι) : (gaussianReal 0 1).map (fun z ↦ ⟪u, w i⟫ * z) =
      gaussianReal 0 (⟪u, w i⟫ ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  simp_rw [hi]
  rw [GaussianInterval.GaussianLocation.gaussian_sum_law, Finset.sum_const_zero]

end CovarianceLoss.HilbertCoupling.FixedDesign
