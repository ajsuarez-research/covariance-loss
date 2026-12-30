import CovarianceLoss.WeightedInnovations
import CovarianceLoss.HilbertProjections

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

open scoped MeasureTheory

theorem variance_conv_real {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : MemLp id 2 P) (hq : MemLp id 2 Q) :
    Var[id; P ∗ Q] = Var[id; P] + Var[id; Q] := by
  have h : IndepFun (@Prod.fst ℝ ℝ) Prod.snd (P.prod Q) := indepFun_prod measurable_id measurable_id
  have hs := h.variance_add (hp.comp_measurePreserving measurePreserving_fst)
    (hq.comp_measurePreserving measurePreserving_snd)
  change Var[id; (P.prod Q).map (fun p ↦ p.1 + p.2)] = _
  rw [variance_id_map (by fun_prop)]
  have hf : Var[Prod.fst; P.prod Q] = Var[id; P] := by
    rw [← variance_id_map (by fun_prop), measurePreserving_fst.map_eq]
  have hg : Var[Prod.snd; P.prod Q] = Var[id; Q] := by
    rw [← variance_id_map (by fun_prop), measurePreserving_snd.map_eq]
  simp only [Function.id_comp, hf, hg] at hs
  exact hs

variable {ι : Type*} [Fintype ι] (w : ι → H)

theorem memLp_inner_block {P : Measure ℝ} [IsProbabilityMeasure P] (hp : MemLp id 2 P) (u : H) :
    MemLp id 2 ((blockLaw w P).map (fun y ↦ ⟪u, y⟫)) := by
  rw [blockLaw, Measure.map_map (by fun_prop) (measurable_block w)]
  have hm : Measurable (fun y : H ↦ ⟪u, y⟫) := by fun_prop
  apply (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable
    (hm.comp (measurable_block w)).aemeasurable).2
  simp only [Function.comp_def, id_eq, inner_block]
  exact memLp_finsetSum _ fun i _ ↦
    (hp.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ P) i)).const_mul _

theorem variance_with_tail {P : Measure ℝ} [IsProbabilityMeasure P]
    (hp : MemLp id 2 P) (hv : Var[id; P] = 1)
    {T : Measure H} [IsProbabilityMeasure T] (u : H) {t : ℝ≥0}
    (ht : T.map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 t) :
    Var[fun y ↦ ⟪u, y⟫; blockLaw w P ∗ T] = (∑ i, ⟪u, w i⟫ ^ 2) + (t : ℝ) := by
  rw [← variance_id_map (by fun_prop),
    show (blockLaw w P ∗ T).map (fun y ↦ ⟪u, y⟫) =
      (blockLaw w P).map (fun y ↦ ⟪u, y⟫) ∗ T.map (fun y ↦ ⟪u, y⟫) from
        Measure.map_conv_continuousLinearMap (innerSL ℝ u), ht,
    variance_conv_real (memLp_inner_block w hp u) (by
      simpa using memLp_id_gaussianReal (μ := 0) (v := t) 2),
    variance_id_gaussianReal, variance_id_map (by fun_prop), variance_block w hp hv]

theorem gaussian_with_tail [CompleteSpace H] {T L : Measure H}
    [IsProbabilityMeasure T] [IsProbabilityMeasure L] {t l : H → ℝ≥0}
    (ht : ∀ u : H, T.map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 (t u))
    (hl : ∀ u : H, L.map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 (l u))
    (he : ∀ u : H, (∑ i, ⟪u, w i⟫ ^ 2) + (t u : ℝ) = l u) :
    blockLaw w (gaussianReal 0 1) ∗ T = L := by
  let Q : ProbabilityMeasure H := ⟨blockLaw w (gaussianReal 0 1) ∗ T, inferInstance⟩
  let R : ProbabilityMeasure H := ⟨L, inferInstance⟩
  suffices h : Q = R from congrArg (fun M : ProbabilityMeasure H ↦ (M : Measure H)) h
  apply eq_of_inner_laws
  intro u
  apply ProbabilityMeasure.toMeasure_injective
  change (blockLaw w (gaussianReal 0 1) ∗ T).map (fun y ↦ ⟪u, y⟫) =
    L.map (fun y ↦ ⟪u, y⟫)
  rw [show (blockLaw w (gaussianReal 0 1) ∗ T).map (fun y ↦ ⟪u, y⟫) =
      (blockLaw w (gaussianReal 0 1)).map (fun y ↦ ⟪u, y⟫) ∗ T.map (fun y ↦ ⟪u, y⟫) from
        Measure.map_conv_continuousLinearMap (innerSL ℝ u),
    gaussian_block, ht, hl, gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  apply NNReal.eq
  simpa [NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _)] using he u

end CovarianceLoss.HilbertCoupling.FixedDesign
