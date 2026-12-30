import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic












namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace X] {n : ℕ} {h : Fin n → Ω → X}

 
theorem measurePreserving_pairs (hm : ∀ i, Measurable (h i)) (hi : iIndepFun h P) :
    MeasurePreserving (fun (z : Ω × Ω) i => (h i z.1, h i z.2)) (P.prod P)
      (Measure.pi fun i => (P.map (h i)).prod (P.map (h i))) := by
  have h0 (i : Fin n) : IsProbabilityMeasure (P.map (h i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  have h1 : MeasurePreserving (fun ω i => h i ω) P (Measure.pi fun i => P.map (h i)) :=
    ⟨Measurable.of_eval hm, (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1 hi⟩
  exact ((measurePreserving_arrowProdEquivProdArrow X X (Fin n) (fun i => P.map (h i))
    fun i => P.map (h i)).symm _).comp (h1.prod h1)



theorem integral_exchange (hm : ∀ i, Measurable (h i)) (hi : iIndepFun h P) (e : Fin n → Bool)
    {f : (Fin n → X × X) → ℝ} (hf : Measurable f) :
    ∫ z, f (fun i => bif e i then (h i z.1, h i z.2) else (h i z.2, h i z.1)) ∂(P.prod P) =
      ∫ z, f (fun i => (h i z.1, h i z.2)) ∂(P.prod P) := by
  have h0 (i : Fin n) : IsProbabilityMeasure (P.map (h i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  have h1 := measurePreserving_pairs hm hi
  have h2 : MeasurePreserving (fun (p : Fin n → X × X) i => bif e i then p i else (p i).swap)
      (Measure.pi fun i => (P.map (h i)).prod (P.map (h i)))
      (Measure.pi fun i => (P.map (h i)).prod (P.map (h i))) := by
    refine measurePreserving_pi (f := fun i p => bif e i then p else Prod.swap p) _ _ fun i => ?_
    cases e i
    · exact ⟨measurable_swap, Measure.prod_swap⟩
    · exact MeasurePreserving.id _
  have h3 := (h2.comp h1).map_eq
  rw [← integral_map (φ := fun (z : Ω × Ω) i => (h i z.1, h i z.2)) h1.measurable.aemeasurable
    hf.aestronglyMeasurable, h1.map_eq, ← h3, integral_map (h2.comp h1).measurable.aemeasurable
      hf.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine congrArg f (funext fun i => ?_)
  simp only [Function.comp_apply]
  cases e i <;> rfl

 
theorem pow_four_integral_le {f : Ω → ℝ} (hf : Integrable f P)
    (hf4 : Integrable (fun ω => f ω ^ 4) P) : (∫ ω, f ω ∂P) ^ 4 ≤ ∫ ω, f ω ^ 4 ∂P :=
  (Even.convexOn_pow (by decide : Even 4)).map_integral_le (continuous_pow 4).continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hf hf4

end CovarianceLoss.QuantilePosterior
