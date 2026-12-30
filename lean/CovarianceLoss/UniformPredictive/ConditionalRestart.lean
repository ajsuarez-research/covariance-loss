import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.HasCondDistrib











namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {κ : Kernel X Ω}
  [IsMarkovKernel κ]

 
theorem lintegral_restart (hU : Measurable U) (hκ : HasCondDistrib id U κ P) {G : X × Ω → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, ∫⁻ ω, G (x, ω) ∂κ x ∂P.map U = ∫⁻ ω, G (U ω, ω) ∂P := by
  rw [← Measure.lintegral_compProd hG, ← hκ.map_eq, lintegral_map hG (hU.prodMk measurable_id)]
  rfl

 
theorem ae_ae_restart (hκ : HasCondDistrib id U κ P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ x ∂P.map U, ∀ᵐ ω ∂κ x, p ω := by
  obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ z ∂(P.map U ⊗ₘ κ), z.2 ∉ S := by
    rw [← hκ.map_eq]
    refine (ae_map_iff hκ.aemeasurable (measurable_snd hSm).compl).2 ?_
    exact measure_eq_zero_iff_ae_notMem.1 hS0
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with x hx
  filter_upwards [hx] with ω hω
  by_contra h2
  exact hω (hS h2)

 
theorem ae_eq_restart [MeasurableEq X] (hU : Measurable U)
    (hκ : HasCondDistrib id U κ P) : ∀ᵐ x ∂P.map U, ∀ᵐ ω ∂κ x, U ω = x := by
  refine Measure.ae_ae_of_ae_compProd (p := fun z : X × Ω => U z.2 = z.1) ?_
  rw [← hκ.map_eq]
  exact (ae_map_iff hκ.aemeasurable (measurableSet_eq_fun (hU.comp measurable_snd)
    measurable_fst)).2 (ae_of_all _ fun ω => rfl)



theorem ae_hasCondDistrib_restart [MeasurableSpace.CountableOrCountablyGenerated X (Y × Z)]
    {W : Ω → Y} {V : Ω → Z} {g : Y → X} {R : Kernel Y Z} [IsMarkovKernel R] (hg : Measurable g)
    (hU : ∀ ω, U ω = g (W ω)) (hW : Measurable W) (hV : Measurable V)
    (h : HasCondDistrib V W R P) (hκ : HasCondDistrib id U κ P) :
    ∀ᵐ x ∂P.map U, HasCondDistrib V W R (κ x) := by
  have hUm : Measurable U := (funext hU : U = fun ω => g (W ω)) ▸ hg.comp hW
  have hWV : Measurable fun ω => (W ω, V ω) := hW.prodMk hV
  have h1 : P.map U ⊗ₘ κ.map (fun ω => (W ω, V ω)) =
      P.map U ⊗ₘ (κ.map W ⊗ₖ Kernel.prodMkLeft X R) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hF2 : Measurable fun p : (X × Y) × Z => F (p.1.1, (p.1.2, p.2)) := by fun_prop
    have hF3 : Measurable fun p : X × Y => ∫⁻ z, F (p.1, (p.2, z)) ∂R p.2 :=
      hF2.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft X R)
    have e1 (x : X) : ∫⁻ p, F (x, p) ∂(κ.map fun ω => (W ω, V ω)) x =
        ∫⁻ ω, F (x, (W ω, V ω)) ∂κ x := by
      rw [Kernel.map_apply _ hWV, lintegral_map (by fun_prop) hWV]
    have e2 (x : X) : ∫⁻ p, F (x, p) ∂(κ.map W ⊗ₖ Kernel.prodMkLeft X R) x =
        ∫⁻ ω, ∫⁻ z, F (x, (W ω, z)) ∂R (W ω) ∂κ x := by
      rw [Kernel.lintegral_compProd _ _ _ (by fun_prop), Kernel.map_apply _ hW]
      simp only [Kernel.prodMkLeft_apply]
      exact lintegral_map (hF3.comp measurable_prodMk_left) hW
    have e3 : ∫⁻ ω, ∫⁻ z, F (g (W ω), (W ω, z)) ∂R (W ω) ∂P =
        ∫⁻ ω, F (g (W ω), (W ω, V ω)) ∂P := by
      have hF4 : Measurable fun p : Y × Z => F (g p.1, p) := by fun_prop
      have h2 := lintegral_map (μ := P) hF4 hWV
      rw [h.map_eq, Measure.lintegral_compProd hF4, lintegral_map
        (hF4.lintegral_kernel_prod_right' (κ := R)) hW] at h2
      exact h2
    rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hF]
    simp only [e1, e2]
    rw [lintegral_restart hUm hκ (G := fun p => F (p.1, (W p.2, V p.2))) (by fun_prop),
      lintegral_restart hUm hκ (G := fun p => ∫⁻ z, F (p.1, (W p.2, z)) ∂R (W p.2))
        (hF3.comp (measurable_fst.prodMk (hW.comp measurable_snd)))]
    simp only [hU]
    exact e3.symm
  filter_upwards [Kernel.ae_eq_of_compProd_eq h1] with x hx
  refine ⟨hWV.aemeasurable, ?_⟩
  have h2 := hx
  rw [Kernel.map_apply _ hWV, Kernel.compProd_apply_eq_compProd_sectR, Kernel.map_apply _ hW] at h2
  exact h2

end CovarianceLoss.UniformPredictive
