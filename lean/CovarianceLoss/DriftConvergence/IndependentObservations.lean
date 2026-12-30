import CovarianceLoss.DriftConvergence.ConditionalLaw
import CovarianceLoss.GaussianInterval.PrefixMartingale










namespace CovarianceLoss.DriftConvergence

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval
open scoped ENNReal

variable {Ω 𝓧 𝓨 𝓦 : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  [MeasurableSpace 𝓦] {μ : Measure Ω}

 
noncomputable def responseKernel (Q : Measure 𝓦) [SFinite Q] {Φ : 𝓧 × 𝓦 → 𝓨} (hΦ : Measurable Φ) :
    Kernel 𝓧 𝓨 where
  toFun x := Q.map fun w => Φ (x, w)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    have h1 (x : 𝓧) : (Q.map fun w => Φ (x, w)) s = Q (Prod.mk x ⁻¹' (Φ ⁻¹' s)) :=
      Measure.map_apply (hΦ.comp measurable_prodMk_left) hs
    simp only [h1]
    exact measurable_measure_prodMk_left (hΦ hs)

section Kernel

variable (Q : Measure 𝓦) [SFinite Q] {Φ : 𝓧 × 𝓦 → 𝓨} (hΦ : Measurable Φ)

theorem responseKernel_apply (x : 𝓧) :
    responseKernel Q hΦ x = Q.map fun w => Φ (x, w) := rfl

instance [IsProbabilityMeasure Q] : IsMarkovKernel (responseKernel Q hΦ) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Q.map fun w => Φ (x, w)))⟩

theorem lintegral_responseKernel {g : 𝓨 → ℝ≥0∞} (hg : Measurable g) (x : 𝓧) :
    ∫⁻ y, g y ∂(responseKernel Q hΦ x) = ∫⁻ w, g (Φ (x, w)) ∂Q :=
  lintegral_map hg (hΦ.comp measurable_prodMk_left)

theorem integrable_responseKernel_iff {F : Type*} [NormedAddCommGroup F] {g : 𝓨 → F}
    (hg : StronglyMeasurable g) (x : 𝓧) :
    Integrable g (responseKernel Q hΦ x) ↔ Integrable (fun w => g (Φ (x, w))) Q :=
  integrable_map_measure hg.aestronglyMeasurable (hΦ.comp measurable_prodMk_left).aemeasurable

theorem integral_responseKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : 𝓨 → F}
    (hg : StronglyMeasurable g) (x : 𝓧) :
    ∫ y, g y ∂(responseKernel Q hΦ x) = ∫ w, g (Φ (x, w)) ∂Q :=
  integral_map (hΦ.comp measurable_prodMk_left).aemeasurable hg.aestronglyMeasurable

 
theorem hasCondDistrib_response [SFinite μ] {Z : Ω → 𝓧} {W : Ω → 𝓦}
    (h : HasCondDistrib W Z (Kernel.const _ Q) μ) [IsProbabilityMeasure Q] :
    HasCondDistrib (fun ω => Φ (Z ω, W ω)) Z (responseKernel Q hΦ) μ where
  aemeasurable := h.aemeasurable_fst.prodMk (hΦ.comp_aemeasurable h.aemeasurable)
  map_eq := by
    have h1 : Measurable fun p : 𝓧 × 𝓦 => (p.1, Φ p) := measurable_fst.prodMk hΦ
    have h2 : μ.map (fun ω => (Z ω, Φ (Z ω, W ω))) =
        (μ.map fun ω => (Z ω, W ω)).map fun p : 𝓧 × 𝓦 => (p.1, Φ p) :=
      (AEMeasurable.map_map_of_aemeasurable h1.aemeasurable h.aemeasurable).symm
    rw [h2, h.map_eq]
    ext s hs
    rw [Measure.map_apply h1 hs, Measure.compProd_apply (h1 hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x => ?_
    have h3 : Measurable fun w => Φ (x, w) := hΦ.comp measurable_prodMk_left
    rw [Kernel.const_apply, responseKernel_apply, Measure.map_apply h3 (measurable_prodMk_left hs)]
    rfl

end Kernel

 
theorem meanResponse_responseKernel {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (Q : Measure 𝓦) [SFinite Q]
    {Φ : H × 𝓦 → H} (hΦ : Measurable Φ) (x : H) :
    meanResponse (responseKernel Q hΦ) x = ∫ w, Φ (x, w) ∂Q :=
  integral_responseKernel Q hΦ measurable_id.stronglyMeasurable x

variable {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
  {Φ : 𝓧 × E → 𝓨} (hΦ : Measurable Φ)

 
theorem hasResponseLaw_of_independent {x : (n : ℕ) → (Fin n → E) → 𝓧}
    (hx : ∀ n, Measurable (x n)) :
    HasResponseLaw (fun n ω => x n (samplePrefix n ω)) (fun n ω => Φ (x n (samplePrefix n ω), ω n))
      (fun _ => responseKernel P hΦ) (Measure.infinitePi fun _ : ℕ => P) := by
  intro n
  let G : (Fin n → E) → Fin (n + 1) → 𝓧 := fun z i =>
    x i fun j : Fin i => z (Fin.castLE (Nat.lt_succ_iff.1 i.2) j)
  have h1 : Measurable G :=
    Measurable.of_eval fun i => (hx i).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have h2 : Measurable fun z : (Fin n → E) × E => Φ (x n z.1, z.2) :=
    hΦ.comp (((hx n).comp measurable_fst).prodMk measurable_snd)
  have h3 := hasCondDistrib_response P h2 (hasCondDistrib_next P n)
  have h4 : responseKernel P h2 = ((responseKernel P hΦ).comap (fun p : Fin (n + 1) → 𝓧 =>
      p (Fin.last n)) (measurable_lastEntry n)).comap G h1 := rfl
  rw [h4] at h3
  exact h3.comp_right

end CovarianceLoss.DriftConvergence
