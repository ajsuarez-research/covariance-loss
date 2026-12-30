import CovarianceLoss.StickProjection

open MeasureTheory ProbabilityTheory CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

section Update

variable {H E : Type*} [MeasurableSpace H] [MeasurableSpace E]

noncomputable def blend (t : ProbabilityMeasure E × ℝ × ProbabilityMeasure E) :
    ProbabilityMeasure E := combine t.2.1 t.2.2 t.1

theorem measurable_blend : Measurable (blend (E := E)) :=
  measurable_combine measurable_snd.fst measurable_snd.snd measurable_fst

noncomputable def updateLaw (s : ℝ) (hs : 0 < s) (q p : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] : Measure (ProbabilityMeasure E) :=
  ((stickLaw 1 zero_lt_one p).prod ((betaMeasure s 1).prod (stickLaw s hs q))).map blend

variable [StandardBorelSpace E] [Nonempty E]
  (q : Kernel H E) [IsMarkovKernel q] (K : Kernel (H × E) E) [IsMarkovKernel K]
  {s : ℝ} (hs : 0 < s)

noncomputable def updated (s : ℝ) (hs : 0 < s) : Kernel (H × E) (ProbabilityMeasure E) :=
  (stickKernel 1 zero_lt_one K ×ₖ
    (betaKernel (H × E) s hs ×ₖ (stickKernel s hs q).comap Prod.fst measurable_fst)).map blend

instance updated_markov : IsMarkovKernel (updated q K s hs) :=
  Kernel.IsMarkovKernel.map _ measurable_blend

theorem updated_apply (h : H) (x : E) :
    updated q K s hs (h, x) = updateLaw s hs (q h) (K (h, x)) := by
  rw [updated, Kernel.map_apply _ measurable_blend, Kernel.prod_apply, Kernel.prod_apply]
  rfl

theorem draws_forgetY :
    (draws q K s hs).map (Prod.map (Prod.map id Prod.fst) id) =
      (betaKernel H s hs ×ₖ (q ⊗ₖ stickKernel 1 zero_lt_one K)) ×ₖ stickKernel s hs q := by
  have hm : Measurable (Prod.map (id : ℝ → ℝ) (Prod.fst : (E × ProbabilityMeasure E) × E →
      E × ProbabilityMeasure E)) := measurable_fst.prodMk measurable_snd.fst
  rw [draws, ← Kernel.map_prod_map _ _ hm measurable_id,
    ← Kernel.map_prod_map _ _ measurable_id measurable_fst, ← Kernel.fst_eq, resample,
    Kernel.fst_compProd, Kernel.map_id, Kernel.map_id]

theorem oneStep_snd : (oneStep q K s hs).snd = q ⊗ₖ updated q K s hs := by
  let b := fun t : (ℝ × E × ProbabilityMeasure E) × ProbabilityMeasure E ↦
    (t.1.2.1, combine t.1.1 t.2 t.1.2.2)
  have hb : Measurable b := measurable_fst.snd.fst.prodMk
    (measurable_combine measurable_fst.fst measurable_snd measurable_fst.snd.snd)
  have ht : Measurable (Prod.map (Prod.map (id : ℝ → ℝ)
      (Prod.fst : (E × ProbabilityMeasure E) × E → E × ProbabilityMeasure E))
      (id : ProbabilityMeasure E → ProbabilityMeasure E)) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd
  rw [Kernel.snd_eq, oneStep, ← Kernel.map_comp_right _ measurable_drawTriple measurable_snd]
  change (draws q K s hs).map (b ∘ Prod.map (Prod.map id Prod.fst) id) = _
  rw [Kernel.map_comp_right _ ht hb, draws_forgetY]
  apply Kernel.ext_fun
  intro h f hf
  have hg : Measurable (fun t ↦ f (b t)) := hf.comp hb
  have hg₁ := hg.lintegral_prod_right' (ν := stickKernel s hs q h)
  have hg₂ := hg₁.lintegral_prod_left' (μ := betaKernel H s hs h)
  rw [Kernel.lintegral_map _ hb _ hf, Kernel.lintegral_prod _ _ _ hg,
    Kernel.lintegral_prod_symm _ _ _ hg₁, Kernel.lintegral_compProd _ _ _ hg₂,
    Kernel.lintegral_compProd _ _ _ hf]
  apply lintegral_congr
  intro x
  have hf' : Measurable (fun p ↦ f (x, p)) := hf.comp measurable_prodMk_left
  have hr : Measurable (fun t ↦ f (x, blend t)) := hf'.comp measurable_blend
  rw [updated, Kernel.lintegral_map _ measurable_blend _ hf', Kernel.lintegral_prod _ _ _ hr]
  apply lintegral_congr
  intro r
  have hw : Measurable (fun t ↦ f (x, blend (r, t))) := hr.comp measurable_prodMk_left
  rw [Kernel.lintegral_prod _ _ _ hw]
  rfl

theorem oneStep_snd_of_updateLaw {J : Type*} [MeasurableSpace J]
    {T : H × E → J} (hT : Measurable T) (q' : Kernel J E) [IsMarkovKernel q']
    {u : ℝ} (hu : 0 < u)
    (huq : ∀ h x, updateLaw s hs (q h) (K (h, x)) = stickLaw u hu (q' (T (h, x)))) :
    (oneStep q K s hs).snd = q ⊗ₖ (stickKernel u hu q').comap T hT := by
  rw [oneStep_snd]
  congr 1
  apply Kernel.ext
  rintro ⟨h, x⟩
  rw [updated_apply, Kernel.comap_apply, stickKernel_apply, huq]

end Update

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E]

theorem initialMeasure_beta (ρ : (k : ℕ) → Kernel (History H E k) (Triple E))
    [∀ k, IsMarkovKernel (ρ k)] {s : ℝ} (hs : 0 < s)
    (q : Kernel (History H E 0) E) [IsMarkovKernel q] (h : H) :
    HilbertCoupling.BetaMarginals (coupling ρ (stickKernel s hs q) h) (initialMeasure H E)
      (q (start h)) s := by
  intro A hA
  have hm : Measurable fun p : ProbabilityMeasure E ↦ (evaluation E p).real A :=
    ((evaluation E).measurable_coe hA).ennreal_toReal
  change (pathLaw ρ (stickKernel s hs q) h).map
    ((fun p ↦ (evaluation E p).real A) ∘ latent 0) = _
  rw [← Measure.map_map hm (measurable_latent 0), path_initial_latent, stickKernel_apply]
  exact stickLaw_beta hs (q (start h)) A hA

end CovarianceLoss.Dirichlet
