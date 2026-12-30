import CovarianceLoss.StickMarginals
import CovarianceLoss.JointPath.Coupling

open MeasureTheory ProbabilityTheory CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

variable {H E : Type*} [MeasurableSpace H] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] {s : ℝ}

noncomputable def stickKernel (s : ℝ) (hs : 0 < s) (q : Kernel H E) [IsMarkovKernel q] :
    Kernel H (ProbabilityMeasure E) :=
  (show Kernel (ProbabilityMeasure E) (ProbabilityMeasure E) from
    ⟨fun p ↦ stickLaw s hs (p : Measure E), measurable_stickLaw (E := E) hs⟩).comap
    (fun h ↦ ⟨q h, inferInstance⟩) q.measurable.subtype_mk

instance stickKernel_markov (s : ℝ) (hs : 0 < s) (q : Kernel H E) [IsMarkovKernel q] :
    IsMarkovKernel (stickKernel s hs q) :=
  ⟨fun h ↦ show IsProbabilityMeasure (stickLaw s hs (q h)) from inferInstance⟩

theorem stickKernel_apply (hs : 0 < s) (q : Kernel H E) [IsMarkovKernel q] (h : H) :
    stickKernel s hs q h = stickLaw s hs (q h) := rfl

theorem stickKernel_mean (hs : 0 < s) (q : Kernel H E) [IsMarkovKernel q] :
    evaluation E ∘ₖ stickKernel s hs q = q :=
  mixture_mean fun h _ hA ↦ cell_mean hs (q h) hA

noncomputable def betaKernel (H : Type*) [MeasurableSpace H] (s : ℝ) (_hs : 0 < s) :
    Kernel H ℝ := Kernel.const H (betaMeasure s 1)

instance betaKernel_markov (s : ℝ) (hs : 0 < s) : IsMarkovKernel (betaKernel H s hs) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  unfold betaKernel
  infer_instance

variable (q : Kernel H E) [IsMarkovKernel q] (K : Kernel (H × E) E) [IsMarkovKernel K]

noncomputable def resample : Kernel H ((E × ProbabilityMeasure E) × E) :=
  (q ⊗ₖ stickKernel 1 zero_lt_one K) ⊗ₖ
    (evaluation E).comap (fun z ↦ z.2.2) measurable_snd.snd

instance resample_markov : IsMarkovKernel (resample q K) := by
  unfold resample
  infer_instance

theorem resample_snd : (resample q K).snd = (q ⊗ₖ K).snd := by
  ext h A hA
  rw [resample, Kernel.snd_apply, Kernel.snd_apply, Measure.map_apply measurable_snd hA,
    Measure.map_apply measurable_snd hA, Kernel.compProd_apply (measurable_snd hA) _ _ _,
    Kernel.compProd_apply (measurable_snd hA) q K h]
  change (∫⁻ t, evaluation E t.2 A ∂(q ⊗ₖ stickKernel 1 zero_lt_one K) h) =
    ∫⁻ x, K (h, x) A ∂q h
  rw [Kernel.lintegral_compProd q _ h (f := fun t ↦ evaluation E t.2 A)
    (((evaluation E).measurable_coe hA).comp measurable_snd)]
  apply lintegral_congr
  intro x
  exact (Kernel.comp_apply' (evaluation E) (stickKernel 1 zero_lt_one K) (h, x) hA).symm.trans
    (by rw [stickKernel_mean])

abbrev Draws (E : Type*) [MeasurableSpace E] :=
  (ℝ × (E × ProbabilityMeasure E) × E) × ProbabilityMeasure E

noncomputable def draws (s : ℝ) (hs : 0 < s) : Kernel H (Draws E) :=
  (betaKernel H s hs ×ₖ resample q K) ×ₖ stickKernel s hs q

instance draws_markov (hs : 0 < s) : IsMarkovKernel (draws q K s hs) := by
  unfold draws
  infer_instance

def forgetAux (t : Draws E) : (ℝ × E) × ProbabilityMeasure E := ((t.1.1, t.1.2.2), t.2)

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_forgetAux : Measurable (forgetAux (E := E)) :=
  (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd

theorem draws_forgetAux (hs : 0 < s) (hinv : (q ⊗ₖ K).snd = q) :
    (draws q K s hs).map forgetAux = (betaKernel H s hs ×ₖ q) ×ₖ stickKernel s hs q := by
  have hl : (resample q K).map Prod.snd = q := by
    rw [← Kernel.snd_eq, resample_snd, hinv]
  have hm : Measurable (Prod.map (id : ℝ → ℝ) (Prod.snd : (E × ProbabilityMeasure E) × E → E)) :=
    measurable_fst.prodMk measurable_snd.snd
  change ((betaKernel H s hs ×ₖ resample q K) ×ₖ stickKernel s hs q).map
    (Prod.map (Prod.map id Prod.snd) id) = _
  rw [← Kernel.map_prod_map _ _ hm measurable_id,
    ← Kernel.map_prod_map _ _ measurable_id measurable_snd, hl, Kernel.map_id, Kernel.map_id]

noncomputable def drawTriple (t : Draws E) : Triple E :=
  (refresh (forgetAux t), t.1.2.1.1, combine t.1.1 t.2 t.1.2.1.2)

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_drawTriple : Measurable (drawTriple (E := E)) :=
  (measurable_refresh.comp measurable_forgetAux).prodMk
    (measurable_fst.snd.fst.fst.prodMk
      (measurable_combine measurable_fst.fst measurable_snd measurable_fst.snd.fst.snd))

noncomputable def oneStep (s : ℝ) (hs : 0 < s) : Kernel H (Triple E) :=
  (draws q K s hs).map drawTriple

instance oneStep_markov (hs : 0 < s) : IsMarkovKernel (oneStep q K s hs) :=
  Kernel.IsMarkovKernel.map _ measurable_drawTriple

theorem oneStep_fst (hs : 0 < s) (hinv : (q ⊗ₖ K).snd = q) :
    (oneStep q K s hs).fst = stickKernel s hs q := by
  rw [Kernel.fst_eq, oneStep]
  rw [← Kernel.map_comp_right _ measurable_drawTriple measurable_fst]
  change (draws q K s hs).map (refresh ∘ forgetAux) = _
  rw [Kernel.map_comp_right _ measurable_forgetAux measurable_refresh, draws_forgetAux q K hs hinv]
  ext1 h
  rw [Kernel.map_apply _ measurable_refresh, Kernel.prod_apply, Kernel.prod_apply]
  exact stickLaw_refresh hs (q h)

end CovarianceLoss.Dirichlet
