import CovarianceLoss.StickKernel

open MeasureTheory ProbabilityTheory CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

variable {H E : Type*} [MeasurableSpace H] [MeasurableSpace E] {A : Set E}

theorem combine_atom_mean (hA : MeasurableSet A) (w : ℝ) (m r : ProbabilityMeasure E) :
    (∫⁻ y, evaluation E (combine w m (atom y)) A ∂(r : Measure E)) =
      evaluation E (combine w m r) A := by
  change (∫⁻ y, ((1 - retained w) • Measure.dirac y + retained w • (m : Measure E)) A
    ∂(r : Measure E)) = ((1 - retained w) • (r : Measure E) + retained w • (m : Measure E)) A
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  rw [lintegral_add_right _ measurable_const,
    lintegral_const_mul _ ((show Measurable (1 : E → ℝ≥0∞) from measurable_const).indicator hA), lintegral_indicator_one hA,
    lintegral_const, measure_univ, mul_one]

abbrev PriorDraw (E : Type*) [MeasurableSpace E] :=
  ℝ × ProbabilityMeasure E × E × ProbabilityMeasure E

def beforeY (t : Draws E) : PriorDraw E := (t.1.1, t.2, t.1.2.1)

theorem measurable_beforeY : Measurable (beforeY (E := E)) :=
  measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.fst)

noncomputable def nextPair (u : PriorDraw E) : E × ProbabilityMeasure E :=
  (u.2.2.1, combine u.1 u.2.1 u.2.2.2)

theorem measurable_nextPair : Measurable (nextPair (E := E)) :=
  measurable_snd.snd.fst.prodMk
    (measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd.snd)

variable [StandardBorelSpace E] [Nonempty E]
  (q : Kernel H E) [IsMarkovKernel q] (K : Kernel (H × E) E) [IsMarkovKernel K]
  {s : ℝ} (hs : 0 < s)

theorem lintegral_draws (h : H) {f : Draws E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂draws q K s hs h) =
      ∫⁻ m, ∫⁻ w, ∫⁻ u, ∫⁻ y, f ((w, u, y), m) ∂evaluation E u.2
        ∂(q ⊗ₖ stickKernel 1 zero_lt_one K) h ∂betaKernel H s hs h ∂stickKernel s hs q h := by
  rw [draws, Kernel.lintegral_prod_symm _ _ _ hf]
  apply lintegral_congr
  intro m
  have hm : Measurable (fun z ↦ f (z, m)) := hf.comp measurable_prodMk_right
  rw [Kernel.lintegral_prod _ _ _ hm]
  apply lintegral_congr
  intro w
  have hw : Measurable (fun z ↦ f ((w, z), m)) := hm.comp measurable_prodMk_left
  rw [resample, Kernel.lintegral_compProd _ _ _ hw]
  rfl

theorem draws_project (h : H) (hA : MeasurableSet A) :
    Projects (draws q K s hs h) beforeY (fun t ↦ evaluation E (drawTriple t).1 A)
      (fun t ↦ evaluation E (nextPair (beforeY t)).2 A) := by
  intro f hf
  have hm := (evaluation E).measurable_coe hA
  have h₁ : Measurable (fun t ↦ f (beforeY t) * evaluation E (drawTriple t).1 A) :=
    (hf.comp measurable_beforeY).mul (hm.comp measurable_drawTriple.fst)
  have h₂ : Measurable (fun t ↦ f (beforeY t) * evaluation E (nextPair (beforeY t)).2 A) :=
    (hf.comp measurable_beforeY).mul (hm.comp (measurable_nextPair.comp measurable_beforeY).snd)
  rw [lintegral_draws q K hs h h₁, lintegral_draws q K hs h h₂]
  apply lintegral_congr
  intro m
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro u
  have hy : Measurable (fun y ↦ evaluation E (combine w m (atom y)) A) :=
    hm.comp (measurable_combine measurable_const measurable_const measurable_atom)
  change (∫⁻ y, f (w, m, u) * evaluation E (combine w m (atom y)) A ∂(u.2 : Measure E)) =
    ∫⁻ _ : E, f (w, m, u) * evaluation E (combine w m u.2) A ∂(u.2 : Measure E)
  rw [lintegral_const_mul _ hy, combine_atom_mean hA, lintegral_const, measure_univ, mul_one]

theorem draws_condExp (h : H) (hA : MeasurableSet A) :
    (fun t : Draws E ↦ (evaluation E (nextPair (beforeY t)).2 A).toReal) =ᵐ[draws q K s hs h]
      (draws q K s hs h)[fun t ↦ (evaluation E (drawTriple t).1 A).toReal |
        MeasurableSpace.comap (beforeY (E := E)) inferInstance] :=
  Projects.condExp (P := draws q K s hs h) (X := beforeY)
    (U := fun t ↦ evaluation E (drawTriple t).1 A) (v := fun u ↦ evaluation E (nextPair u).2 A)
    (draws_project q K hs h hA) measurable_beforeY
    (((evaluation E).measurable_coe hA).comp measurable_drawTriple.fst)
    (((evaluation E).measurable_coe hA).comp measurable_nextPair.snd)
    (fun t ↦ prob_le_one (evaluation E) A (drawTriple t).1)
    (fun u ↦ prob_le_one (evaluation E) A (nextPair u).2)

theorem oneStep_mean : OneStepMean (oneStep q K s hs) := by
  intro h A hA
  have hm := (evaluation E).measurable_coe hA
  refine Projects.condExp (P := oneStep q K s hs h) (X := Prod.snd)
    (v := fun u : E × ProbabilityMeasure E ↦ evaluation E u.2 A)
    (U := fun t ↦ evaluation E t.1 A) ?_ measurable_snd
    (hm.comp measurable_fst) (hm.comp measurable_snd)
    (fun t ↦ prob_le_one (evaluation E) A t.1) (fun u ↦ prob_le_one (evaluation E) A u.2)
  intro f hf
  have h₁ : Measurable (fun t : Triple E ↦ f t.2 * evaluation E t.1 A) :=
    (hf.comp measurable_snd).mul (hm.comp measurable_fst)
  have h₂ : Measurable (fun t : Triple E ↦ f t.2 * evaluation E t.2.2 A) :=
    (hf.comp measurable_snd).mul (hm.comp measurable_snd.snd)
  change (∫⁻ t, f t.2 * evaluation E t.1 A ∂(draws q K s hs).map drawTriple h) =
    ∫⁻ t, f t.2 * evaluation E t.2.2 A ∂(draws q K s hs).map drawTriple h
  rw [Kernel.lintegral_map _ measurable_drawTriple h h₁,
    Kernel.lintegral_map _ measurable_drawTriple h h₂]
  exact draws_project q K hs h hA (f ∘ nextPair) (hf.comp measurable_nextPair)

end CovarianceLoss.Dirichlet
