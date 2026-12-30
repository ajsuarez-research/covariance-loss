import Mathlib.Probability.HasCondDistrib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.JointPath

variable {Ω H J E S B : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  [MeasurableSpace J] [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace B]
  {P : Measure Ω}

theorem joint_conditional {X : Ω → H} {Y : Ω → S} {Z : Ω → B}
    {ν : Kernel H S} {κ : Kernel (H × S) B}
    (hY : HasCondDistrib Y X ν P) (hZ : HasCondDistrib Z (fun ω ↦ (X ω, Y ω)) κ P) :
    HasCondDistrib (fun ω ↦ (Y ω, Z ω)) X (ν ⊗ₖ κ) P := by
  have h := hZ.aemeasurable
  refine ⟨h.fst.fst.prodMk (h.fst.snd.prodMk h.snd), ?_⟩
  rw [← MeasurableEquiv.prodAssoc.symm.map_measurableEquiv_injective.eq_iff,
    Measure.compProd_assoc, ← hY.map_eq, ← hZ.map_eq,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (h.fst.fst.prodMk (h.fst.snd.prodMk h.snd))]
  rfl

variable [IsProbabilityMeasure P]

theorem test_conditional {X : Ω → H} {Y : Ω → S} {ν : Kernel H S}
    [IsSFiniteKernel ν] (h : HasCondDistrib Y X ν P)
    {f : H × S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ m, f (X ω, m) ∂ν (X ω) ∂P := by
  rw [HasLaw.lintegral_comp h hf.aemeasurable, Measure.lintegral_compProd hf,
    lintegral_map' (hf.lintegral_kernel_prod_right' (κ := ν)).aemeasurable h.aemeasurable_fst]

def Projects (P : Measure Ω) (X : Ω → H) (U V : Ω → ℝ≥0∞) : Prop :=
  ∀ f : H → ℝ≥0∞, Measurable f →
    ∫⁻ ω, f (X ω) * U ω ∂P = ∫⁻ ω, f (X ω) * V ω ∂P

theorem project_after_draw {X : Ω → H} {Y : Ω → S} {Z : Ω → B}
    {κ : Kernel H B} [IsMarkovKernel κ]
    (hZ : HasCondDistrib Z (fun ω ↦ (X ω, Y ω)) (κ.comap (Prod.fst : H × S → H) (by fun_prop)) P)
    {u : S → ℝ≥0∞} {v : H → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (h : Projects P X (u ∘ Y) (v ∘ X)) :
    Projects P (fun ω ↦ (X ω, Z ω)) (u ∘ Y) (v ∘ X) := by
  intro f hf
  have h₁ := test_conditional hZ
    (f := fun p ↦ f (p.1.1, p.2) * u p.1.2) (by fun_prop)
  have h₂ := test_conditional (HasCondDistrib.comp_right hZ)
    (f := fun p ↦ f p * v p.1) (by fun_prop)
  simp only [Function.comp_apply, Kernel.comap_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]
  simp_rw [lintegral_mul_const _ (show Measurable (fun b ↦ f (_, b)) from hf.comp measurable_prodMk_left)]
  exact h _ (hf.lintegral_kernel_prod_right' (κ := κ))

variable [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace E] [Nonempty E]
  {ν : Kernel H S} {q : Kernel H E} {ν' : Kernel J S}
  [IsMarkovKernel q] [IsMarkovKernel ν']
  {ρ : Kernel H (S × E × S)} [IsMarkovKernel ρ]
  {a : H × E → J} {X : Ω → H} {M₀ M M' : Ω → S} {Y : Ω → E}

theorem transition_law (ha : Measurable a) (hν : ρ.fst = ν)
    (hq : ρ.snd = q ⊗ₖ ν'.comap a ha) (hM : HasCondDistrib M X ν P)
    (hstep : HasCondDistrib (fun ω ↦ (Y ω, M' ω)) (fun ω ↦ ((X ω, M ω), M₀ ω))
      (ρ.condKernel.comap (Prod.fst : (H × S) × S → H × S) (by fun_prop)) P) :
    HasCondDistrib (fun ω ↦ (M ω, Y ω, M' ω)) X ρ P ∧
    HasCondDistrib Y X q P ∧ HasCondDistrib M' (fun ω ↦ a (X ω, Y ω)) ν' P := by
  have hd : ν ⊗ₖ ρ.condKernel = ρ := by rw [← hν, ρ.disintegrate]
  have hc := joint_conditional hM (HasCondDistrib.comp_right hstep)
  rw [hd] at hc
  have hs := hc.snd
  rw [hq] at hs
  refine ⟨hc, ?_, (HasCondDistrib.of_compProd hs).comp_right⟩
  simpa only [Kernel.fst_compProd] using hs.fst

def Barycentric (ρ : Kernel H (S × E × S)) (u : S → ℝ≥0∞) : Prop :=
  ∀ h, Projects (ρ h) Prod.snd (fun z ↦ u z.1) (fun z ↦ u z.2.2)

theorem transition_project (ha : Measurable a) {u : S → ℝ≥0∞} (hu : Measurable u)
    (hb : Barycentric ρ u)
    (hp : Projects P (fun ω ↦ (X ω, M ω)) (u ∘ M₀) (u ∘ M))
    (hstep : HasCondDistrib (fun ω ↦ (Y ω, M' ω)) (fun ω ↦ ((X ω, M ω), M₀ ω))
      (ρ.condKernel.comap (Prod.fst : (H × S) × S → H × S) (by fun_prop)) P)
    (hc : HasCondDistrib (fun ω ↦ (M ω, Y ω, M' ω)) X ρ P) :
    Projects P (fun ω ↦ (a (X ω, Y ω), M' ω)) (u ∘ M₀) (u ∘ M') := by
  intro f hf
  have he := project_after_draw hstep hu (v := fun z ↦ u z.2) (by fun_prop) hp
    (fun z ↦ f (a (z.1.1, z.2.1), z.2.2)) (by fun_prop)
  refine he.trans ?_
  let g : H × (S × E × S) → ℝ≥0∞ := fun z ↦ f (a (z.1, z.2.2.1), z.2.2.2)
  have hg : Measurable g := by unfold g; fun_prop
  refine (test_conditional hc (f := fun z ↦ g z * u z.2.1) (by fun_prop)).trans ?_
  refine Eq.trans ?_ (test_conditional hc (f := fun z ↦ g z * u z.2.2.2) (by fun_prop)).symm
  exact lintegral_congr fun ω ↦ hb (X ω) (fun z ↦ f (a (X ω, z.1), z.2)) (by fun_prop)

end CovarianceLoss.JointPath
