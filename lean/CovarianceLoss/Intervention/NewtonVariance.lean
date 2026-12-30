import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Intervention.HuntLemma
import CovarianceLoss.Intervention.NewtonLatent















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped Topology ENNReal

universe u

section Observation

variable {X : Type*} {Θ E : Type u} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace E]

theorem lintegral_observationLaw (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ) (x : X)
    {g : E × Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂(observationLaw F H x) = ∫⁻ θ, ∫⁻ y, g (y, θ) ∂(F θ) ∂(H x) := by
  rw [observationLaw_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  exact lintegral_congr fun θ => Kernel.lintegral_prod_id hg F θ

theorem snd_observationLaw (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ) :
    (observationLaw F H).snd = H := by
  rw [observationLaw, Kernel.snd_comp, Kernel.snd_prod, Kernel.id_comp]

variable {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Kernel Θ E} [IsMarkovKernel F] {H : Kernel X Θ} [IsMarkovKernel H] {Z : Ω → X}
  {V : Ω → E × Θ}

 
theorem hasCondDistrib_observation (h : HasCondDistrib V Z (observationLaw F H) M) :
    HasCondDistrib (fun ω => (V ω).1) Z (F ∘ₖ H) M := by
  rw [← fst_observationLaw F H]
  exact h.fst

 
theorem hasCondDistrib_parameter (h : HasCondDistrib V Z (observationLaw F H) M) :
    HasCondDistrib (fun ω => (V ω).2) Z H M := by
  have h1 := h.snd
  rwa [snd_observationLaw] at h1

variable [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E]

 
theorem hasCondDistrib_posterior (h : HasCondDistrib V Z (observationLaw F H) M) :
    HasCondDistrib (fun ω => (V ω).2) (fun ω => (Z ω, (V ω).1)) (posteriorKernel F H) M := by
  refine HasCondDistrib.of_compProd (κ := F ∘ₖ H) ?_
  rw [compProd_posteriorKernel]
  exact h

 
noncomputable def posteriorVariance (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ)
    [IsMarkovKernel H] (ψ : Θ → ℝ) (x : X) : ℝ :=
  Var[fun y => ∫ θ, ψ θ ∂(posteriorKernel F H (x, y)); (F ∘ₖ H) x]

theorem posteriorVariance_eq (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ)
    [IsMarkovKernel H] {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ θ, |ψ θ| ≤ B) (x : X) :
    posteriorVariance F H ψ x =
      (∫ y, (∫ θ, ψ θ ∂(posteriorKernel F H (x, y))) ^ 2 ∂((F ∘ₖ H) x)) -
        (∫ y, ∫ θ, ψ θ ∂(posteriorKernel F H (x, y)) ∂((F ∘ₖ H) x)) ^ 2 :=
  variance_eq_sub (memLp_two_of_abs_le (q := (F ∘ₖ H) x)
    ((hψ.stronglyMeasurable.integral_kernel (κ := posteriorKernel F H)).measurable.comp
      (measurable_prodMk_left (x := x))) fun _ => abs_integral_le_of_abs_le hB)

theorem measurable_posteriorVariance (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ)
    [IsMarkovKernel H] {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ θ, |ψ θ| ≤ B) :
    Measurable (posteriorVariance F H ψ) := by
  have hg : StronglyMeasurable fun q : X × E => ∫ θ, ψ θ ∂(posteriorKernel F H q) :=
    hψ.stronglyMeasurable.integral_kernel (κ := posteriorKernel F H)
  rw [show posteriorVariance F H ψ = _ from funext (posteriorVariance_eq F H hψ hB)]
  exact ((hg.pow 2).integral_kernel_prod_right' (κ := F ∘ₖ H)).measurable.sub
    ((hg.integral_kernel_prod_right' (κ := F ∘ₖ H)).measurable.pow_const 2)

theorem abs_posteriorVariance_le (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ)
    [IsMarkovKernel H] {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ θ, |ψ θ| ≤ B) (x : X) :
    |posteriorVariance F H ψ x| ≤ B ^ 2 := by
  rw [posteriorVariance, abs_of_nonneg (variance_nonneg _ _)]
  exact GaussianInterval.variance_le_sq_of_abs_le
    ((hψ.stronglyMeasurable.integral_kernel (κ := posteriorKernel F H)).measurable.comp
      (measurable_prodMk_left (x := x))) fun _ => abs_integral_le_of_abs_le hB

end Observation

section Extended

variable {Θ E : Type u} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ)
  [IsProbabilityMeasure H₀] {a : ℝ} (ha : 0 ≤ a)

 
noncomputable def extendedLaw : Measure ((ℕ → E) × (E × Θ)) :=
  (newtonRule F H₀ ha).workingLaw ⊗ₘ observationLaw F (newtonLimit F H₀ ha)

instance : IsProbabilityMeasure (extendedLaw F H₀ ha) := by
  unfold extendedLaw
  infer_instance

theorem map_fst_extendedLaw :
    (extendedLaw F H₀ ha).map Prod.fst = (newtonRule F H₀ ha).workingLaw :=
  Measure.fst_compProd _ _



theorem hasCondDistrib_extended : HasCondDistrib Prod.snd Prod.fst
    (observationLaw F (newtonLimit F H₀ ha)) (extendedLaw F H₀ ha) := by
  refine ⟨(measurable_fst.prodMk measurable_snd).aemeasurable, ?_⟩
  rw [map_fst_extendedLaw]
  exact Measure.map_id



theorem hasCondDistrib_extended_prefix (n : ℕ) :
    HasCondDistrib Prod.snd (fun p : (ℕ → E) × (E × Θ) => samplePrefix n p.1)
      (observationLaw F (newtonMixing F H₀ ha n)) (extendedLaw F H₀ ha) := by
  have hm : Measurable fun p : (ℕ → E) × (E × Θ) => samplePrefix n p.1 :=
    (measurable_samplePrefix n).comp measurable_fst
  have h1 : (extendedLaw F H₀ ha).map (fun p => samplePrefix n p.1) =
      (newtonRule F H₀ ha).workingLaw.map (samplePrefix n) := by
    rw [← map_fst_extendedLaw, Measure.map_map (measurable_samplePrefix n) measurable_fst]
    rfl
  refine ⟨(hm.prodMk measurable_snd).aemeasurable, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : (Fin n → E) × Θ → ℝ≥0∞, u = fun q => ∫⁻ y, g (q.1, (y, q.2)) ∂(F q.2) :=
    ⟨_, rfl⟩
  have hg1 : Measurable fun r : ((Fin n → E) × Θ) × E => g (r.1.1, (r.2, r.1.2)) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hum : Measurable u := by
    rw [hu]
    exact hg1.lintegral_kernel_prod_right' (κ := F.comap Prod.snd measurable_snd)
  have h2 : Measurable fun p : (ℕ → E) × (E × Θ) => g (samplePrefix n p.1, p.2) :=
    hg.comp (hm.prodMk measurable_snd)
  have h3 : Measurable fun q : (ℕ → E) × Θ => u (Prod.map (samplePrefix n) id q) :=
    hum.comp ((measurable_samplePrefix n).prodMap measurable_id)
  rw [lintegral_map hg (hm.prodMk measurable_snd), h1, Measure.lintegral_compProd hg, extendedLaw,
    Measure.lintegral_compProd h2]
  have h4 (x : Fin n → E) : ∫⁻ q, g (x, q) ∂(observationLaw F (newtonMixing F H₀ ha n) x) =
      ∫⁻ θ, u (x, θ) ∂(newtonMixing F H₀ ha n x) := by
    rw [hu]
    exact lintegral_observationLaw F _ x (g := fun q => g (x, q)) (hg.comp measurable_prodMk_left)
  have h5 (ω : ℕ → E) : ∫⁻ q, g (samplePrefix n ω, q)
      ∂(observationLaw F (newtonLimit F H₀ ha) ω) =
        ∫⁻ θ, u (Prod.map (samplePrefix n) id (ω, θ)) ∂(newtonLimit F H₀ ha ω) := by
    rw [hu]
    exact lintegral_observationLaw F _ ω (g := fun q => g (samplePrefix n ω, q))
      (hg.comp measurable_prodMk_left)
  simp only [h4, h5]
  rw [← Measure.lintegral_compProd h3, ← Measure.lintegral_compProd hum,
    ← map_compProd_newtonLimit, lintegral_map hum
      ((measurable_samplePrefix n).prodMap measurable_id)]

 
def pathFiltration (Θ E : Type u) [MeasurableSpace Θ] [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → E) × (E × Θ))) where
  seq n := MeasurableSpace.comap (fun p => samplePrefix n p.1) inferInstance
  mono' m n h := by
    have h1 := MeasurableSpace.comap_mono (g := (Prod.fst : (ℕ → E) × (E × Θ) → ℕ → E))
      ((prefixFiltration E).mono h)
    exact (MeasurableSpace.comap_comp.symm.le.trans h1).trans MeasurableSpace.comap_comp.le
  le' n := ((measurable_samplePrefix n).comp measurable_fst).comap_le

 
def pairFiltration (Θ E : Type u) [MeasurableSpace Θ] [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → E) × (E × Θ))) :=
  pathFiltration Θ E ⊔ Filtration.const ℕ (MeasurableSpace.comap (fun p => p.2.1) inferInstance)
    (measurable_fst.comp measurable_snd).comap_le

omit [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E] [Nonempty E] in
theorem pairFiltration_apply (n : ℕ) : pairFiltration Θ E n =
    MeasurableSpace.comap (fun p => (samplePrefix n p.1, p.2.1)) inferInstance :=
  (MeasurableSpace.comap_prodMk _ _).symm

omit [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E] [Nonempty E] in
theorem iSup_pathFiltration : (⨆ n, pathFiltration Θ E n) =
    MeasurableSpace.comap (Prod.fst : (ℕ → E) × (E × Θ) → ℕ → E) inferInstance := by
  have h1 := congrArg (MeasurableSpace.comap (Prod.fst : (ℕ → E) × (E × Θ) → ℕ → E))
    (Agreement.Probability.iSup_prefixFiltration E)
  rw [MeasurableSpace.comap_iSup] at h1
  rw [← h1]
  exact iSup_congr fun n => MeasurableSpace.comap_comp.symm

omit [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E] [Nonempty E] in
theorem iSup_pairFiltration : (⨆ n, pairFiltration Θ E n) =
    MeasurableSpace.comap (fun p => (p.1, p.2.1)) inferInstance := by
  have h1 : (⨆ n, pairFiltration Θ E n) = ⨆ n, (pathFiltration Θ E n ⊔
      MeasurableSpace.comap (fun p => p.2.1) inferInstance) := rfl
  rw [h1, ← iSup_sup, iSup_pathFiltration]
  exact (MeasurableSpace.comap_prodMk _ _).symm

variable {F H₀ ha}

 
theorem map_parameter_extendedLaw :
    (extendedLaw F H₀ ha).map (fun p => p.2.2) = H₀ :=
  (HasCondDistrib.hasLaw_of_const (Q := H₀)
    (hasCondDistrib_parameter (hasCondDistrib_extended_prefix F H₀ ha 0))).map_eq



theorem ae_tendsto_integral_newtonMixing {ψ : Θ → ℝ} (hψ : Measurable ψ) (hi : Integrable ψ H₀) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha).workingLaw, Tendsto
      (fun n => ∫ θ, ψ θ ∂(newtonMixing F H₀ ha n (samplePrefix n ω))) atTop
      (𝓝 (∫ θ, ψ θ ∂(newtonLimit F H₀ ha ω))) := by
  have hT : Measurable fun p : (ℕ → E) × (E × Θ) => p.2.2 := measurable_snd.comp measurable_snd
  have hZ : Integrable (fun p : (ℕ → E) × (E × Θ) => ψ p.2.2) (extendedLaw F H₀ ha) := by
    rw [← map_parameter_extendedLaw (F := F) (H₀ := H₀) (ha := ha)] at hi
    exact (integrable_map_measure hψ.aestronglyMeasurable hT.aemeasurable).1 hi
  have h1 (n : ℕ) : (extendedLaw F H₀ ha)[fun p => ψ p.2.2 | pathFiltration Θ E n]
      =ᵐ[extendedLaw F H₀ ha] fun p =>
        ∫ θ, ψ θ ∂(newtonMixing F H₀ ha n (samplePrefix n p.1)) :=
    condExp_of_hasCondDistrib (g := fun q : (Fin n → E) × Θ => ψ q.2)
      ((measurable_samplePrefix n).comp measurable_fst) hT
      (hasCondDistrib_parameter (hasCondDistrib_extended_prefix F H₀ ha n))
      (hψ.comp measurable_snd).stronglyMeasurable hZ
  have h2 : (extendedLaw F H₀ ha)[fun p => ψ p.2.2 | ⨆ n, pathFiltration Θ E n]
      =ᵐ[extendedLaw F H₀ ha] fun p => ∫ θ, ψ θ ∂(newtonLimit F H₀ ha p.1) := by
    rw [iSup_pathFiltration]
    exact condExp_of_hasCondDistrib (g := fun q : (ℕ → E) × Θ => ψ q.2) measurable_fst hT
      (hasCondDistrib_parameter (hasCondDistrib_extended F H₀ ha))
      (hψ.comp measurable_snd).stronglyMeasurable hZ
  have h3 : ∀ᵐ p ∂(extendedLaw F H₀ ha), Tendsto
      (fun n => ∫ θ, ψ θ ∂(newtonMixing F H₀ ha n (samplePrefix n p.1))) atTop
        (𝓝 (∫ θ, ψ θ ∂(newtonLimit F H₀ ha p.1))) := by
    filter_upwards [ae_all_iff.2 h1, h2, tendsto_ae_condExp (μ := extendedLaw F H₀ ha)
      (ℱ := pathFiltration Θ E) fun p => ψ p.2.2] with p h1 h2 h3
    rw [← h2]
    exact h3.congr h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h3] with ω hω
  exact hω.exists.choose_spec



theorem ae_tendsto_posteriorMean {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ θ, |ψ θ| ≤ B) :
    ∀ᵐ p ∂(extendedLaw F H₀ ha), Tendsto
      (fun n => ∫ θ, ψ θ ∂(posteriorKernel F (newtonMixing F H₀ ha n) (samplePrefix n p.1, p.2.1)))
      atTop (𝓝 (∫ θ, ψ θ ∂(posteriorKernel F (newtonLimit F H₀ ha) (p.1, p.2.1)))) := by
  have hY : Measurable fun p : (ℕ → E) × (E × Θ) => p.2.1 := measurable_fst.comp measurable_snd
  have hT : Measurable fun p : (ℕ → E) × (E × Θ) => p.2.2 := measurable_snd.comp measurable_snd
  have hZ : Integrable (fun p : (ℕ → E) × (E × Θ) => ψ p.2.2) (extendedLaw F H₀ ha) :=
    Integrable.of_bound (hψ.comp hT).aestronglyMeasurable B (ae_of_all _ fun p => hB _)
  have h1 (n : ℕ) : (extendedLaw F H₀ ha)[fun p => ψ p.2.2 | pairFiltration Θ E n]
      =ᵐ[extendedLaw F H₀ ha] fun p =>
        ∫ θ, ψ θ ∂(posteriorKernel F (newtonMixing F H₀ ha n) (samplePrefix n p.1, p.2.1)) := by
    rw [pairFiltration_apply]
    exact condExp_of_hasCondDistrib (g := fun q : ((Fin n → E) × E) × Θ => ψ q.2)
      (((measurable_samplePrefix n).comp measurable_fst).prodMk hY) hT
      (hasCondDistrib_posterior (hasCondDistrib_extended_prefix F H₀ ha n))
      (hψ.comp measurable_snd).stronglyMeasurable hZ
  have h2 : (extendedLaw F H₀ ha)[fun p => ψ p.2.2 | ⨆ n, pairFiltration Θ E n]
      =ᵐ[extendedLaw F H₀ ha] fun p =>
        ∫ θ, ψ θ ∂(posteriorKernel F (newtonLimit F H₀ ha) (p.1, p.2.1)) := by
    rw [iSup_pairFiltration]
    exact condExp_of_hasCondDistrib (g := fun q : ((ℕ → E) × E) × Θ => ψ q.2)
      (measurable_fst.prodMk hY) hT (hasCondDistrib_posterior (hasCondDistrib_extended F H₀ ha))
      (hψ.comp measurable_snd).stronglyMeasurable hZ
  filter_upwards [ae_all_iff.2 h1, h2, tendsto_ae_condExp (μ := extendedLaw F H₀ ha)
    (ℱ := pairFiltration Θ E) fun p => ψ p.2.2] with p h1 h2 h3
  rw [← h2]
  exact h3.congr h1




theorem ae_tendsto_integral_mixture {w : ∀ n, (Fin n → E) × E → ℝ} {v : (ℕ → E) × E → ℝ} {C : ℝ}
    (hw : ∀ n, Measurable (w n)) (hv : Measurable v) (hwC : ∀ n q, |w n q| ≤ C)
    (hvC : ∀ q, |v q| ≤ C) (h : ∀ᵐ p ∂(extendedLaw F H₀ ha),
      Tendsto (fun n => w n (samplePrefix n p.1, p.2.1)) atTop (𝓝 (v (p.1, p.2.1)))) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha).workingLaw, Tendsto
      (fun n => ∫ y, w n (samplePrefix n ω, y) ∂((F ∘ₖ newtonMixing F H₀ ha n) (samplePrefix n ω)))
      atTop (𝓝 (∫ y, v (ω, y) ∂((F ∘ₖ newtonLimit F H₀ ha) ω))) := by
  have hY : Measurable fun p : (ℕ → E) × (E × Θ) => p.2.1 := measurable_fst.comp measurable_snd
  have hX (n : ℕ) : Measurable fun p : (ℕ → E) × (E × Θ) => samplePrefix n p.1 :=
    (measurable_samplePrefix n).comp measurable_fst
  have hU (n : ℕ) : Measurable fun p : (ℕ → E) × (E × Θ) => w n (samplePrefix n p.1, p.2.1) :=
    (hw n).comp ((hX n).prodMk hY)
  have hV : Measurable fun p : (ℕ → E) × (E × Θ) => v (p.1, p.2.1) :=
    hv.comp (measurable_fst.prodMk hY)
  have h1 (n : ℕ) : (extendedLaw F H₀ ha)[fun p => w n (samplePrefix n p.1, p.2.1) |
      pathFiltration Θ E n] =ᵐ[extendedLaw F H₀ ha] fun p =>
        ∫ y, w n (samplePrefix n p.1, y)
          ∂((F ∘ₖ newtonMixing F H₀ ha n) (samplePrefix n p.1)) :=
    condExp_of_hasCondDistrib (hX n) hY
      (hasCondDistrib_observation (hasCondDistrib_extended_prefix F H₀ ha n))
      (hw n).stronglyMeasurable
      (Integrable.of_bound (hU n).aestronglyMeasurable C (ae_of_all _ fun p => hwC n _))
  have h2 : (extendedLaw F H₀ ha)[fun p => v (p.1, p.2.1) | ⨆ n, pathFiltration Θ E n]
      =ᵐ[extendedLaw F H₀ ha] fun p =>
        ∫ y, v (p.1, y) ∂((F ∘ₖ newtonLimit F H₀ ha) p.1) := by
    rw [iSup_pathFiltration]
    exact condExp_of_hasCondDistrib measurable_fst hY
      (hasCondDistrib_observation (hasCondDistrib_extended F H₀ ha)) hv.stronglyMeasurable
      (Integrable.of_bound hV.aestronglyMeasurable C (ae_of_all _ fun p => hvC _))
  have h3 : ∀ᵐ p ∂(extendedLaw F H₀ ha), Tendsto (fun n => ∫ y, w n (samplePrefix n p.1, y)
      ∂((F ∘ₖ newtonMixing F H₀ ha n) (samplePrefix n p.1))) atTop
        (𝓝 (∫ y, v (p.1, y) ∂((F ∘ₖ newtonLimit F H₀ ha) p.1))) := by
    filter_upwards [ae_all_iff.2 h1, h2, ae_tendsto_condExp_of_tendsto (pathFiltration Θ E) hU hV
      (fun n p => hwC n _) (fun p => hvC _) h] with p h1 h2 h3
    rw [← h2]
    exact h3.congr h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h3] with ω hω
  exact hω.exists.choose_spec



theorem ae_tendsto_posteriorVariance {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ θ, |ψ θ| ≤ B) : ∀ᵐ ω ∂(newtonRule F H₀ ha).workingLaw, Tendsto
      (fun n => posteriorVariance F (newtonMixing F H₀ ha n) ψ (samplePrefix n ω)) atTop
      (𝓝 (posteriorVariance F (newtonLimit F H₀ ha) ψ ω)) := by
  have hg (n : ℕ) : Measurable fun q : (Fin n → E) × E =>
      ∫ θ, ψ θ ∂(posteriorKernel F (newtonMixing F H₀ ha n) q) :=
    (hψ.stronglyMeasurable.integral_kernel (κ := posteriorKernel F _)).measurable
  have hG : Measurable fun q : (ℕ → E) × E =>
      ∫ θ, ψ θ ∂(posteriorKernel F (newtonLimit F H₀ ha) q) :=
    (hψ.stronglyMeasurable.integral_kernel (κ := posteriorKernel F _)).measurable
  have hgB (n : ℕ) (q : (Fin n → E) × E) :
      |∫ θ, ψ θ ∂(posteriorKernel F (newtonMixing F H₀ ha n) q)| ≤ B := abs_integral_le_of_abs_le hB
  have hGB (q : (ℕ → E) × E) :
      |∫ θ, ψ θ ∂(posteriorKernel F (newtonLimit F H₀ ha) q)| ≤ B := abs_integral_le_of_abs_le hB
  have h1 := ae_tendsto_posteriorMean (F := F) (H₀ := H₀) (ha := ha) hψ hB
  have h2 := ae_tendsto_integral_mixture hg hG hgB hGB h1
  have h3 := ae_tendsto_integral_mixture (C := B ^ 2) (fun n => (hg n).pow_const 2)
    (hG.pow_const 2) (fun n q => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgB n q) 2) (fun q => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGB q) 2) (h1.mono fun p hp => hp.pow 2)
  filter_upwards [h2, h3] with ω h2 h3
  rw [posteriorVariance_eq F _ hψ hB]
  refine (h3.sub (h2.pow 2)).congr fun n => ?_
  exact (posteriorVariance_eq F (newtonMixing F H₀ ha n) hψ hB (samplePrefix n ω)).symm

end Extended

end CovarianceLoss.Intervention
