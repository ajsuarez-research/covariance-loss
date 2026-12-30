import CovarianceLoss.TransportRegion.DirichletMeanSupport
import CovarianceLoss.TransportRegion.KernelSupport

























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

section Fubini

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]




theorem ae_swap_last {μ : Measure A} [SFinite μ] {ν : Measure B} [SFinite ν] {κ : Kernel B C}
    [IsSFiniteKernel κ] {N : Set (A × B × C)} (hN : MeasurableSet N)
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂κ b, (a, b, c) ∈ N) :
    ∀ᵐ b ∂ν, ∀ᵐ c ∂κ b, ∀ᵐ a ∂μ, (a, b, c) ∈ N := by
  have h1 : ∀ᵐ a ∂μ, ∀ᵐ bc ∂ν ⊗ₘ κ, (a, bc) ∈ N := by
    filter_upwards [h] with a ha
    exact Measure.ae_compProd_of_ae_ae (measurable_prodMk_left hN) ha
  have h2 := (Measure.ae_ae_comm (μ := μ) (ν := ν ⊗ₘ κ) (p := fun a bc ↦ (a, bc) ∈ N) hN).1 h1
  exact Measure.ae_ae_of_ae_compProd h2

end Fubini

section Image

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [FrechetUrysohnSpace Y]



theorem exists_seq_tendsto_map_of_mem_support {μ : Measure X} {f : X → Y} (hf : Measurable f)
    {y : Y} (hy : y ∈ (μ.map f).support) {A : Set X} (hA : A ∈ ae μ) :
    ∃ u : ℕ → X, (∀ k, u k ∈ A) ∧ Tendsto (fun k ↦ f (u k)) atTop (𝓝 y) := by
  have hcl : y ∈ closure (f '' A) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨V, hVt, hVo, hyV⟩ := mem_nhds_iff.1 ht
    have hpos : 0 < μ.map f V := (Measure.mem_support_iff_forall _).1 hy V (hVo.mem_nhds hyV)
    rw [Measure.map_apply hf hVo.measurableSet,
      ← measure_inter_conull (s := f ⁻¹' V) (mem_ae_iff.1 hA)] at hpos
    obtain ⟨x, hxV, hxA⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨f x, hVt hxV, x, hxA, rfl⟩
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose u hu using hv
  have hfu : (fun k ↦ f (u k)) = v := funext fun k ↦ (hu k).2
  exact ⟨u, fun k ↦ (hu k).1, hfu ▸ hlim⟩

end Image

section Draws

variable {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] [StandardBorelSpace E]
  [Nonempty E] (q : Kernel Z E) [IsMarkovKernel q] (K : Kernel (Z × E) E) [IsMarkovKernel K]
  {s : ℝ}



theorem ae_draws_order (hs : 0 < s) (z : Z) {𝒬 : Draws E → Prop}
    (h : ∀ᵐ t ∂draws q K s hs z, 𝒬 t) :
    ∀ᵐ X ∂q z, ∀ᵐ (R : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one (K (z, X)),
      ∀ᵐ Y ∂(R : Measure E), ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs (q z)),
        𝒬 ((wm.1, (X, R), Y), wm.2) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hd : draws q K s hs z =
      ((betaMeasure s 1).prod (resample q K z)).prod (stickLaw s hs (q z)) := by
    rw [draws, Kernel.prod_apply, Kernel.prod_apply]
    rfl
  rw [hd] at h
  have e1 := (measurePreserving_prodAssoc (resample q K z) (betaMeasure s 1)
    (stickLaw s hs (q z))).symm _
  have e2 : MeasurePreserving (Prod.map Prod.swap id)
      (((resample q K z).prod (betaMeasure s 1)).prod (stickLaw s hs (q z)))
      (((betaMeasure s 1).prod (resample q K z)).prod (stickLaw s hs (q z))) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have h2 := (e2.comp e1).quasiMeasurePreserving.ae h
  have h3 : ∀ᵐ xry ∂resample q K z, ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs (q z)),
      𝒬 ((wm.1, xry), wm.2) := Measure.ae_ae_of_ae_prod h2
  rw [resample, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.compProd_apply_eq_compProd_sectR] at h3
  have h5 := Measure.ae_ae_of_ae_compProd (Measure.ae_ae_of_ae_compProd h3)
  simpa only [Kernel.sectR_apply, Kernel.comap_apply, stickKernel_apply, evaluation_apply]
    using h5

variable {H₁ : Type*} [MeasurableSpace H₁]




theorem ae_draws_section (hs : 0 < s) (z : Z) (η₀ : Kernel (E × ProbabilityMeasure E) H₁)
    [IsMarkovKernel η₀] {N₀ : Set (ProbabilityMeasure E × H₁)} (hN₀ : MeasurableSet N₀)
    (h : ∀ᵐ t ∂draws q K s hs z, ∀ᵐ u ∂η₀ ((drawTriple t).2.1, (drawTriple t).2.2),
      ((drawTriple t).1, u) ∈ N₀) :
    ∀ᵐ X ∂q z, ∀ᵐ (R : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one (K (z, X)),
      ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs (q z)),
        ∀ᵐ u ∂η₀ (X, combine wm.1 wm.2 R), ∀ᵐ Y ∂(R : Measure E),
          (combine wm.1 wm.2 (atom Y), u) ∈ N₀ := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  filter_upwards [ae_draws_order q K hs z h] with X hX
  filter_upwards [hX] with R hR
  have hg : Measurable fun wm : ℝ × ProbabilityMeasure E ↦ (X, combine wm.1 wm.2 R) :=
    measurable_const.prodMk (measurable_combine measurable_fst measurable_snd measurable_const)
  have hN : MeasurableSet {p : E × (ℝ × ProbabilityMeasure E) × H₁ |
      (combine p.2.1.1 p.2.1.2 (atom p.1), p.2.2) ∈ N₀} :=
    ((measurable_combine measurable_snd.fst.fst measurable_snd.fst.snd
      (measurable_atom.comp measurable_fst)).prodMk measurable_snd.snd) hN₀
  exact ae_swap_last (μ := (R : Measure E)) (κ := η₀.comap _ hg) hN hR

end Draws

section Realizations

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Ψ : E → H}
  {B s : ℝ}







theorem exists_realizations_of_ae (hs : 0 < s) (hΨ : StronglyMeasurable Ψ)
    (hb : ∀ y, ‖Ψ y‖ ≤ B) {F : Set (H × H)} (hF : IsClosed F) {q ν : Measure E}
    [IsProbabilityMeasure q] [IsProbabilityMeasure ν]
    (h : ∀ᵐ (R : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one ν,
      ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
      ∃ u : H, ∀ᵐ Y ∂(R : Measure E),
        (∫ y, Ψ y ∂(combine wm.1 wm.2 (atom Y) : Measure E), u) ∈ F) :
    ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ closure (convexHull ℝ (q.map Ψ).support),
      ∃ (ws : ℕ → ℝ) (cs us : ℕ → H), Tendsto ws atTop (𝓝 w) ∧ Tendsto cs atTop (𝓝 c) ∧
        ∀ j, ∀ y ∈ (ν.map Ψ).support, (ws j • cs j + (1 - ws j) • y, us j) ∈ F := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hmean := measurable_featureMean (E := E) hΨ
  obtain ⟨R₀, hR₀, hsuppR⟩ :=
    (h.and (ae_support_map_eq (stickLaw_beta zero_lt_one ν) hΨ.measurable)).exists
  rw [evaluation_apply] at hsuppR
  have hβ : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), 0 < wm.1 ∧ wm.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1)
  have hA : {wm : ℝ × ProbabilityMeasure E | ∃ u : H, ∀ y ∈ (ν.map Ψ).support,
      (wm.1 • (∫ y, Ψ y ∂(wm.2 : Measure E)) + (1 - wm.1) • y, u) ∈ F} ∈
      ae ((betaMeasure s 1).prod (stickLaw s hs q)) := by
    filter_upwards [hR₀, hβ] with wm hu hw
    obtain ⟨u, hu⟩ := hu
    refine ⟨u, ?_⟩
    rw [← hsuppR]
    refine forall_support_mem_of_ae hF ?_
    have hc : Continuous fun y : H ↦
        (wm.1 • (∫ y, Ψ y ∂(wm.2 : Measure E)) + (1 - wm.1) • y, u) := by fun_prop
    rw [ae_map_iff hΨ.measurable.aemeasurable (hF.preimage hc).measurableSet]
    filter_upwards [hu] with Y hY
    have e := refresh_feature hΨ hb wm.1 hw Y wm.2
    change (wm.1 • (∫ y, Ψ y ∂(wm.2 : Measure E)) + (1 - wm.1) • Ψ Y, u) ∈ F
    rw [← e]
    exact hY
  intro w hw0 hw1 c hc
  have hmem := mem_support_beta_prod_featureMean hs hΨ hb ⟨hw0.le, hw1.le⟩ hc
  have hmap : (betaMeasure s 1).prod ((stickLaw s hs q).map
      fun p : ProbabilityMeasure E ↦ ∫ x, Ψ x ∂(p : Measure E)) =
      ((betaMeasure s 1).prod (stickLaw s hs q)).map
        (Prod.map id fun p : ProbabilityMeasure E ↦ ∫ x, Ψ x ∂(p : Measure E)) := by
    have := Measure.map_prod_map (betaMeasure s 1) (stickLaw s hs q) measurable_id hmean
    rwa [Measure.map_id] at this
  rw [hmap] at hmem
  obtain ⟨x, hx, hlim⟩ :=
    exists_seq_tendsto_map_of_mem_support (measurable_id.prodMap hmean) hmem hA
  choose us hus using hx
  refine ⟨fun j ↦ (x j).1, fun j ↦ ∫ y, Ψ y ∂((x j).2 : Measure E), us,
    (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim, hus⟩

end Realizations

end CovarianceLoss.TransportRegion
