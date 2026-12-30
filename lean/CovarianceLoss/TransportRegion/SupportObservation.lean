import CovarianceLoss.TransportRegion.AtomExchange
import CovarianceLoss.TransportRegion.Reconstruction






















open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

variable {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] [StandardBorelSpace E]
  [Nonempty E] (q : Kernel Z E) [IsMarkovKernel q] (K : Kernel (Z × E) E) [IsMarkovKernel K]
  {s : ℝ}





theorem ae_notMem_of_ae_draws (hs : 0 < s) (z : Z) (hinv : K.sectR z ∘ₘ q z = q z) {N : Set E}
    (hN : MeasurableSet N) (hqN : q z N ≠ 0) {F : Set (ProbabilityMeasure E)}
    (hF : MeasurableSet F)
    (h : ∀ᵐ t ∂draws q K s hs z, (drawTriple t).2.1 ∈ N → (drawTriple t).1 ∉ F) :
    ∀ᵐ m ∂stickLaw s hs (q z), m ∉ F := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hord := ae_draws_order q K hs z h
  obtain ⟨A, hAdef⟩ : ∃ A : Set E, A = {y | ∀ᵐ wm ∂(betaMeasure s 1).prod
      (stickLaw s hs (q z)), refresh ((wm.1, y), wm.2) ∉ F} := ⟨_, rfl⟩
  have hmemA : ∀ y, y ∈ A ↔ ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs (q z)),
      refresh ((wm.1, y), wm.2) ∉ F := by
    intro y
    rw [hAdef]
    rfl
  have hmr : Measurable fun p : E × (ℝ × ProbabilityMeasure E) ↦
      refresh ((p.2.1, p.1), p.2.2) :=
    measurable_refresh.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk
      measurable_snd.snd)
  have hA : MeasurableSet A := by
    have hk := measurable_measure_prodMk_left
      (ν := (betaMeasure s 1).prod (stickLaw s hs (q z))) (hmr hF)
    have he : A = (fun y : E ↦ ((betaMeasure s 1).prod (stickLaw s hs (q z)))
        (Prod.mk y ⁻¹' ((fun p : E × (ℝ × ProbabilityMeasure E) ↦
          refresh ((p.2.1, p.1), p.2.2)) ⁻¹' F))) ⁻¹' {0} := by
      ext y
      rw [hmemA, ae_iff]
      simp only [not_not]
      rfl
    rw [he]
    exact hk (measurableSet_singleton 0)
  have hKA : ∀ᵐ X ∂q z, X ∈ N → K (z, X) Aᶜ = 0 := by
    filter_upwards [hord] with X hX hXN
    have hR : ∀ᵐ (R : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one (K (z, X)),
        (R : Measure E) Aᶜ = 0 := by
      filter_upwards [hX] with R hR
      refine mem_ae_iff.1 ?_
      filter_upwards [hR] with Y hY
      refine (hmemA Y).2 ?_
      filter_upwards [hY] with wm hwm
      exact hwm hXN
    obtain ⟨R, hR0, hRiff⟩ := (hR.and (ae_measure_eq_zero_iff
      (stickLaw_beta zero_lt_one (K (z, X))) hA.compl)).exists
    exact hRiff.1 hR0
  have hqA : q z A ≠ 0 := by
    intro h0
    have h1 : q z Aᶜ = ∫⁻ x, K (z, x) Aᶜ ∂q z := by
      have hb := Measure.bind_apply (m := q z) hA.compl (K.sectR z).aemeasurable
      rw [hinv] at hb
      simpa only [Kernel.sectR_apply] using hb
    have h2 : ∫⁻ x, K (z, x) Aᶜ ∂q z ≤ ∫⁻ x, Nᶜ.indicator 1 x ∂q z := by
      refine lintegral_mono_ae ?_
      filter_upwards [hKA] with x hx
      by_cases hxN : x ∈ N
      · rw [hx hxN]
        exact zero_le
      · rw [indicator_of_mem (show x ∈ Nᶜ from hxN)]
        exact prob_le_one
    have h3 : ∫⁻ x, Nᶜ.indicator 1 x ∂q z = q z Nᶜ := lintegral_indicator_one hN.compl
    have h4 : q z Aᶜ = 1 := (prob_compl_eq_one_iff hA).2 h0
    have h5 : q z Nᶜ = 1 := le_antisymm prob_le_one (by
      rw [← h4, h1]
      exact h2.trans h3.le)
    exact hqN ((prob_compl_eq_one_iff hN).1 h5)
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Set (ProbabilityMeasure E × E), Ψ = {a | a.2 ∈ A → a.1 ∉ F} :=
    ⟨_, rfl⟩
  have hmemΨ : ∀ a : ProbabilityMeasure E × E, a ∈ Ψ ↔ (a.2 ∈ A → a.1 ∉ F) := by
    intro a
    rw [hΨdef]
    rfl
  have hΨ : MeasurableSet Ψ := by
    have he : Ψ = (Prod.snd ⁻¹' A)ᶜ ∪ (Prod.fst ⁻¹' F)ᶜ := by
      ext a
      rw [hmemΨ]
      simp only [mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [he]
    exact (measurable_snd hA).compl.union (measurable_fst hF).compl
  have hd : ∀ᵐ p ∂((betaMeasure s 1).prod (q z)).prod (stickLaw s hs (q z)),
      (refresh p, p.1.2) ∈ Ψ := by
    have e1 := (measurePreserving_prodAssoc (q z) (betaMeasure s 1)
      (stickLaw s hs (q z))).symm _
    have e2 : MeasurePreserving (Prod.map Prod.swap id)
        (((q z).prod (betaMeasure s 1)).prod (stickLaw s hs (q z)))
        (((betaMeasure s 1).prod (q z)).prod (stickLaw s hs (q z))) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
    have hmeas : MeasurableSet {p : (ℝ × E) × ProbabilityMeasure E |
        (refresh p, p.1.2) ∈ Ψ} := (measurable_refresh.prodMk measurable_fst.snd) hΨ
    rw [← (e2.comp e1).map_eq]
    refine (ae_map_iff (e2.comp e1).measurable.aemeasurable hmeas).2 ?_
    refine (Measure.ae_prod_iff_ae_ae ((e2.comp e1).measurable hmeas)).2
      (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ A
    · filter_upwards [(hmemA y).1 hy] with wm hwm
      change (refresh ((wm.1, y), wm.2), y) ∈ Ψ
      exact (hmemΨ _).2 fun _ ↦ hwm
    · refine ae_of_all _ fun wm ↦ ?_
      change (refresh ((wm.1, y), wm.2), y) ∈ Ψ
      exact (hmemΨ _).2 fun hyA ↦ absurd hyA hy
  filter_upwards [ae_ae_mem_of_ae_refresh hs (q z) hΨ hd,
    ae_stickLaw_ne_zero hs (q z) hA hqA] with m hm hmA hmF
  refine hmA (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hm] with y hy hyA
  exact (hmemΨ _).1 hy hyA hmF

end CovarianceLoss.TransportRegion
