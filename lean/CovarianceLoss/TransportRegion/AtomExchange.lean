import CovarianceLoss.GaussianInterval.StickConjugacy
import CovarianceLoss.TransportRegion.DirichletSupport






















open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

variable {E : Type*} [MeasurableSpace E] {s : ℝ}

 
theorem exists_kernel_add_dirac (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    ∃ U : Kernel E E, IsMarkovKernel U ∧
      ∀ y, ENNReal.ofReal (s + 1) • U y = ENNReal.ofReal s • q + Measure.dirac y := by
  have hs1 : 0 < s + 1 := by positivity
  have hm : Measurable fun y : E ↦ ENNReal.ofReal (s / (s + 1)) • q +
      ENNReal.ofReal (1 / (s + 1)) • Measure.dirac y := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have h : Measurable fun y : E ↦ Measure.dirac y A :=
      (Measure.measurable_coe hA).comp Measure.measurable_dirac
    have h2 : Measurable fun y : E ↦ ENNReal.ofReal (s / (s + 1)) * q A +
        ENNReal.ofReal (1 / (s + 1)) * Measure.dirac y A := measurable_const.add (h.const_mul _)
    simpa only [add_apply, smul_apply, smul_eq_mul] using h2
  refine ⟨⟨_, hm⟩, ⟨fun y ↦ ⟨?_⟩⟩, fun y ↦ ?_⟩
  · change (ENNReal.ofReal (s / (s + 1)) • q +
      ENNReal.ofReal (1 / (s + 1)) • Measure.dirac y) univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
      div_self hs1.ne', ENNReal.ofReal_one]
  · change ENNReal.ofReal (s + 1) • (ENNReal.ofReal (s / (s + 1)) • q +
      ENNReal.ofReal (1 / (s + 1)) • Measure.dirac y) = _
    rw [smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul hs1.le, ← ENNReal.ofReal_mul hs1.le,
      mul_div_cancel₀ _ hs1.ne', mul_one_div_cancel hs1.ne', ENNReal.ofReal_one, one_smul]

 
theorem ae_stickLaw_dirac [MeasurableSingletonClass E] (hs : 0 < s) (y : E) :
    ∀ᵐ N : ProbabilityMeasure E ∂stickLaw s hs (Measure.dirac y), N = atom y := by
  have hc : MeasurableSet ({y}ᶜ : Set E) := (measurableSet_singleton y).compl
  filter_upwards [ae_measure_eq_zero_iff (stickLaw_beta hs (Measure.dirac y)) hc] with N hN
  have h0 : (N : Measure E) {y}ᶜ = 0 :=
    hN.2 (by rw [Measure.dirac_apply' _ hc, indicator_of_notMem (by simp)])
  refine Subtype.ext (Measure.ext fun A hA ↦ ?_)
  change (N : Measure E) A = Measure.dirac y A
  by_cases hy : y ∈ A
  · have hsub : Aᶜ ⊆ ({y}ᶜ : Set E) := fun x hx hxy ↦ hx (by rwa [mem_singleton_iff.1 hxy])
    rw [Measure.dirac_apply_of_mem hy]
    exact (prob_compl_eq_zero_iff hA).1 (measure_mono_null hsub h0)
  · have hsub : A ⊆ ({y}ᶜ : Set E) := fun x hx hxy ↦ hy (by rwa [← mem_singleton_iff.1 hxy])
    rw [Measure.dirac_apply' _ hA, indicator_of_notMem hy]
    exact measure_mono_null hsub h0

variable [StandardBorelSpace E] [Nonempty E]




theorem ae_ae_mem_of_ae_refresh (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {Ψ : Set (ProbabilityMeasure E × E)} (hΨ : MeasurableSet Ψ)
    (h : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q), (refresh p, p.1.2) ∈ Ψ) :
    ∀ᵐ m ∂stickLaw s hs q, ∀ᵐ y ∂(m : Measure E), (m, y) ∈ Ψ := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  obtain ⟨U, hUm, hU⟩ := exists_kernel_add_dirac hs q
  have hs1 : 0 < s + 1 := by positivity
  have e1 := (measurePreserving_prodAssoc q (betaMeasure s 1) (stickLaw s hs q)).symm _
  have e2 : MeasurePreserving (Prod.map Prod.swap id)
      ((q.prod (betaMeasure s 1)).prod (stickLaw s hs q))
      (((betaMeasure s 1).prod q).prod (stickLaw s hs q)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have h1 : ∀ᵐ y ∂q, ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
      (refresh ((wm.1, y), wm.2), y) ∈ Ψ :=
    Measure.ae_ae_of_ae_prod ((e2.comp e1).quasiMeasurePreserving.ae h)
  have hsw : MeasurableSet (Prod.swap ⁻¹' Ψ : Set (E × ProbabilityMeasure E)) :=
    measurable_swap hΨ
  have h2 : ∀ᵐ y ∂q, ∀ᵐ m ∂stickKernel (s + 1) hs1 U y, (y, m) ∈ Prod.swap ⁻¹' Ψ := by
    filter_upwards [h1] with y hy
    rw [stickKernel_apply, ← updateLaw_eq_stickLaw hs q (Measure.dirac y) (U y) (hU y), updateLaw]
    refine (ae_map_iff measurable_blend.aemeasurable (measurable_prodMk_left hsw)).2 ?_
    have h3 : ∀ᵐ t ∂(stickLaw 1 zero_lt_one (Measure.dirac y)).prod
        ((betaMeasure s 1).prod (stickLaw s hs q)), t.1 = atom y :=
      Measure.quasiMeasurePreserving_fst.ae (ae_stickLaw_dirac zero_lt_one y)
    have h4 : ∀ᵐ t ∂(stickLaw 1 zero_lt_one (Measure.dirac y)).prod
        ((betaMeasure s 1).prod (stickLaw s hs q)), (refresh ((t.2.1, y), t.2.2), y) ∈ Ψ :=
      Measure.quasiMeasurePreserving_snd.ae hy
    filter_upwards [h3, h4] with t ht1 ht2
    have he : blend t = refresh ((t.2.1, y), t.2.2) := by
      change combine t.2.1 t.2.2 t.1 = combine t.2.1 t.2.2 (atom y)
      rw [ht1]
    change (blend t, y) ∈ Ψ
    rw [he]
    exact ht2
  have h5 : ∀ᵐ x ∂q ⊗ₘ stickKernel (s + 1) hs1 U, x ∈ Prod.swap ⁻¹' Ψ :=
    Measure.ae_compProd_of_ae_ae hsw h2
  rw [← GaussianInterval.stickLaw_conjugacy hs q hU] at h5
  exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_swap.aemeasurable h5)

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem ae_stickLaw_ne_zero (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {A : Set E}
    (hA : MeasurableSet A) (hq : q A ≠ 0) :
    ∀ᵐ m : ProbabilityMeasure E ∂stickLaw s hs q, (m : Measure E) A ≠ 0 := by
  filter_upwards [ae_measure_eq_zero_iff (stickLaw_beta hs q) hA] with m hm
  exact fun h ↦ hq (hm.1 h)

end CovarianceLoss.TransportRegion
