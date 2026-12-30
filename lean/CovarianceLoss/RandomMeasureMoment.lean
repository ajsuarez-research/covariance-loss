import CovarianceLoss.KernelVariance
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  {M : Kernel Ω E} [IsMarkovKernel M]

def RectangleMoments (μ : Measure Ω) (M : Kernel Ω E) (q : Measure E) (s : ℝ) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B →
    (∫ ω, (M ω A).toReal * (M ω B).toReal ∂μ) =
      (s * (q A).toReal * (q B).toReal + (q (A ∩ B)).toReal) / (s + 1)

omit [IsProbabilityMeasure q] in
theorem rectangles_of_squares (h : ∀ A, MeasurableSet A →
    (∫ ω, (M ω).real A ^ 2 ∂μ) = (s * q.real A ^ 2 + q.real A) / (s + 1))
    [IsFiniteMeasure q] :
    RectangleMoments μ M q s := by
  intro A B ha hb
  have hu (P : Measure E) [IsFiniteMeasure P] :
      P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) :=
    eq_sub_of_add_eq (measureReal_union_add_inter hb)
  have hd (P : Measure E) [IsFiniteMeasure P] :
      P.real (A \ B) = P.real A - P.real (A ∩ B) :=
    eq_sub_of_add_eq (measureReal_sdiff_add_inter hb)
  have hd' (P : Measure E) [IsFiniteMeasure P] :
      P.real (B \ A) = P.real B - P.real (A ∩ B) := by
    rw [Set.inter_comm]
    exact eq_sub_of_add_eq (measureReal_sdiff_add_inter ha)
  have hi (T : Set E) (ht : MeasurableSet T) :
      Integrable (fun ω ↦ (M ω).real T ^ 2) μ := by
    have hi' : MemLp (fun ω ↦ (M ω).real T) 2 μ := by
      refine MemLp.of_bound (M.measurable_coe ht).ennreal_toReal.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    exact hi'.integrable_sq
  have hxy : (fun ω ↦ (M ω A).toReal * (M ω B).toReal) = fun ω ↦
      ((M ω).real (A ∪ B) ^ 2 + (M ω).real (A ∩ B) ^ 2 -
        (M ω).real (A \ B) ^ 2 - (M ω).real (B \ A) ^ 2) / 2 := by
    ext ω
    rw [hu, hd, hd']
    simp only [Measure.real_def]
    ring
  have hi₁ : Integrable (fun ω ↦ (M ω).real (A ∪ B) ^ 2 + (M ω).real (A ∩ B) ^ 2) μ :=
    (hi _ (ha.union hb)).add (hi _ (ha.inter hb))
  have hi₂ : Integrable (fun ω ↦ (M ω).real (A ∪ B) ^ 2 + (M ω).real (A ∩ B) ^ 2 -
      (M ω).real (A \ B) ^ 2) μ := hi₁.sub (hi _ (ha.diff hb))
  rw [hxy, integral_div, integral_sub hi₂ (hi _ (hb.diff ha)),
    integral_sub hi₁ (hi _ (ha.diff hb)), integral_add (hi _ (ha.union hb)) (hi _ (ha.inter hb)),
    h _ (ha.union hb), h _ (ha.inter hb), h _ (ha.diff hb), h _ (hb.diff ha), hu, hd, hd']
  simp only [Measure.real_def]
  ring

theorem mixture_of_rectangles (hs : 0 < s) (h : RectangleMoments μ M q s) : M ∘ₘ μ = q := by
  apply mixture_eq_of_mean
  intro A hA
  have h' := h A Set.univ hA .univ
  simp only [measure_univ, ENNReal.toReal_one, mul_one, Set.inter_univ] at h'
  rw [h']
  field_simp

theorem pair_of_rectangles (hs : 0 < s) (h : RectangleMoments μ M q s) :
    (M ×ₖ M) ∘ₘ μ = ENNReal.ofReal (s / (s + 1)) • q.prod q +
      ENNReal.ofReal (1 / (s + 1)) • q.map (fun x ↦ (x, x)) := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hp := hA.prod hB
  have hg : AEMeasurable (fun ω ↦ (M ×ₖ M) ω (A ×ˢ B)) μ :=
    ((M ×ₖ M).measurable_coe hp).aemeasurable
  have hf : ∀ᵐ ω ∂μ, (M ×ₖ M) ω (A ×ˢ B) < ⊤ :=
    Eventually.of_forall fun _ ↦ measure_lt_top _ _
  have he : (((M ×ₖ M) ∘ₘ μ) (A ×ˢ B)).toReal =
      (s * (q A).toReal * (q B).toReal + (q (A ∩ B)).toReal) / (s + 1) := by
    rw [Measure.bind_apply hp (M ×ₖ M).aemeasurable, ← integral_toReal hg hf]
    simp_rw [Kernel.prod_apply, Measure.prod_prod, ENNReal.toReal_mul]
    exact h A B hA hB
  have hmap : Measurable (fun x : E ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.prod_prod, Measure.map_apply hmap hp]
  have hdiag : (fun x ↦ (x, x)) ⁻¹' (A ×ˢ B) = A ∩ B := rfl
  rw [hdiag]
  have hleft := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := s / (s + 1)))
    (ENNReal.mul_ne_top (measure_ne_top q A) (measure_ne_top q B))
  have hright := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / (s + 1)))
    (measure_ne_top q (A ∩ B))
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.add_ne_top.2 ⟨hleft, hright⟩)).1
  rw [he, ENNReal.toReal_add hleft hright]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ s / (s + 1)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (s + 1))]
  ring

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

omit [CompleteSpace H] [IsProbabilityMeasure q] in
theorem integrable_pair_inner (hm : StronglyMeasurable Φ) (hi : Integrable Φ q) :
    Integrable (fun z : E × E ↦ ⟪Φ z.1, Φ z.2⟫) (q.prod q) := by
  refine (hi.norm.mul_prod hi.norm).mono' ?_ (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)
  exact ((hm.comp_measurable measurable_fst).inner
    (hm.comp_measurable measurable_snd)).aestronglyMeasurable

theorem integral_pair_inner (hm : StronglyMeasurable Φ) (hi : Integrable Φ q) :
    (∫ z : E × E, ⟪Φ z.1, Φ z.2⟫ ∂q.prod q) = ‖∫ x, Φ x ∂q‖ ^ 2 := by
  rw [integral_prod _ (integrable_pair_inner hm hi)]
  simp_rw [integral_inner hi]
  rw [← real_inner_self_eq_norm_sq, ← integral_inner hi]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)

theorem second_moment_of_rectangles (hs : 0 < s) (h : RectangleMoments μ M q s)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, ‖∫ x, Φ x ∂M ω‖ ^ 2 ∂μ) =
      s / (s + 1) * ‖∫ x, Φ x ∂q‖ ^ 2 + 1 / (s + 1) * ∫ x, ‖Φ x‖ ^ 2 ∂q := by
  let F (z : E × E) := ⟪Φ z.1, Φ z.2⟫
  let δ (x : E) := (x, x)
  have hd : Measurable δ := measurable_id.prodMk measurable_id
  have hf : StronglyMeasurable F :=
    (hm.comp_measurable measurable_fst).inner (hm.comp_measurable measurable_snd)
  have hprod : Integrable F (q.prod q) := integrable_pair_inner hm (hi.integrable (by norm_num))
  have he : F ∘ δ = fun x ↦ ‖Φ x‖ ^ 2 := by
    ext x
    simp only [F, δ, Function.comp_apply, real_inner_self_eq_norm_sq]
  have hdiag : Integrable F (q.map δ) := by
    rw [integrable_map_measure hf.aestronglyMeasurable hd.aemeasurable, he]
    exact hi.norm.integrable_sq
  have h₁ := hprod.smul_measure (ENNReal.ofReal_ne_top (r := s / (s + 1)))
  have h₂ := hdiag.smul_measure (ENNReal.ofReal_ne_top (r := 1 / (s + 1)))
  have hiF : Integrable F ((M ×ₖ M) ∘ₘ μ) := by
    rw [pair_of_rectangles hs h]
    exact h₁.add_measure h₂
  have hM : Integrable Φ (M ∘ₘ μ) := by
    rw [mixture_of_rectangles hs h]
    exact hi.integrable (by norm_num)
  have hp : (∫ ω, ‖∫ x, Φ x ∂M ω‖ ^ 2 ∂μ) = ∫ z, F z ∂((M ×ₖ M) ∘ₘ μ) := by
    have hu := setIntegral_feature_mean hiF Set.univ
    rw [Measure.restrict_univ] at hu
    refine Eq.trans (integral_congr_ae ?_) hu
    filter_upwards [Measure.ae_integrable_of_integrable_comp hM] with ω hω
    rw [Kernel.prod_apply]
    exact (integral_pair_inner hm hω).symm
  have hu : (∫ z, F z ∂q.map δ) = ∫ x, ‖Φ x‖ ^ 2 ∂q := by
    rw [integral_map hd.aemeasurable hf.aestronglyMeasurable]
    exact congrArg (fun f ↦ ∫ x, f x ∂q) he
  rw [hp, pair_of_rectangles hs h, integral_add_measure h₁ h₂, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), hu]
  exact congrArg (fun x ↦ s / (s + 1) * x + 1 / (s + 1) * ∫ y, ‖Φ y‖ ^ 2 ∂q)
    (integral_pair_inner hm (hi.integrable (by norm_num)))

theorem variance_of_rectangles (hs : 0 < s) (h : RectangleMoments μ M q s)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, ‖(∫ x, Φ x ∂M ω) - ∫ x, Φ x ∂q‖ ^ 2 ∂μ) = featureVariance q Φ / (s + 1) := by
  have he := mixture_of_rectangles hs h
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [he]
  have hmean := setIntegral_feature_mean (hiM.integrable (by norm_num)) Set.univ
  rw [Measure.restrict_univ, he] at hmean
  have hv := featureVariance_eq (memLp_feature_mean hiM)
  rw [hmean] at hv
  rw [← hv]
  unfold featureVariance
  rw [hmean, second_moment_of_rectangles hs h hm hi]
  field_simp
  ring

theorem remaining_variance (hs : 0 < s) (h : RectangleMoments μ M q s)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, featureVariance (M ω) Φ ∂μ) = s / (s + 1) * featureVariance q Φ := by
  have he := mixture_of_rectangles hs h
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [he]
  have ht := setIntegral_feature_mean hiM.norm.integrable_sq Set.univ
  rw [Measure.restrict_univ, he] at ht
  unfold featureVariance
  rw [integral_sub (integrable_feature_mean hiM.norm.integrable_sq)
    (memLp_feature_mean hiM).norm.integrable_sq, ht, second_moment_of_rectangles hs h hm hi]
  field_simp
  ring

end CovarianceLoss.HilbertCoupling
