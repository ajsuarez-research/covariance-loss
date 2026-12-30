import CovarianceLoss.GaussianInterval.VariationBounds
import CovarianceLoss.Intervention.DensityTools
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Martingale.Convergence




























namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section Countable

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S]
  [MeasurableSpace.CountablyGenerated S] {P : Measure Ω}



theorem ae_eq_of_forall_measurableSet {κ η : Ω → Measure S} (hκ : ∀ ω, IsFiniteMeasure (κ ω))
    (h : ∀ B, MeasurableSet B → ∀ᵐ ω ∂P, κ ω B = η ω B) : ∀ᵐ ω ∂P, κ ω = η ω := by
  set C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet S) with hCdef
  have hC : C.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hg : mS = MeasurableSpace.generateFrom C := by
    rw [hCdef, generateFrom_generateSetAlgebra_eq,
      MeasurableSpace.generateFrom_countableGeneratingSet]
  have hm : ∀ B ∈ C, MeasurableSet B := fun B hB => by
    rw [hg]
    exact MeasurableSpace.measurableSet_generateFrom hB
  filter_upwards [(ae_ball_iff hC).2 fun B hB => h B (hm B hB), h _ MeasurableSet.univ]
    with ω h2 h3
  have := hκ ω
  exact ext_of_generate_finite C hg
    (isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem) h2 h3

end Countable

 
theorem stronglyMeasurable_partial_integral {Ω S : Type*} {m : MeasurableSpace Ω}
    [mS : MeasurableSpace S] {ν : Measure S} [SFinite ν] {g : Ω × S → ℝ}
    (hg : StronglyMeasurable[m.prod mS] g) : StronglyMeasurable[m] fun ω => ∫ y, g (ω, y) ∂ν :=
  hg.integral_prod_right'

section Product

variable {Ω S : Type*} {m mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S] {P : Measure Ω}
  {ν : Measure S}

theorem prod_sigma_le (hm : m ≤ mΩ) : m.prod mS ≤ mΩ.prod mS :=
  sup_le_sup_right (MeasurableSpace.comap_mono hm) _

theorem measurable_condExp_prod (hm : m ≤ mΩ) (F : Ω × S → ℝ) :
    Measurable fun z => ENNReal.ofReal (((P.prod ν)[F | m.prod mS]) z) :=
  ((stronglyMeasurable_condExp (μ := P.prod ν) (m := m.prod mS) (f := F)).mono
    (prod_sigma_le hm)).measurable.ennreal_ofReal

variable [IsFiniteMeasure P] [IsFiniteMeasure ν]



theorem setIntegral_condExp_prod (hm : m ≤ mΩ) {F : Ω × S → ℝ} (hF : Integrable F (P.prod ν))
    {B : Set S} (hB : MeasurableSet B) :
    (fun ω => ∫ y in B, ((P.prod ν)[F | m.prod mS]) (ω, y) ∂ν) =ᵐ[P]
      P[fun ω => ∫ y in B, F (ω, y) ∂ν | m] := by
  have hle : m.prod mS ≤ mΩ.prod mS := prod_sigma_le hm
  have hr (G : Set Ω) : (P.restrict G).prod (ν.restrict B) = (P.prod ν).restrict (G ×ˢ B) :=
    Measure.prod_restrict _ _
  have hint {H : Ω × S → ℝ} (hH : Integrable H (P.prod ν)) :
      Integrable (fun ω => ∫ y in B, H (ω, y) ∂ν) P := by
    have h1 : Integrable H (P.prod (ν.restrict B)) := by
      have h2 := hr Set.univ
      rw [Measure.restrict_univ] at h2
      rw [h2]
      exact hH.integrableOn
    exact h1.integral_prod_left
  have hsm : StronglyMeasurable[m]
      fun ω => ∫ y in B, ((P.prod ν)[F | m.prod mS]) (ω, y) ∂ν :=
    stronglyMeasurable_partial_integral stronglyMeasurable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hint hF)
    (fun G _ _ => (hint integrable_condExp).integrableOn) (fun G hG _ => ?_)
    hsm.aestronglyMeasurable
  have hGB : MeasurableSet[m.prod mS] (G ×ˢ B) := MeasurableSet.prod hG hB
  rw [← setIntegral_prod _ integrable_condExp.integrableOn, ← setIntegral_prod _ hF.integrableOn,
    setIntegral_condExp hle hF hGB]



theorem ae_eq_withDensity_condExp [MeasurableSpace.CountablyGenerated S] (hm : m ≤ mΩ)
    {F : Ω × S → ℝ} (hF : Integrable F (P.prod ν)) (h0 : ∀ z, 0 ≤ F z)
    {κ : Ω → Measure S} (hκ : ∀ ω, IsFiniteMeasure (κ ω))
    (h : ∀ B, MeasurableSet B →
      (fun ω => (κ ω).real B) =ᵐ[P] P[fun ω => ∫ y in B, F (ω, y) ∂ν | m]) :
    ∀ᵐ ω ∂P, κ ω = ν.withDensity fun y =>
      ENNReal.ofReal (((P.prod ν)[F | m.prod mS]) (ω, y)) := by
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ y ∂ν, 0 ≤ ((P.prod ν)[F | m.prod mS]) (ω, y) :=
    Measure.ae_ae_of_ae_prod (condExp_nonneg (ae_of_all _ h0))
  have h2 := (integrable_condExp (μ := P.prod ν) (m := m.prod mS) (f := F)).prod_right_ae
  refine ae_eq_of_forall_measurableSet hκ fun B hB => ?_
  filter_upwards [h B hB, setIntegral_condExp_prod hm hF hB, h1, h2] with ω h3 h4 h5 h6
  have := hκ ω
  rw [withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal h6.integrableOn
    (ae_restrict_of_ae h5), h4, ← h3, ofReal_measureReal]

end Product

section Limit

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S]




structure PredictiveLimit (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (p : ℕ → Ω → Measure S)
    (α : Kernel Ω S) : Prop where
  condExp (n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    (fun ω => (p n ω).real B) =ᵐ[P] P[fun ω => (α ω).real B | ℱ n]
  terminal {B : Set S} (hB : MeasurableSet B) :
    AEStronglyMeasurable[⨆ n, ℱ n] (fun ω => (α ω).real B) P

 
structure IsPredictiveDensity (P : Measure Ω) (p : ℕ → Ω → Measure S) (ν : Measure S)
    (f : ℕ → Ω × S → ℝ) : Prop where
  measurable (n : ℕ) : Measurable (f n)
  nonneg (n : ℕ) (z : Ω × S) : 0 ≤ f n z
  eq_withDensity (n : ℕ) : ∀ᵐ ω ∂P, p n ω = ν.withDensity fun y => ENNReal.ofReal (f n (ω, y))

 
def prodFiltration (ℱ : Filtration ℕ mΩ) (S : Type*) [mS : MeasurableSpace S] :
    Filtration ℕ (mΩ.prod mS) where
  seq n := (ℱ n).prod mS
  mono' _ _ hij := sup_le_sup_right (MeasurableSpace.comap_mono (ℱ.mono hij)) _
  le' n := prod_sigma_le (ℱ.le n)

theorem iSup_prodFiltration (ℱ : Filtration ℕ mΩ) :
    ⨆ n, prodFiltration ℱ S n = (⨆ n, ℱ n).prod mS := by
  change ⨆ n, ((ℱ n).comap Prod.fst ⊔ mS.comap Prod.snd) = _
  rw [← iSup_sup, ← MeasurableSpace.comap_iSup]
  rfl

variable {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {p : ℕ → Ω → Measure S} {α : Kernel Ω S}

theorem iSup_filtration_le (ℱ : Filtration ℕ mΩ) : ⨆ n, ℱ n ≤ mΩ := iSup_le ℱ.le

 
theorem PredictiveLimit.shift (h : PredictiveLimit P ℱ p α) (N : ℕ) :
    PredictiveLimit P
      ⟨fun n => ℱ (n + N), fun _ _ hij => ℱ.mono (Nat.add_le_add_right hij N), fun _ => ℱ.le _⟩
      (fun n => p (n + N)) α where
  condExp n _ hB := h.condExp (n + N) hB
  terminal hB := by
    refine (h.terminal hB).mono (iSup_le fun n => ?_)
    exact (ℱ.mono (Nat.le_add_right n N)).trans (le_iSup (fun n => ℱ (n + N)) n)

theorem IsPredictiveDensity.shift {ν : Measure S} {f : ℕ → Ω × S → ℝ}
    (hf : IsPredictiveDensity P p ν f) (N : ℕ) :
    IsPredictiveDensity P (fun n => p (n + N)) ν fun n => f (n + N) :=
  ⟨fun _ => hf.measurable _, fun _ => hf.nonneg _, fun _ => hf.eq_withDensity _⟩

 
theorem PredictiveLimit.ae_tendsto [IsFiniteMeasure P] (h : PredictiveLimit P ℱ p α) {B : Set S}
    (hB : MeasurableSet B) (hi : Integrable (fun ω => (α ω).real B) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (p n ω).real B) atTop (𝓝 ((α ω).real B)) := by
  have h1 := condExp_of_aestronglyMeasurable' (iSup_filtration_le ℱ) (h.terminal hB) hi
  filter_upwards [tendsto_ae_condExp (μ := P) (ℱ := ℱ) fun ω => (α ω).real B, h1,
    ae_all_iff.2 fun n => h.condExp n hB] with ω h2 h3 h4
  rw [h3] at h2
  exact h2.congr fun n => (h4 n).symm

variable [IsProbabilityMeasure P] [IsMarkovKernel α]

theorem integrable_kernel_real {B : Set S} (hB : MeasurableSet B) :
    Integrable (fun ω => (α ω).real B) P :=
  Integrable.of_bound (α.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

variable [MeasurableSpace.CountablyGenerated S] [∀ n ω, IsProbabilityMeasure (p n ω)]
  {ν : Measure S}

omit [∀ n ω, IsProbabilityMeasure (p n ω)] in
 
theorem PredictiveLimit.ae_unique {β : Kernel Ω S} [IsMarkovKernel β]
    (h : PredictiveLimit P ℱ p α) (h' : PredictiveLimit P ℱ p β) : ∀ᵐ ω ∂P, α ω = β ω := by
  refine ae_eq_of_forall_measurableSet (fun ω => inferInstance) fun B hB => ?_
  filter_upwards [h.ae_tendsto hB (integrable_kernel_real hB),
    h'.ae_tendsto hB (integrable_kernel_real hB)] with ω h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (tendsto_nhds_unique h1 h2)



theorem PredictiveLimit.exists_densities [IsFiniteMeasure ν] (h : PredictiveLimit P ℱ p α)
    (hα : ∀ᵐ ω ∂P, α ω ≪ ν) :
    ∃ (f : ℕ → Ω × S → ℝ≥0∞) (g : Ω × S → ℝ≥0∞), (∀ n, Measurable (f n)) ∧ Measurable g ∧
      (∀ᵐ ω ∂P, ∀ n, p n ω = ν.withDensity fun y => f n (ω, y)) ∧
      (∀ᵐ ω ∂P, α ω = ν.withDensity fun y => g (ω, y)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ y ∂ν, Tendsto (fun n => f n (ω, y)) atTop (𝓝 (g (ω, y))) := by
  set r : Ω × S → ℝ≥0∞ := fun z => Kernel.rnDeriv α (Kernel.const Ω ν) z.1 z.2 with hr
  have hrm : Measurable r := Kernel.measurable_rnDeriv _ _
  have h1 : ∀ᵐ ω ∂P, α ω = ν.withDensity fun y => r (ω, y) := by
    filter_upwards [hα] with ω hω
    have h2 := (Kernel.rnDeriv_eq_rnDeriv_measure (κ := α) (η := Kernel.const Ω ν) (a := ω))
    rw [Kernel.const_apply] at h2
    rw [withDensity_congr_ae h2, Measure.withDensity_rnDeriv_eq _ _ hω]
  have hr1 : ∫⁻ z, r z ∂(P.prod ν) ≠ ∞ := by
    rw [lintegral_prod _ hrm.aemeasurable]
    refine ne_of_eq_of_ne (b := 1) ?_ ENNReal.one_ne_top
    calc ∫⁻ ω, ∫⁻ y, r (ω, y) ∂ν ∂P = ∫⁻ _, 1 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [h1] with ω hω
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hω, measure_univ]
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  set F : Ω × S → ℝ := fun z => (r z).toReal with hFdef
  have hF : Integrable F (P.prod ν) :=
    integrable_toReal_of_lintegral_ne_top hrm.aemeasurable hr1
  have h0 (z : Ω × S) : 0 ≤ F z := ENNReal.toReal_nonneg
  have h2 (B : Set S) (hB : MeasurableSet B) :
      (fun ω => (α ω).real B) =ᵐ[P] fun ω => ∫ y in B, F (ω, y) ∂ν := by
    filter_upwards [h1] with ω hω
    have h3 : ∫⁻ y, r (ω, y) ∂ν ≠ ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hω]
      exact measure_ne_top _ _
    have h4 : Measurable fun y => r (ω, y) := hrm.comp measurable_prodMk_left
    rw [integral_toReal h4.aemeasurable (ae_restrict_of_ae (ae_lt_top h4 h3)), Measure.real,
      hω, withDensity_apply _ hB]
  refine ⟨fun n z => ENNReal.ofReal (((P.prod ν)[F | (ℱ n).prod mS]) z),
    fun z => ENNReal.ofReal (((P.prod ν)[F | (⨆ n, ℱ n).prod mS]) z),
    fun n => measurable_condExp_prod (ℱ.le n) F,
    measurable_condExp_prod (iSup_filtration_le ℱ) F, ?_, ?_, ?_⟩
  · refine ae_all_iff.2 fun n => ae_eq_withDensity_condExp (ℱ.le n) hF h0
      (fun ω => inferInstance) fun B hB => ?_
    exact (h.condExp n hB).trans (condExp_congr_ae (h2 B hB))
  · refine ae_eq_withDensity_condExp (iSup_filtration_le ℱ) hF h0
      (fun ω => inferInstance) fun B hB => ?_
    have h3 := condExp_of_aestronglyMeasurable' (iSup_filtration_le ℱ) (h.terminal hB)
      (integrable_kernel_real hB)
    exact h3.symm.trans (condExp_congr_ae (h2 B hB))
  · have h3 := tendsto_ae_condExp (μ := P.prod ν) (ℱ := prodFiltration ℱ S) F
    rw [iSup_prodFiltration] at h3
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with ω hω
    filter_upwards [hω] with y hy
    exact (ENNReal.continuous_ofReal.tendsto _).comp hy

end Limit

section Theorem1

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S]



theorem absolutelyContinuous_of_tendsto_tvDist {p : ℕ → Measure S} {q ν : Measure S}
    [∀ n, IsProbabilityMeasure (p n)] [IsProbabilityMeasure q] (h : ∀ n, p n ≪ ν)
    (ht : Tendsto (fun n => tvDist (p n) q / 2) atTop (𝓝 0)) : q ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h1 (n : ℕ) : q.real N ≤ tvDist (p n) q / 2 := by
    have h2 := GaussianInterval.abs_real_sub_le_half_tvDist (p n) q hN
    rwa [measureReal_def, h n h0, ENNReal.toReal_zero, zero_sub, abs_neg,
      abs_of_nonneg measureReal_nonneg] at h2
  have h4 : q.real N ≤ 0 := ge_of_tendsto' ht h1
  exact (measureReal_eq_zero_iff).1 (le_antisymm h4 measureReal_nonneg)

variable {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {p : ℕ → Ω → Measure S} {α : Kernel Ω S}
  [MeasurableSpace.CountablyGenerated S] [IsProbabilityMeasure P] [IsMarkovKernel α]
  [∀ n ω, IsProbabilityMeasure (p n ω)] {ν : Measure S}




theorem PredictiveLimit.ae_absolutelyContinuous_iff [SFinite ν] (h : PredictiveLimit P ℱ p α) :
    (∀ᵐ ω ∂P, α ω ≪ ν) ↔
      (∀ᵐ ω ∂P, Tendsto (fun n => tvDist (p n ω) (α ω) / 2) atTop (𝓝 0)) ∧
        ∀ n, ∀ᵐ ω ∂P, p n ω ≪ ν := by
  constructor
  · intro hα
    obtain ⟨f, g, hf, hg, h1, h2, h3⟩ := h.exists_densities (ν := ν.toFinite)
      (hα.mono fun ω hω => hω.trans (absolutelyContinuous_toFinite ν))
    refine ⟨?_, fun n => ?_⟩
    · filter_upwards [h1, h2, h3] with ω h4 h5 h6
      have h7 (n : ℕ) : IsProbabilityMeasure (ν.toFinite.withDensity fun y => f n (ω, y)) :=
        h4 n ▸ inferInstance
      have h8 : IsProbabilityMeasure (ν.toFinite.withDensity fun y => g (ω, y)) :=
        h5 ▸ inferInstance
      have h9 := tendsto_half_tvDist_withDensity (μ := ν.toFinite) (f := fun n y => f n (ω, y))
        (g := fun y => g (ω, y)) (fun n => (hf n).comp measurable_prodMk_left)
        (hg.comp measurable_prodMk_left) h6
      refine h9.congr fun n => ?_
      rw [h4 n, h5]
    · filter_upwards [h1] with ω h4
      rw [h4 n]
      exact (withDensity_absolutelyContinuous _ _).trans (toFinite_absolutelyContinuous ν)
  · rintro ⟨h1, h2⟩
    filter_upwards [h1, ae_all_iff.2 h2] with ω h3 h4
    exact absolutelyContinuous_of_tendsto_tvDist h4 h3

end Theorem1

end CovarianceLoss.Intervention
