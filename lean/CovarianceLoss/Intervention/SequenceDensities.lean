import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Intervention.DensityMoments
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous





















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {Q : (n : ℕ) → Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)]

section Laws

variable [MeasurableSpace.CountablyGenerated E]
  (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (ν : Measure E) [SigmaFinite ν]

include h



theorem map_samplePrefix_succ_absolutelyContinuous_iff (k : ℕ) :
    P.map (samplePrefix (k + 1)) ≪ Measure.pi (fun _ : Fin (k + 1) => ν) ↔
      P.map (samplePrefix k) ≪ Measure.pi (fun _ : Fin k => ν) ∧
        ∀ᵐ ω ∂P, Q k (samplePrefix k ω) ≪ ν := by
  set e : (Fin (k + 1) → E) ≃ᵐ (Fin k → E) × E :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last k)).trans MeasurableEquiv.prodComm
    with he
  have h1 : (Measure.pi fun _ : Fin (k + 1) => ν).map e =
      (Measure.pi fun _ : Fin k => ν).prod ν :=
    (Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) (Fin.last k))).map_eq
  have h2 : (P.map (samplePrefix (k + 1))).map e = P.map (samplePrefix k) ⊗ₘ Q k := by
    rw [← (h k).map_eq, Measure.map_map e.measurable (measurable_samplePrefix _)]
    congr 1
    funext ω
    refine Prod.ext (funext fun i => ?_) ?_
    · change (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last k)
        (samplePrefix (k + 1) ω)).2 i = ω i
      simp [samplePrefix, Fin.init]
    · change (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last k)
        (samplePrefix (k + 1) ω)).1 = ω k
      simp [samplePrefix]
  have h3 : P.map (samplePrefix (k + 1)) ≪ Measure.pi (fun _ : Fin (k + 1) => ν) ↔
      P.map (samplePrefix k) ⊗ₘ Q k ≪
        (Measure.pi fun _ : Fin k => ν) ⊗ₘ Kernel.const _ ν.toFinite := by
    rw [Measure.compProd_const, ← h2]
    have h4 : (Measure.pi fun _ : Fin k => ν).prod ν ≪
        (Measure.pi fun _ : Fin k => ν).prod ν.toFinite :=
      Measure.AbsolutelyContinuous.rfl.prod (absolutelyContinuous_toFinite ν)
    have h5 : (Measure.pi fun _ : Fin k => ν).prod ν.toFinite ≪
        (Measure.pi fun _ : Fin k => ν).prod ν :=
      Measure.AbsolutelyContinuous.rfl.prod (toFinite_absolutelyContinuous ν)
    constructor
    · intro h6
      have h7 := h6.map e.measurable
      rw [h1] at h7
      exact h7.trans h4
    · intro h6
      have h7 := (h6.trans h5).map e.symm.measurable
      rwa [← h1, MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h7
  rw [h3, Measure.absolutelyContinuous_compProd_iff']
  refine and_congr_right fun _ => ?_
  rw [ae_map_iff (measurable_samplePrefix k).aemeasurable
    (Kernel.measurableSet_absolutelyContinuous _ _)]
  exact ⟨fun h4 => h4.mono fun ω hω => hω.trans (toFinite_absolutelyContinuous ν),
    fun h4 => h4.mono fun ω hω => hω.trans (absolutelyContinuous_toFinite ν)⟩



theorem forall_map_samplePrefix_absolutelyContinuous_iff :
    (∀ k, P.map (samplePrefix k) ≪ Measure.pi (fun _ : Fin k => ν)) ↔
      ∀ k, ∀ᵐ ω ∂P, Q k (samplePrefix k ω) ≪ ν := by
  refine ⟨fun h1 k => ((map_samplePrefix_succ_absolutelyContinuous_iff h ν k).1
    (h1 (k + 1))).2, fun h1 k => ?_⟩
  induction k with
  | zero =>
    refine Measure.AbsolutelyContinuous.mk fun A _ h0 => ?_
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact measure_empty
    · rw [Subsingleton.eq_univ_of_nonempty hA, Measure.pi_univ, Finset.univ_eq_empty,
        Finset.prod_empty] at h0
      exact absurd h0 one_ne_zero
  | succ k ih => exact (map_samplePrefix_succ_absolutelyContinuous_iff h ν k).2 ⟨ih, h1 k⟩




theorem ae_absolutelyContinuous_iff_finite_laws {α : Kernel (ℕ → E) E} [IsMarkovKernel α]
    (hα : PredictiveLimit P (prefixFiltration E) (fun k ω => Q k (samplePrefix k ω)) α) :
    (∀ᵐ ω ∂P, α ω ≪ ν) ↔
      (∀ᵐ ω ∂P, Tendsto (fun k => tvDist (Q k (samplePrefix k ω)) (α ω) / 2) atTop (𝓝 0)) ∧
        ∀ k, P.map (samplePrefix k) ≪ Measure.pi (fun _ : Fin k => ν) := by
  rw [forall_map_samplePrefix_absolutelyContinuous_iff h]
  exact hα.ae_absolutelyContinuous_iff

end Laws

 
theorem eq_withDensity_of_toFinite {ν p : Measure E} [SigmaFinite ν] [IsFiniteMeasure p]
    (hp : p ≪ ν) {g : E → ℝ≥0∞} (hg : Measurable g)
    (hgp : g =ᵐ[ν.toFinite] p.rnDeriv ν.toFinite) :
    p = ν.withDensity (ν.toFinite.rnDeriv ν * g) := by
  have h1 : p = ν.toFinite.withDensity g := by
    rw [withDensity_congr_ae hgp]
    exact (Measure.withDensity_rnDeriv_eq _ _ (hp.trans (absolutelyContinuous_toFinite ν))).symm
  have h2 : ν.toFinite = ν.withDensity (ν.toFinite.rnDeriv ν) :=
    (Measure.withDensity_rnDeriv_eq _ _ (toFinite_absolutelyContinuous ν)).symm
  rw [withDensity_mul ν (Measure.measurable_rnDeriv _ _) hg, ← h2]
  exact h1



theorem exists_predictive_densities [MeasurableSpace.CountablyGenerated E]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (ν : Measure E)
    [SigmaFinite ν] (hl : ∀ k, P.map (samplePrefix k) ≪ Measure.pi (fun _ : Fin k => ν)) :
    ∃ f, IsPredictiveDensity P (fun k ω => Q k (samplePrefix k ω)) ν f := by
  have h1 := (forall_map_samplePrefix_absolutelyContinuous_iff h ν).1 hl
  set κ : ℕ → Kernel (ℕ → E) E := fun k => (Q k).comap (samplePrefix k) (measurable_samplePrefix k)
  set r : ℕ → (ℕ → E) × E → ℝ≥0∞ := fun k z =>
    ν.toFinite.rnDeriv ν z.2 * Kernel.rnDeriv (κ k) (Kernel.const _ ν.toFinite) z.1 z.2 with hr
  have hrm (k : ℕ) : Measurable (r k) :=
    ((Measure.measurable_rnDeriv _ _).comp measurable_snd).mul (Kernel.measurable_rnDeriv _ _)
  refine ⟨fun k z => (r k z).toReal, fun k => (hrm k).ennreal_toReal,
    fun k z => ENNReal.toReal_nonneg, fun k => ?_⟩
  filter_upwards [h1 k] with ω hω
  have h3 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ k) (η := Kernel.const _ ν.toFinite)
    (a := ω)
  rw [Kernel.const_apply] at h3
  have h2 : Q k (samplePrefix k ω) = ν.withDensity fun y => r k (ω, y) :=
    eq_withDensity_of_toFinite hω (Kernel.measurable_rnDeriv_right _ _ ω) h3
  have h6 : ∀ᵐ y ∂ν, r k (ω, y) < ∞ := by
    refine ae_lt_top ((hrm k).comp measurable_prodMk_left) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h2]
    exact measure_ne_top _ _
  rw [h2]
  refine withDensity_congr_ae ?_
  filter_upwards [h6] with y hy
  exact (ENNReal.ofReal_toReal hy.ne).symm








theorem predictive_densities_criterion [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    {ν : Measure E} [SigmaFinite ν] {α : Kernel (ℕ → E) E} [IsMarkovKernel α]
    (hα : PredictiveLimit P (prefixFiltration E) (fun k ω => Q k (samplePrefix k ω)) α)
    {f : ℕ → (ℕ → E) × E → ℝ}
    (hf : IsPredictiveDensity P (fun k ω => Q k (samplePrefix k ω)) ν f) :
    ((∀ᵐ ω ∂P, α ω ≪ ν) ↔ ∀ K : Set E, IsCompact K → ν K < ∞ →
      ∀ᵐ ω ∂P, UniformIntegrable (fun k y => f (k + 1) (ω, y)) 1 (ν.restrict K)) ∧
    ((∀ K : Set E, IsCompact K → ν K < ∞ → ∃ r : ℝ, 1 < r ∧
      ∀ᵐ ω ∂P, ⨆ k, ∫⁻ y in K, ENNReal.ofReal (f (k + 1) (ω, y)) ^ r ∂ν < ∞) →
        ∀ᵐ ω ∂P, α ω ≪ ν) ∧
    ∀ K : Set E, IsCompact K → ν K < ∞ → ∀ r : ℝ, 1 < r →
      ⨆ k, ∫⁻ ω, ∫⁻ y in K, ENNReal.ofReal (f (k + 1) (ω, y)) ^ r ∂ν ∂P < ∞ →
        ∀ᵐ ω ∂P, ⨆ k, ∫⁻ y in K, ENNReal.ofReal (f (k + 1) (ω, y)) ^ r ∂ν < ∞ :=
  ⟨(hα.shift 1).ae_absolutelyContinuous_iff_uniformIntegrable (hf.shift 1),
    (hα.shift 1).ae_absolutelyContinuous_of_moments (hf.shift 1), fun _ hK hνK _ hr hb =>
      (hα.shift 1).ae_iSup_lintegral_rpow_lt_top (hf.shift 1) hK.measurableSet hνK hr.le hb⟩

end CovarianceLoss.Intervention
