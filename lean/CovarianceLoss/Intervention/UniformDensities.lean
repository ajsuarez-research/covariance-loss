import CovarianceLoss.Intervention.PredictiveDensities
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.SeparableMeasure























namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology symmDiff

section Path

variable {S : Type*} [mS : MeasurableSpace S]

theorem eLpNorm_one_restrict_eq_withDensity {ν : Measure S} {g : S → ℝ} (hg : Measurable g)
    (h0 : ∀ y, 0 ≤ g y) {A : Set S} (hA : MeasurableSet A) :
    eLpNorm g 1 (ν.restrict A) = ν.withDensity (fun y => ENNReal.ofReal (g y)) A := by
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, withDensity_apply _ hA]
  exact lintegral_congr fun y => Real.eNorm_of_nonneg (h0 y)





theorem absolutelyContinuous_of_unifIntegrable {p : ℕ → Measure S} {q ν : Measure S}
    [IsFiniteMeasure q] {C : Set (Set S)} (hC : IsSetAlgebra C)
    (hg : mS = MeasurableSpace.generateFrom C) {K : ℕ → Set S} (hK : ∀ i, MeasurableSet (K i))
    (hνK : ∀ i, ν (K i) < ∞) {f : ℕ → S → ℝ} (hf : ∀ n, Measurable (f n))
    (h0 : ∀ n y, 0 ≤ f n y) (hp : ∀ n, p n = ν.withDensity fun y => ENNReal.ofReal (f n y))
    (ht : ∀ i, ∀ t ∈ C, Tendsto (fun n => p n (t ∩ K i)) atTop (𝓝 (q (t ∩ K i))))
    (hH : q (⋃ i, K i)ᶜ = 0) (hu : ∀ i, UnifIntegrable f 1 (ν.restrict (K i))) : q ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have h1 (i : ℕ) : q (N ∩ K i) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') ENNReal.ofNat_ne_top
    obtain ⟨δ, hδ, hs⟩ := unifIntegrable_iff.1 (hu i) _ hε2
    set r : ℝ≥0∞ := min δ (ε / 2) with hr
    have hr0 : 0 < r := lt_min hδ hε2
    have hrt : r ≠ ∞ := ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero)
      (min_le_right _ _)
    have : IsFiniteMeasure (ν.restrict (K i)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hνK i⟩
    have hd : (ν.restrict (K i) + q).MeasureDense C :=
      Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ hC hg
    obtain ⟨t, htC, htN⟩ := hd.approx N hN (measure_ne_top _ _) r.toReal
      (ENNReal.toReal_pos hr0.ne' hrt)
    rw [ENNReal.ofReal_toReal hrt, add_apply] at htN
    have htm : MeasurableSet t := hd.measurable t htC
    have hsub (A B : Set S) : A ⊆ B ∪ B ∆ A := fun y hy => by
      by_cases hB : y ∈ B
      · exact Or.inl hB
      · exact Or.inr (Or.inr ⟨hy, hB⟩)
    have h2 : ν.restrict (K i) t ≤ δ := by
      refine (measure_mono (hsub t N)).trans ((measure_union_le _ _).trans ?_)
      rw [Measure.restrict_apply hN, measure_mono_null Set.inter_subset_left hN0, zero_add]
      exact (le_self_add.trans htN.le).trans (min_le_left _ _)
    have h3 (n : ℕ) : p n (t ∩ K i) ≤ ε / 2 := by
      have h4 := hs n t h2
      rwa [Measure.restrict_restrict htm,
        eLpNorm_one_restrict_eq_withDensity (hf n) (h0 n) (htm.inter (hK i)), ← hp n] at h4
    have h5 : q (t ∩ K i) ≤ ε / 2 := le_of_tendsto' (ht i t htC) h3
    have h6 : N ∩ K i ⊆ t ∩ K i ∪ N ∆ t := fun y hy => by
      by_cases hB : y ∈ t
      · exact Or.inl ⟨hB, hy.2⟩
      · exact Or.inr (Or.inl ⟨hy.1, hB⟩)
    rw [zero_add, ← ENNReal.add_halves (ε : ℝ≥0∞)]
    refine (measure_mono h6).trans ((measure_union_le _ _).trans (add_le_add h5 ?_))
    exact (le_add_self.trans htN.le).trans (min_le_right _ _)
  refine measure_mono_null (fun y hy => ?_) (measure_union_null (measure_iUnion_null h1) hH)
  by_cases h : y ∈ ⋃ i, K i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact Or.inl (Set.mem_iUnion.2 ⟨i, hy, hi⟩)
  · exact Or.inr h



theorem uniformIntegrable_of_tendsto_tvDist {p : ℕ → Measure S} {q ν : Measure S}
    [∀ n, IsProbabilityMeasure (p n)] [IsProbabilityMeasure q] [SigmaFinite ν]
    {f : ℕ → S → ℝ} (hf : ∀ n, Measurable (f n)) (h0 : ∀ n y, 0 ≤ f n y)
    (hp : ∀ n, p n = ν.withDensity fun y => ENNReal.ofReal (f n y)) (hq : q ≪ ν)
    (ht : Tendsto (fun n => tvDist (p n) q / 2) atTop (𝓝 0)) : UniformIntegrable f 1 ν := by
  have hn (n : ℕ) : eLpNorm (f n) 1 ν = 1 := by
    rw [← Measure.restrict_univ (μ := ν),
      eLpNorm_one_restrict_eq_withDensity (hf n) (h0 n) MeasurableSet.univ, ← hp n, measure_univ]
  have hm (n : ℕ) : MemLp (f n) 1 ν :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ((hn n).trans_lt ENNReal.one_lt_top)
  set g : S → ℝ := fun y => (q.rnDeriv ν y).toReal with hgdef
  have hgme : Measurable g := (Measure.measurable_rnDeriv q ν).ennreal_toReal
  have hg0 (y : S) : 0 ≤ g y := ENNReal.toReal_nonneg
  have hgq : q = ν.withDensity fun y => ENNReal.ofReal (g y) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq q ν hq]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top q ν] with y hy
    exact (ENNReal.ofReal_toReal hy.ne).symm
  have hgm : MemLp g 1 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, ← Measure.restrict_univ (μ := ν),
      eLpNorm_one_restrict_eq_withDensity hgme hg0 MeasurableSet.univ, ← hgq, measure_univ]
    exact ENNReal.one_lt_top
  have hreal {r : Measure S} [IsProbabilityMeasure r] {u : S → ℝ} (hu0 : ∀ y, 0 ≤ u y)
      (hum : MemLp u 1 ν) (hr : r = ν.withDensity fun y => ENNReal.ofReal (u y)) {A : Set S}
      (hA : MeasurableSet A) : ∫ y in A, u y ∂ν = r.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0)
      hum.aestronglyMeasurable.restrict, measureReal_def, hr, withDensity_apply _ hA]
  have hbd (n : ℕ) : eLpNorm (f n - g) 1 ν ≤ ENNReal.ofReal (4 * (tvDist (p n) q / 2)) := by
    have hi : Integrable (f n - g) ν := memLp_one_iff_integrable.1 ((hm n).sub hgm)
    have hgi : Integrable g ν := memLp_one_iff_integrable.1 hgm
    have hfi : Integrable (f n) ν := memLp_one_iff_integrable.1 (hm n)
    have hA : MeasurableSet {y | g y ≤ f n y} := measurableSet_le hgme (hf n)
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_add_compl hA hi.norm]
    have h1 : ∫ y in {y | g y ≤ f n y}, ‖(f n - g) y‖ ∂ν =
        (p n).real {y | g y ≤ f n y} - q.real {y | g y ≤ f n y} := by
      rw [← hreal (h0 n) (hm n) (hp n) hA, ← hreal hg0 hgm hgq hA,
        ← integral_sub hfi.integrableOn hgi.integrableOn]
      refine setIntegral_congr_fun hA fun y hy => ?_
      exact Real.norm_of_nonneg (sub_nonneg.2 hy)
    have h2 : ∫ y in {y | g y ≤ f n y}ᶜ, ‖(f n - g) y‖ ∂ν =
        q.real {y | g y ≤ f n y}ᶜ - (p n).real {y | g y ≤ f n y}ᶜ := by
      rw [← hreal (h0 n) (hm n) (hp n) hA.compl, ← hreal hg0 hgm hgq hA.compl,
        ← integral_sub hgi.integrableOn hfi.integrableOn]
      refine setIntegral_congr_fun hA.compl fun y hy => ?_
      have hy' : f n y < g y := not_le.1 hy
      change ‖f n y - g y‖ = g y - f n y
      rw [Real.norm_of_nonpos (sub_nonpos.2 hy'.le), neg_sub]
    have h3 := GaussianInterval.abs_real_sub_le_half_tvDist (p n) q hA
    have h4 := GaussianInterval.abs_real_sub_le_half_tvDist (p n) q hA.compl
    have h5 : 0 ≤ tvDist (p n) q := tvDist_nonneg
    rw [h1, h2]
    linarith [abs_le.1 h3, abs_le.1 h4, (abs_le.1 h3).2, (abs_le.1 h4).1]
  have hlim : Tendsto (fun n => eLpNorm (f n - g) 1 ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => bot_le) hbd
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (ht.const_mul 4)
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    exact h1
  refine ⟨unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top hm hgm hlim, ?_⟩
  simp_rw [hn, ciSup_const]
  exact ENNReal.one_lt_top



theorem exists_compact_exhaustion [TopologicalSpace S] [PolishSpace S] [BorelSpace S]
    (ν : Measure S) [SigmaFinite ν] :
    ∃ K : ℕ → Set S, (∀ i, IsCompact (K i)) ∧ (∀ i, ν (K i) < ∞) ∧ ν (⋃ i, K i)ᶜ = 0 := by
  have h (n m : ℕ) := (measurableSet_spanningSets ν n).exists_isCompact_sdiff_lt
    (measure_spanningSets_lt_top ν n).ne
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (m + 1)))
  choose K hKs hKc hKε using h
  refine ⟨fun i => K i.unpair.1 i.unpair.2, fun i => hKc _ _, fun i =>
    (measure_mono (hKs _ _)).trans_lt (measure_spanningSets_lt_top ν _), ?_⟩
  have h1 (n : ℕ) : ν (spanningSets ν n \ ⋃ m, K n m) = 0 := by
    have h2 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    exact le_antisymm (ge_of_tendsto' h2 fun m => (measure_mono
      (Set.sdiff_subset_sdiff_right (Set.subset_iUnion _ m))).trans (hKε n m).le) bot_le
  refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null h1)
  have h2 : y ∈ ⋃ n, spanningSets ν n := by
    rw [iUnion_spanningSets]
    exact Set.mem_univ y
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h2
  refine Set.mem_iUnion.2 ⟨n, hn, fun h3 => hy ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h3
  refine Set.mem_iUnion.2 ⟨Nat.pair n m, ?_⟩
  simpa using hm

end Path

section Theorem4

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S]
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {p : ℕ → Ω → Measure S} {α : Kernel Ω S}
  [IsProbabilityMeasure P] [IsMarkovKernel α] [∀ n ω, IsProbabilityMeasure (p n ω)]
  {ν : Measure S} {f : ℕ → Ω × S → ℝ}

 
theorem PredictiveLimit.ae_absolutelyContinuous_of_unifIntegrable
    [MeasurableSpace.CountablyGenerated S] (h : PredictiveLimit P ℱ p α) {K : ℕ → Set S}
    (hK : ∀ i, MeasurableSet (K i)) (hνK : ∀ i, ν (K i) < ∞) (hH : ν (⋃ i, K i)ᶜ = 0)
    (hf : IsPredictiveDensity P p ν f)
    (hu : ∀ i, ∀ᵐ ω ∂P, UnifIntegrable (fun n y => f n (ω, y)) 1 (ν.restrict (K i))) :
    ∀ᵐ ω ∂P, α ω ≪ ν := by
  set C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet S) with hCdef
  have hC : C.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hg : mS = MeasurableSpace.generateFrom C := by
    rw [hCdef, generateFrom_generateSetAlgebra_eq,
      MeasurableSpace.generateFrom_countableGeneratingSet]
  have hm : ∀ B ∈ C, MeasurableSet B := fun B hB => by
    rw [hg]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hconv (B : Set S) (hB : MeasurableSet B) :
      ∀ᵐ ω ∂P, Tendsto (fun n => p n ω B) atTop (𝓝 (α ω B)) := by
    filter_upwards [h.ae_tendsto hB (integrable_kernel_real hB)] with ω hω
    exact (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) (measure_ne_top _ _)).1 hω
  have hHm : MeasurableSet (⋃ i, K i)ᶜ := (MeasurableSet.iUnion hK).compl
  filter_upwards [ae_all_iff.2 hf.eq_withDensity, ae_all_iff.2 hu, hconv _ hHm,
    ae_all_iff.2 fun i => (ae_ball_iff hC).2 fun t ht => hconv _ ((hm t ht).inter (hK i))]
    with ω h1 h2 h3 h4
  refine absolutelyContinuous_of_unifIntegrable (p := fun n => p n ω)
    isSetAlgebra_generateSetAlgebra hg hK hνK
    (fun n => (hf.measurable n).comp measurable_prodMk_left) (fun n y => hf.nonneg n (ω, y))
    h1 h4 ?_ h2
  refine tendsto_nhds_unique h3 ?_
  have h5 (n : ℕ) : p n ω (⋃ i, K i)ᶜ = 0 := by
    rw [h1 n]
    exact withDensity_absolutelyContinuous _ _ hH
  simp_rw [h5]
  exact tendsto_const_nhds






theorem PredictiveLimit.ae_absolutelyContinuous_iff_uniformIntegrable [TopologicalSpace S]
    [PolishSpace S] [BorelSpace S] [SigmaFinite ν] (h : PredictiveLimit P ℱ p α)
    (hf : IsPredictiveDensity P p ν f) :
    (∀ᵐ ω ∂P, α ω ≪ ν) ↔ ∀ K : Set S, IsCompact K → ν K < ∞ →
      ∀ᵐ ω ∂P, UniformIntegrable (fun n y => f n (ω, y)) 1 (ν.restrict K) := by
  constructor
  · intro hα K _ _
    filter_upwards [hα, (h.ae_absolutelyContinuous_iff.1 hα).1,
      ae_all_iff.2 hf.eq_withDensity] with ω h1 h2 h3
    have h4 := uniformIntegrable_of_tendsto_tvDist (f := fun n y => f n (ω, y))
      (fun n => (hf.measurable n).comp measurable_prodMk_left) (fun n y => hf.nonneg n (ω, y))
      h3 h1 h2
    exact ⟨h4.unifIntegrable.restrict K,
      (iSup_mono fun n => eLpNorm_restrict_le _ _ _ _).trans_lt h4.iSup_eLpNorm_lt⟩
  · intro hu
    obtain ⟨K, hKc, hKν, hKH⟩ := exists_compact_exhaustion ν
    exact h.ae_absolutelyContinuous_of_unifIntegrable (fun i => (hKc i).measurableSet) hKν hKH
      hf fun i => (hu (K i) (hKc i) (hKν i)).mono fun ω hω => hω.unifIntegrable

end Theorem4

end CovarianceLoss.Intervention
