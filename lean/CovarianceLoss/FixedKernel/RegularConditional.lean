import CovarianceLoss.GeneralGains.RegularConditional
import CovarianceLoss.RefiningStrategies.EmpiricalMeasures








































namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

section Conditional

variable {E : Type u} {m mE : MeasurableSpace E} {q : Measure E} {K : Kernel E E}




structure IsConditionalGiven {E : Type u} {mE : MeasurableSpace E} (q : Measure E)
    (K : Kernel E E) (m : MeasurableSpace E) : Prop where
  le : m ≤ mE
  measurable_apply : ∀ A, MeasurableSet[mE] A → Measurable[m] fun x => K x A
  setLIntegral : ∀ A G, MeasurableSet[mE] A → MeasurableSet[m] G →
    ∫⁻ x in G, K x A ∂q = q (A ∩ G)




def IsProper {E : Type u} {mE : MeasurableSpace E} (q : Measure E) (K : Kernel E E)
    (m : MeasurableSpace E) : Prop :=
  ∃ F, MeasurableSet[m] F ∧ q F = 1 ∧
    ∀ x ∈ F, ∀ A, MeasurableSet[m] A → K x A = A.indicator (fun _ => (1 : ℝ≥0∞)) x




theorem IsConditionalGiven.isRegularConditional [IsFiniteMeasure q] [IsMarkovKernel K]
    (h : IsConditionalGiven q K m) : GeneralGains.IsRegularConditional q K := by
  refine ⟨m, h.le, fun A hA => ?_⟩
  have hgm : Measurable[m] fun x => (K x).real A := (h.measurable_apply A hA).ennreal_toReal
  have hg : Integrable (fun x => (K x).real A) q :=
    Integrable.of_bound (K.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  refine ae_eq_condExp_of_forall_setIntegral_eq h.le ((integrable_const _).indicator hA)
    (fun G _ _ => hg.integrableOn) (fun G hG _ => ?_) hgm.stronglyMeasurable.aestronglyMeasurable
  have h1 : ∫ x in G, (K x).real A ∂q = (∫⁻ x in G, K x A ∂q).toReal :=
    integral_toReal (K.measurable_coe hA).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)
  rw [h1, h.setLIntegral A G hA hG, integral_indicator_const _ hA, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply hA]

 
theorem IsConditionalGiven.comp_eq (h : IsConditionalGiven q K m) : K ∘ₘ q = q := by
  ext A hA
  have h1 := h.setLIntegral A Set.univ hA MeasurableSet.univ
  rw [Measure.restrict_univ, Set.inter_univ] at h1
  rw [Measure.bind_apply hA K.aemeasurable, h1]



theorem IsConditionalGiven.ae_comp_row [StandardBorelSpace E] [IsProbabilityMeasure q]
    [IsMarkovKernel K] (h : IsConditionalGiven q K m) : ∀ᵐ x ∂q, K ∘ₘ K x = K x :=
  (GeneralGains.isRegularConditional_iff.1 h.isRegularConditional).2



theorem ae_row_eq_of_ae [StandardBorelSpace E] [IsProbabilityMeasure q] [IsMarkovKernel K]
    (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) : ∀ᵐ x ∂q, ∀ᵐ y ∂K x, K y = K x := by
  obtain ⟨K', hM, hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
  have h1 := ae_row_eq hq' hK'
  have h2 : ∀ᵐ x ∂q, ∀ᵐ y ∂K x, K' y = K y := by
    have h3 : ∀ᵐ y ∂(K ∘ₘ q), K' y = K y := by
      rw [hq]
      exact hKK
    exact Measure.ae_ae_of_ae_comp h3
  filter_upwards [h1, h2, hKK] with x hx1 hx2 hx3
  rw [hx3] at hx1
  filter_upwards [hx1, hx2] with y hy1 hy2
  rw [← hy2, hy1]



theorem IsConditionalGiven.ae_row_eq [StandardBorelSpace E] [IsProbabilityMeasure q]
    [IsMarkovKernel K] (h : IsConditionalGiven q K m) : ∀ᵐ x ∂q, ∀ᵐ y ∂K x, K y = K x :=
  ae_row_eq_of_ae h.comp_eq h.ae_comp_row



theorem isConditionalGiven_comap_row [StandardBorelSpace E] [IsProbabilityMeasure q]
    [IsMarkovKernel K] (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) :
    IsConditionalGiven q K (MeasurableSpace.comap (row K) inferInstance) := by
  have hrow := ae_row_eq_of_ae hq hK
  refine ⟨measurable_row.comap_le, fun A hA => ?_, fun A G hA hG => ?_⟩
  · exact ((evaluation E).measurable_coe hA).comp (comap_measurable (row K))
  · obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hG
    have hG' : MeasurableSet (row K ⁻¹' S) := measurable_row hS
    have e : q (A ∩ row K ⁻¹' S) = ∫⁻ x, K x (A ∩ row K ⁻¹' S) ∂q := by
      conv_lhs => rw [← hq, Measure.bind_apply (hA.inter hG') K.aemeasurable]
    rw [e, ← lintegral_indicator hG']
    refine lintegral_congr_ae ?_
    filter_upwards [hrow] with x hx
    have h2 : ∀ᵐ y ∂K x, row K y = row K x := hx.mono fun y hy => Subtype.ext hy
    by_cases h : row K x ∈ S
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 h)]
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [h2] with y hy
      simp [hy, h]
    · rw [Set.indicator_of_notMem fun h' => h (Set.mem_preimage.1 h')]
      refine (measure_mono_null (fun y hy => ?_) (ae_iff.1 h2)).symm
      intro h3
      exact h (h3 ▸ hy.2)



theorem isProper_comap_row [StandardBorelSpace E] [IsProbabilityMeasure q] [IsMarkovKernel K]
    (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) :
    IsProper q K (MeasurableSpace.comap (row K) inferInstance) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure q
  have := probabilityMeasure_standardBorel E
  have hrow := ae_row_eq_of_ae hq hK
  let D : Set (ProbabilityMeasure E × E) := {z | row K z.2 = z.1}ᶜ
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun (measurable_row.comp measurable_snd) measurable_fst).compl
  let T : Set (ProbabilityMeasure E) := {p | evaluation E p (Prod.mk p ⁻¹' D) = 0}
  have hT : MeasurableSet T :=
    (Kernel.measurable_kernel_prodMk_left (κ := evaluation E) hD) (measurableSet_singleton 0)
  have hF (x : E) : row K x ∈ T ↔ ∀ᵐ y ∂K x, row K y = row K x := by
    rw [ae_iff]
    exact Iff.rfl
  refine ⟨row K ⁻¹' T, ⟨T, hT, rfl⟩, ?_, fun x hx A hA => ?_⟩
  · have h1 : ∀ᵐ x ∂q, x ∈ row K ⁻¹' T := by
      filter_upwards [hrow] with x hx
      exact (hF x).2 (hx.mono fun y hy => Subtype.ext hy)
    exact (mem_ae_iff_prob_eq_one (measurable_row hT)).1 h1
  · obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    have h2 : ∀ᵐ y ∂K x, row K y = row K x := (hF x).1 hx
    by_cases h : row K x ∈ S
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 h)]
      refine (mem_ae_iff_prob_eq_one (measurable_row hS)).1 ?_
      filter_upwards [h2] with y hy
      rw [Set.mem_preimage, hy]
      exact h
    · rw [Set.indicator_of_notMem fun h' => h (Set.mem_preimage.1 h')]
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h2)
      intro h3
      exact h (h3 ▸ hy)




theorem exists_isConditionalGiven_iff [StandardBorelSpace E] [IsProbabilityMeasure q]
    [IsMarkovKernel K] :
    (∃ m : MeasurableSpace E, IsConditionalGiven q K m ∧ IsProper q K m) ↔
      K ∘ₘ q = q ∧ ∀ᵐ x ∂q, K ∘ₘ K x = K x := by
  constructor
  · rintro ⟨m, h, -⟩
    exact ⟨h.comp_eq, h.ae_comp_row⟩
  · rintro ⟨hq, hK⟩
    exact ⟨_, isConditionalGiven_comap_row hq hK, isProper_comap_row hq hK⟩




theorem isRegularConditional_iff_exists [StandardBorelSpace E] [IsProbabilityMeasure q]
    [IsMarkovKernel K] :
    GeneralGains.IsRegularConditional q K ↔
      ∃ m : MeasurableSpace E, IsConditionalGiven q K m ∧ IsProper q K m :=
  GeneralGains.isRegularConditional_iff.trans exists_isConditionalGiven_iff.symm



theorem isConditionalGiven_id : IsConditionalGiven q (Kernel.id : Kernel E E) mE := by
  refine ⟨le_rfl, fun A hA => (Kernel.id : Kernel E E).measurable_coe hA, fun A G hA _ => ?_⟩
  have h1 : (fun x => (Kernel.id : Kernel E E) x A) = A.indicator 1 :=
    funext fun x => by rw [Kernel.id_apply, Measure.dirac_apply' _ hA]
  rw [h1, lintegral_indicator_one hA, Measure.restrict_apply hA]

end Conditional

section Urn

variable {E : Type u} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  [StandardBorelSpace E]




theorem IsUrnLaw.isCid_iff (h : IsUrnLaw q K a P) (ha : 0 < a) :
    IsCid P ↔ K ∘ₘ q = q ∧ ∀ᵐ x ∂q, K ∘ₘ K x = K x :=
  (h.tfae ha).out 1 3



theorem IsUrnLaw.reindex_iff (h : IsUrnLaw q K a P) (ha : 0 < a) :
    (∀ σ : ℕ → ℕ, Function.Injective σ → P.map (fun ω i => ω (σ i)) = P) ↔
      K ∘ₘ q = q ∧ ∀ᵐ x ∂q, K ∘ₘ K x = K x :=
  (h.tfae ha).out 4 3



theorem IsUrnLaw.isCid_iff_reindex (h : IsUrnLaw q K a P) (ha : 0 < a) :
    IsCid P ↔ ∀ σ : ℕ → ℕ, Function.Injective σ → P.map (fun ω i => ω (σ i)) = P :=
  (h.tfae ha).out 1 4

 
theorem IsUrnLaw.map_eval (h : IsUrnLaw q K a P) (ha : 0 < a) (hq : K ∘ₘ q = q)
    (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) (i : ℕ) : P.map (fun ω => ω i) = q := by
  have hs : Measurable fun (ω : ℕ → E) (k : ℕ) => ω (Equiv.swap 0 i k) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have e1 := h.map_reindex ha hq hK (Equiv.swap 0 i).injective
  have e2 : (fun ω : ℕ → E => ω i) = (fun ω => ω 0) ∘ fun ω k => ω (Equiv.swap 0 i k) := by
    funext ω
    change ω i = ω (Equiv.swap 0 i 0)
    rw [Equiv.swap_apply_left]
  rw [e2, ← Measure.map_map (measurable_pi_apply 0) hs, e1, h.map_zero ha]

 
theorem IsUrnLaw.ae_prefix (h : IsUrnLaw q K a P) (ha : 0 < a) (hq : K ∘ₘ q = q)
    (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) {p : E → Prop} (hp : ∀ᵐ x ∂q, p x) (n : ℕ) :
    ∀ᵐ z ∂(P.map (samplePrefix n)), ∀ i : Fin n, p (z i) := by
  refine ae_all_iff.2 fun i => ?_
  have hi : Measurable fun z : Fin n → E => z i := measurable_pi_apply i
  refine ae_of_ae_map (f := fun z : Fin n → E => z i) (p := p) hi.aemeasurable ?_
  rw [Measure.map_map hi (measurable_samplePrefix n),
    show (fun z : Fin n → E => z i) ∘ samplePrefix n = fun ω : ℕ → E => ω i from rfl,
    h.map_eval ha hq hK i]
  exact hp

variable [Nonempty E]



theorem IsUrnLaw.eq_workingLaw (h : IsUrnLaw q K a P) (ha : 0 < a) {K' : Kernel E E}
    [IsMarkovKernel K'] (hKK : ∀ᵐ x ∂q, K' x = K x) (hq' : K' ∘ₘ q = q)
    (hK' : ∀ x, K' ∘ₘ K' x = K' x) : P = (ofFixedKernel ha hq' hK').workingLaw := by
  have hQ := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha
  have hQ' := isMarkovKernel_cellOpinion (Q₀ := q) (K := K') ha
  have h1 : IsUrnLaw q K' a (ofFixedKernel ha hq' hK').workingLaw := fun n =>
    (ofFixedKernel ha hq' hK').workingLaw_predicts n
  have h2 : IsUrnLaw q K a (ofFixedKernel ha hq' hK').workingLaw := by
    intro n
    refine ⟨(h1 n).aemeasurable, ?_⟩
    rw [(h1 n).map_eq]
    refine Measure.compProd_congr ?_
    filter_upwards [h1.ae_prefix ha hq' (ae_of_all _ hK') hKK n] with z hz
    rw [cellOpinion_apply, cellOpinion_apply]
    simp only [hz]
  exact eq_of_predictions h h2

omit [StandardBorelSpace E] [Nonempty E] in


theorem rowStickLaw_congr_ae {K' : Kernel E E} [IsMarkovKernel K'] {s : ℝ} (hs : 0 < s)
    (hKK : ∀ᵐ x ∂q, K' x = K x) : rowStickLaw K' s hs q = rowStickLaw K s hs q := by
  have := isProbabilityMeasureBeta hs (zero_lt_one' ℝ)
  obtain ⟨e1, e2⟩ := rowStickLaw_eq_series K hs q
  obtain ⟨e1', e2'⟩ := rowStickLaw_eq_series K' hs q
  rw [e1, e1']
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q),
      ∀ k, K' (ω k).2 = K (ω k).2 := by
    refine ae_all_iff.2 fun k => ?_
    have hk : (Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q).map
        (fun ω => (ω k).2) = q := by
      have h2 : (Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q).map (fun ω => ω k) =
          (betaMeasure s 1).prod q :=
        Measure.infinitePi_map_eval (fun _ : ℕ => (betaMeasure s 1).prod q) k
      have h3 := Measure.map_map
        (μ := Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q) measurable_snd
        (show Measurable fun ω : ℕ → ℝ × E => ω k from measurable_pi_apply k)
      rw [h2] at h3
      exact h3.symm.trans Measure.snd_prod
    refine ae_of_ae_map (f := fun ω : ℕ → ℝ × E => (ω k).2) (p := fun x => K' x = K x)
      (measurable_pi_apply k).snd.aemeasurable ?_
    rw [hk]
    exact hKK
  refine Measure.map_congr ?_
  filter_upwards [e2, e2', h1] with ω hω hω' hk
  refine Subtype.ext ?_
  change (rowMix K' (stick ω) : Measure E) = (rowMix K (stick ω) : Measure E)
  rw [hω, hω']
  simp only [hk]

end Urn

section Directing

variable {E : Type u} [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ℕ → E} {μ μ' : Ω → ProbabilityMeasure E}



def IsDirecting (P : Measure Ω) (X : Ω → ℕ → E) (μ : Ω → ProbabilityMeasure E) : Prop :=
  ∀ A, MeasurableSet A → ∀ᵐ w ∂P, Tendsto
    (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, A.indicator (1 : E → ℝ) (X w i)) atTop
    (𝓝 ((μ w : Measure E).real A))

 
theorem IsDirecting.ae_eq [StandardBorelSpace E] (h : IsDirecting P X μ)
    (h' : IsDirecting P X μ') : μ =ᵐ[P] μ' := by
  have he := measurableEmbedding_embeddingReal E
  have h1 : ∀ᵐ w ∂P, ∀ r : ℚ, (μ w : Measure E) (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) =
      (μ' w : Measure E) (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) := by
    refine ae_all_iff.2 fun r => ?_
    filter_upwards [h _ (he.measurable measurableSet_Iic),
      h' _ (he.measurable measurableSet_Iic)] with w h2 h3
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique h2 h3)
  filter_upwards [h1] with w hw
  have h2 : (μ w : Measure E) = (μ' w : Measure E) := eq_of_forall_rat hw
  exact Subtype.ext h2



theorem isDirecting_occupation [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E]
    [PolishSpace E] [BorelSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) :
    IsDirecting R.workingLaw id R.occupation := by
  intro A hA
  have hg : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  filter_upwards [ae_working_limits R ha hg (abs_indicator_one_le A)] with ω hω
  have h1 := hω.2
  rw [integral_indicator_one hA] at h1
  exact h1

end Directing

section Representation

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {q : Measure E}
  [IsProbabilityMeasure q] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ → E}
  {μ : Ω → ProbabilityMeasure E}

omit [IsProbabilityMeasure P] in


theorem IsDirecting.ae_eq_occupation [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (hd : IsDirecting P X μ) (hX : Measurable X) (ha : 0 < a) {K' : Kernel E E}
    [IsMarkovKernel K'] (hq' : K' ∘ₘ q = q) (hK' : ∀ x, K' ∘ₘ K' x = K' x)
    (hP : P.map X = (ofFixedKernel ha hq' hK').workingLaw) :
    μ =ᵐ[P] (ofFixedKernel ha hq' hK').occupation ∘ X := by
  refine hd.ae_eq fun A hA => ?_
  have h1 := isDirecting_occupation (ofFixedKernel ha hq' hK') ha A hA
  rw [← hP] at h1
  exact ae_of_ae_map hX.aemeasurable h1

 
theorem exists_isDirecting (hX : Measurable X) (h : IsUrnLaw q K a (P.map X)) (ha : 0 < a)
    (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) :
    ∃ μ : Ω → ProbabilityMeasure E, Measurable μ ∧ IsDirecting P X μ := by
  let _ := upgradeStandardBorel E
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  obtain ⟨K', hM', hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
  have hP := h.eq_workingLaw ha hKK hq' hK'
  refine ⟨(ofFixedKernel ha hq' hK').occupation ∘ X,
    (ofFixedKernel ha hq' hK').measurable_occupation.comp hX, fun A hA => ?_⟩
  have h1 := isDirecting_occupation (ofFixedKernel ha hq' hK') ha A hA
  rw [← hP] at h1
  exact ae_of_ae_map hX.aemeasurable h1



theorem IsDirecting.tendsto_opinion (hd : IsDirecting P X μ) (hX : Measurable X)
    (h : IsUrnLaw q K a (P.map X)) (ha : 0 < a) (hq : K ∘ₘ q = q)
    (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) {A : Set E} (hA : MeasurableSet A) :
    ∀ᵐ w ∂P, Tendsto (fun n => (cellOpinion q K a n (samplePrefix n (X w))).real A) atTop
      (𝓝 ((μ w : Measure E).real A)) := by
  let _ := upgradeStandardBorel E
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  obtain ⟨K', hM', hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
  have hP := h.eq_workingLaw ha hKK hq' hK'
  have hg : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  have h1 : ∀ᵐ ω ∂(P.map X), ∀ n, cellOpinion q K' a n (samplePrefix n ω) =
      cellOpinion q K a n (samplePrefix n ω) := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [ae_of_ae_map (measurable_samplePrefix n).aemeasurable
      (h.ae_prefix ha hq hK hKK n)] with ω hω
    rw [cellOpinion_apply, cellOpinion_apply]
    simp only [hω]
  have h2 := ae_working_limits (ofFixedKernel ha hq' hK') ha hg (abs_indicator_one_le A)
  rw [← hP] at h2
  filter_upwards [hd.ae_eq_occupation hX ha hq' hK' hP, ae_of_ae_map hX.aemeasurable h1,
    ae_of_ae_map hX.aemeasurable h2] with w hw1 hw2 hw3
  have h3 := hw3.1
  rw [integral_indicator_one hA] at h3
  rw [hw1]
  refine h3.congr fun n => ?_
  rw [← hw2 n]
  exact integral_indicator_one hA





theorem map_directing_eq_rowStickLaw (hX : Measurable X) (h : IsUrnLaw q K a (P.map X)) (ha : 0 < a)
    (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) (hd : IsDirecting P X μ) :
    P.map μ = rowStickLaw K a ha q := by
  let _ := upgradeStandardBorel E
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  obtain ⟨K', hM', hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
  have hP := h.eq_workingLaw ha hKK hq' hK'
  have hu : UsesKernel (ofFixedKernel ha hq' hK') K' := usesKernel_ofFixedKernel ha hq' hK'
  have e1 := hu.occupationPosterior_eq ha 0 Fin.elim0
  have e2 : (ofFixedKernel ha hq' hK').occupation ∘ joinedPath (Fin.elim0 : Fin 0 → E) =
      (ofFixedKernel ha hq' hK').occupation := by
    funext y
    rw [Function.comp_apply, joinedPath_elim0]
  rw [occupationPosterior_apply, e2, ← workingLaw_eq_continuation] at e1
  rw [Measure.map_congr (hd.ae_eq_occupation hX ha hq' hK' hP),
    ← Measure.map_map (ofFixedKernel ha hq' hK').measurable_occupation hX, hP, e1,
    ← rowStickLaw_congr_ae ha hKK]
  exact rowStickLaw_congr K' (by rw [Nat.cast_zero, add_zero]) (cellOpinion_zero ha _)





theorem hasCondDistrib_directing (hX : Measurable X) (h : IsUrnLaw q K a (P.map X)) (ha : 0 < a)
    (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) (hd : IsDirecting P X μ) (n : ℕ) :
    haveI := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha n
    HasCondDistrib μ (fun w => samplePrefix n (X w))
      (rowStickKernel K (a + n) (by positivity) (cellOpinion q K a n)) P := by
  have := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha n
  let _ := upgradeStandardBorel E
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  obtain ⟨K', hM', hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
  have := isMarkovKernel_cellOpinion (Q₀ := q) (K := K') ha n
  have hP := h.eq_workingLaw ha hKK hq' hK'
  have hu : UsesKernel (ofFixedKernel ha hq' hK') K' := usesKernel_ofFixedKernel ha hq' hK'
  have hpre : Measurable fun w => samplePrefix n (X w) := (measurable_samplePrefix n).comp hX
  have hocc := (ofFixedKernel ha hq' hK').measurable_occupation
  have h1 := hd.ae_eq_occupation hX ha hq' hK' hP
  have h2 : P.map (fun w => (samplePrefix n (X w), (ofFixedKernel ha hq' hK').occupation (X w))) =
      P.map (fun w => samplePrefix n (X w)) ⊗ₘ
        (ofFixedKernel ha hq' hK').occupationPosterior n := by
    have e1 := ((ofFixedKernel ha hq' hK').occupationPosterior_condDistrib n).map_eq
    rw [← hP, Measure.map_map ((measurable_samplePrefix n).prodMk hocc) hX,
      Measure.map_map (measurable_samplePrefix n) hX] at e1
    exact e1
  have hp : ∀ᵐ x ∂q, K' x = K x ∧ ∀ᵐ y ∂K x, K' y = K y := by
    have h3 : ∀ᵐ y ∂(K ∘ₘ q), K' y = K y := by
      rw [hq]
      exact hKK
    filter_upwards [hKK, Measure.ae_ae_of_ae_comp h3] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have h3 : (ofFixedKernel ha hq' hK').occupationPosterior n
      =ᵐ[P.map (fun w => samplePrefix n (X w))]
        rowStickKernel K (a + n) (by positivity) (cellOpinion q K a n) := by
    have h4 := h.ae_prefix ha hq hK hp n
    rw [Measure.map_map (measurable_samplePrefix n) hX] at h4
    filter_upwards [h4] with x hx
    have e1 : cellOpinion q K' a n x = cellOpinion q K a n x := by
      rw [cellOpinion_apply, cellOpinion_apply]
      simp only [fun i => (hx i).1]
    have e2 : ∀ᵐ y ∂(cellOpinion q K a n x), K' y = K y := by
      rw [ae_iff, cellOpinion_apply]
      simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
      rw [ae_iff.1 hKK, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [ae_iff.1 (hx i).2, mul_zero]
    rw [hu.occupationPosterior_eq ha n x, rowStickKernel_apply]
    exact (rowStickLaw_congr K' rfl e1).trans (rowStickLaw_congr_ae _ e2)
  have h4 : (fun w => (samplePrefix n (X w), μ w)) =ᵐ[P]
      fun w => (samplePrefix n (X w), (ofFixedKernel ha hq' hK').occupation (X w)) :=
    h1.mono fun w hw => congrArg (fun p => (samplePrefix n (X w), p)) hw
  refine ⟨(hpre.prodMk (hocc.comp hX)).aemeasurable.congr h4.symm, ?_⟩
  rw [Measure.map_congr h4, h2]
  exact Measure.compProd_congr h3

end Representation

section KernelForm

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {q : Measure E}
  [IsProbabilityMeasure q] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {P : Measure (ℕ → E)}
  [IsProbabilityMeasure P] {Q : ∀ n, Kernel (Fin n → E) E} {M : Kernel (ℕ → E) E}
  [IsMarkovKernel M]



theorem isDirecting_of_isDirectingMeasure [∀ n, IsMarkovKernel (Q n)]
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : GeneralGains.IsDirectingMeasure P Q M) :
    IsDirecting P id fun ω => (⟨M ω, inferInstance⟩ : ProbabilityMeasure E) := by
  intro A hA
  filter_upwards [RefiningStrategies.ae_tendsto_average hP hM (measurable_one.indicator hA)
    (abs_indicator_one_le A)] with ω hω
  rw [integral_indicator_one hA] at hω
  exact hω



theorem map_directingMeasure (h : IsUrnLaw q K a P) (ha : 0 < a) (hq : K ∘ₘ q = q)
    (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x)
    (hM : GeneralGains.IsDirectingMeasure P (cellOpinion q K a) M) :
    P.map (fun ω => (⟨M ω, inferInstance⟩ : ProbabilityMeasure E)) = rowStickLaw K a ha q := by
  have hQ := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha
  refine map_directing_eq_rowStickLaw (X := id) measurable_id ?_ ha hq hK
    (isDirecting_of_isDirectingMeasure h hM)
  rwa [Measure.map_id]

end KernelForm

section Printed

variable {E : Type u} {m : MeasurableSpace E} [MeasurableSpace E] [StandardBorelSpace E]
  {q : Measure E} [IsProbabilityMeasure q] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ}



theorem IsUrnLaw.map_reindex_of_isConditionalGiven {P : Measure (ℕ → E)}
    [IsProbabilityMeasure P] (h : IsUrnLaw q K a P) (ha : 0 < a)
    (hm : IsConditionalGiven q K m) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    P.map (fun ω i => ω (σ i)) = P :=
  h.map_reindex ha hm.comp_eq hm.ae_comp_row hσ

variable [Nonempty E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℕ → E} {μ : Ω → ProbabilityMeasure E}





theorem map_directing_of_isConditionalGiven (hX : Measurable X)
    (h : IsUrnLaw q K a (P.map X)) (ha : 0 < a) (hm : IsConditionalGiven q K m)
    (hd : IsDirecting P X μ) : P.map μ = rowStickLaw K a ha q :=
  map_directing_eq_rowStickLaw hX h ha hm.comp_eq hm.ae_comp_row hd




theorem hasCondDistrib_directing_of_isConditionalGiven (hX : Measurable X)
    (h : IsUrnLaw q K a (P.map X)) (ha : 0 < a) (hm : IsConditionalGiven q K m)
    (hd : IsDirecting P X μ) (n : ℕ) :
    haveI := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha n
    HasCondDistrib μ (fun w => samplePrefix n (X w))
      (rowStickKernel K (a + n) (by positivity) (cellOpinion q K a n)) P :=
  hasCondDistrib_directing hX h ha hm.comp_eq hm.ae_comp_row hd n

end Printed

end CovarianceLoss.FixedKernel
