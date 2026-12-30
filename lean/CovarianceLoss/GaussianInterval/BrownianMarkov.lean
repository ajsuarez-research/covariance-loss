import CovarianceLoss.GaussianInterval.StoppedPath
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Process.Stopping











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Grid

 
noncomputable def ceilIndex (N : ℕ) (t : ℝ≥0) : ℕ :=
  ⌈((N + 1 : ℕ) : ℝ≥0) * t⌉₊

 
noncomputable def ceilTime (N : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (ceilIndex N t : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0)

theorem succ_cast_pos (N : ℕ) : (0 : ℝ≥0) < ((N + 1 : ℕ) : ℝ≥0) := by
  exact_mod_cast Nat.succ_pos N

theorem ceilIndex_le_iff (N j : ℕ) (t : ℝ≥0) :
    ceilIndex N t ≤ j ↔ t ≤ (j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0) := by
  rw [ceilIndex, Nat.ceil_le, le_div_iff₀ (succ_cast_pos N), mul_comm]

theorem measurable_ceilIndex (N : ℕ) : Measurable (ceilIndex N) :=
  Nat.measurable_ceil.comp (measurable_const_mul _)

theorem measurable_ceilTime (N : ℕ) : Measurable (ceilTime N) :=
  ((measurable_from_nat (f := fun j : ℕ => (j : ℝ≥0))).comp (measurable_ceilIndex N)).div_const _

theorem ceilIndex_le (N : ℕ) {t : ℝ≥0} (ht : t ≤ 1) : ceilIndex N t ≤ N + 1 := by
  rw [ceilIndex_le_iff, div_self (succ_cast_pos N).ne']
  exact ht

theorem ceilTime_le_one (N : ℕ) {t : ℝ≥0} (ht : t ≤ 1) : ceilTime N t ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast ceilIndex_le N ht) zero_le

theorem tendsto_ceilTime (t : ℝ≥0) : Tendsto (fun N => ceilTime N t) atTop (𝓝 t) := by
  have h4 : Tendsto (fun N : ℕ => t + 1 / ((N + 1 : ℕ) : ℝ≥0)) atTop (𝓝 t) := by
    have h5 : Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).congr fun N => ?_
      push_cast
      rfl
    simpa using h5.const_add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun N => ?_) fun N => ?_
  · exact (ceilIndex_le_iff N _ t).1 le_rfl
  · rw [ceilTime, div_le_iff₀ (succ_cast_pos N), add_mul, one_div,
      inv_mul_cancel₀ (succ_cast_pos N).ne', mul_comm, ceilIndex]
    exact (Nat.ceil_lt_add_one zero_le).le

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : Ω → ℝ≥0}



theorem measurableSet_inter_ceilIndex {ℱ : Filtration ℝ≥0 mΩ}
    (hT : IsStoppingTime ℱ fun ω => (T ω : WithTop ℝ≥0)) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (N j : ℕ) :
    MeasurableSet[ℱ ((j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0))]
      (A ∩ (fun ω => ceilIndex N (T ω)) ⁻¹' {j}) := by
  have h1 (i : ℕ) (hi : i ≤ j) : MeasurableSet[ℱ ((j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0))]
      {ω | ceilIndex N (T ω) ≤ i} := by
    have h2 := hT.measurableSet_le ((i : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0))
    have h3 : {ω | ceilIndex N (T ω) ≤ i} =
        {ω | (T ω : WithTop ℝ≥0) ≤ (((i : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq, ceilIndex_le_iff, WithTop.coe_le_coe]
    rw [h3]
    refine ℱ.mono ?_ _ h2
    gcongr
  have h4 := ((hT.measurableSet A).1 hA).2 ((j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0))
  have h5 : A ∩ (fun ω => ceilIndex N (T ω)) ⁻¹' {j} =
      (A ∩ {ω | (T ω : WithTop ℝ≥0) ≤ (((j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)}) \
        ⋃ i ∈ Finset.range j, {ω | ceilIndex N (T ω) ≤ i} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, WithTop.coe_le_coe,
      mem_iUnion, Finset.mem_range, exists_prop, Set.mem_sdiff, ← ceilIndex_le_iff]
    constructor
    · rintro ⟨h6, h7⟩
      refine ⟨⟨h6, h7.le⟩, ?_⟩
      rintro ⟨i, hi, h8⟩
      omega
    · rintro ⟨⟨h6, h7⟩, h8⟩
      refine ⟨h6, le_antisymm h7 ?_⟩
      by_contra h9
      exact h8 ⟨ceilIndex N (T ω), not_le.1 h9, le_rfl⟩
  rw [h5]
  refine h4.diff (MeasurableSet.biUnion (Set.to_countable _) fun i hi => h1 i ?_)
  exact (Finset.mem_range.1 hi).le



theorem setIntegral_eq_zero_of_fibers {A : Set Ω} (hA : MeasurableSet A) {J : Ω → ℕ}
    (hJ : Measurable J) {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ j, ∫ ω in A ∩ J ⁻¹' {j}, f ω ∂P = 0) : ∫ ω in A, f ω ∂P = 0 := by
  have h1 := hasSum_integral_iUnion (μ := P) (f := f) (s := fun j => A ∩ J ⁻¹' {j})
    (fun j => hA.inter (hJ (measurableSet_singleton j)))
    (fun i j hij => Set.disjoint_left.2 fun ω h2 h3 => hij (h2.2.symm.trans h3.2)) hf.integrableOn
  have h2 : ⋃ j, A ∩ J ⁻¹' {j} = A := by
    ext ω
    simp
  rw [h2] at h1
  simp only [h] at h1
  exact h1.unique hasSum_zero

end Grid

section Heat

 
noncomputable def heat (v : ℝ≥0) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, F (x + y) ∂(gaussianReal 0 v)

theorem heat_eq_standard (v : ℝ≥0) {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) :
    heat v F x = ∫ y, F (x + √v * y) ∂(gaussianReal 0 1) := by
  have h1 : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp
  rw [heat, ← h1, integral_map (by fun_prop) (by fun_prop)]

theorem abs_heat_le (v : ℝ≥0) (F : ℝ →ᵇ ℝ) (x : ℝ) : |heat v F x| ≤ ‖F‖ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 v) (f := fun y => F (x + y))
    (C := ‖F‖) (ae_of_all _ fun y => F.norm_coe_le_norm _)
  rwa [probReal_univ, mul_one] at h1

theorem tendsto_heat (F : ℝ →ᵇ ℝ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → ℝ≥0} {x : ι → ℝ} {v₀ : ℝ≥0} {x₀ : ℝ} (hv : Tendsto v l (𝓝 v₀))
    (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => heat (v i) F (x i)) l (𝓝 (heat v₀ F x₀)) := by
  simp only [heat_eq_standard _ F.continuous]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
    (Eventually.of_forall fun i => by fun_prop)
    (Eventually.of_forall fun i => ae_of_all _ fun y => F.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun y => ?_)
  refine (F.continuous.tendsto _).comp (hx.add (Tendsto.mul_const y ?_))
  exact (Real.continuous_sqrt.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp hv)

theorem continuous_heat (F : ℝ →ᵇ ℝ) : Continuous fun p : ℝ≥0 × ℝ => heat p.1 F p.2 :=
  continuous_iff_continuousAt.2 fun p => tendsto_heat F (continuous_fst.tendsto p)
    (continuous_snd.tendsto p)

theorem measurable_heat (F : ℝ →ᵇ ℝ) {Ω : Type*} [MeasurableSpace Ω] {v : Ω → ℝ≥0} {x : Ω → ℝ}
    (hv : Measurable v) (hx : Measurable x) : Measurable fun ω => heat (v ω) F (x ω) := by
  have h1 := hv.prodMk hx
  have h2 := Measurable.comp (continuous_heat F).measurable h1
  simpa only [Function.comp_def] using h2

 
theorem heat_eq_zero_of_odd (v : ℝ≥0) {F : ℝ → ℝ} {a : ℝ} (h : ∀ y, F (a + y) = -F (a - y)) :
    heat v F a = 0 := by
  have h1 : (gaussianReal 0 v).map (fun y => -y) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have h3 : MeasurableEmbedding fun y : ℝ => -y := (Homeomorph.neg ℝ).measurableEmbedding
  have h2 : heat v F a = -heat v F a := by
    conv_lhs => rw [heat]
    simp only [h]
    rw [integral_neg, heat]
    congr 1
    conv_rhs => rw [← h1, h3.integral_map]
    rfl
  linarith

end Heat

section StrongMarkov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0}

 
def IsNormalizedBrownian.past (hB : IsNormalizedBrownian B P) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B fun t => (hB.measurable t).stronglyMeasurable

theorem IsNormalizedBrownian.past_apply (hB : IsNormalizedBrownian B P) (s : ℝ≥0) :
    hB.past s = MeasurableSpace.comap (fun ω (u : Iic s) => B u ω) inferInstance :=
  Filtration.natural_eq_comap _ _ _

theorem IsNormalizedBrownian.measurable_past (hB : IsNormalizedBrownian B P) (s : ℝ≥0) :
    Measurable[hB.past s] (B s) := by
  rw [hB.past_apply]
  exact (measurable_pi_apply (⟨s, mem_Iic.2 le_rfl⟩ : Iic s)).comp
    (comap_measurable fun ω (u : Iic s) => B u ω)

theorem IsNormalizedBrownian.measurable_shift (hB : IsNormalizedBrownian B P) (s : ℝ≥0) :
    Measurable fun ω (t : ℝ≥0) => B (s + t) ω - B s ω :=
  Measurable.of_eval fun _ => (hB.measurable _).sub (hB.measurable _)

 
theorem IsNormalizedBrownian.indep_shift (hB : IsNormalizedBrownian B P) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => B (s + t) ω - B s ω) inferInstance)
      (hB.past s) P := by
  rw [hB.past_apply]
  exact (IndepFun_iff_Indep _ _ _).1 (hB.isPreBrownian.indepFun_shift s)

theorem IsNormalizedBrownian.setIntegral_shift_const (hB : IsNormalizedBrownian B P) {s : ℝ≥0}
    {A : Set Ω} (hA : MeasurableSet[hB.past s] A) (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    ∫ ω in A, f (fun t : I => B (s + t) ω - B s ω) ∂P =
      P.real A * ∫ x, f x ∂(projectiveFamily I) := by
  have := hB.isProbabilityMeasure
  have hle := (hB.measurable_shift s).comap_le
  have h0 : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) => B (s + t) ω - B s ω)
      inferInstance] fun ω => f (fun t : I => B (s + t) ω - B s ω) := by
    have h := (f.continuous.measurable.comp (Finset.measurable_restrict (X := fun _ => ℝ) I)).comp
      (comap_measurable fun ω (t : ℝ≥0) => B (s + t) ω - B s ω)
    exact h
  have h1 := condExp_indep_eq hle (hB.past.le s) h0.stronglyMeasurable (hB.indep_shift s)
  have h2 : ∫ ω, f (fun t : I => B (s + t) ω - B s ω) ∂P = ∫ x, f x ∂(projectiveFamily I) :=
    ((hB.isPreBrownian.shift s).hasLaw I).integral_comp f.continuous.aestronglyMeasurable
  have h3 : Integrable (fun ω => f (fun t : I => B (s + t) ω - B s ω)) P :=
    Integrable.of_bound (h0.mono hle le_rfl).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  rw [← setIntegral_condExp (hB.past.le s) h3 hA,
    setIntegral_congr_ae (hB.past.le s _ hA) (h1.mono fun ω h _ => h), setIntegral_const, h2,
    smul_eq_mul]

theorem IsNormalizedBrownian.measurable_time (hB : IsNormalizedBrownian B P) (hT : Measurable T)
    (t : ℝ≥0) : Measurable fun ω => B (T ω + t) ω :=
  (measurable_uncurry_of_continuous_of_measurable hB.continuous hB.measurable).comp
    ((hT.add_const t).prodMk measurable_id)

theorem measurable_of_isStoppingTime {ℱ : Filtration ℝ≥0 mΩ}
    (hT : IsStoppingTime ℱ fun ω => (T ω : WithTop ℝ≥0)) : Measurable T := by
  refine measurable_of_Iic fun s => ?_
  have h1 := ℱ.le s _ (hT.measurableSet_le s)
  simp only [WithTop.coe_le_coe] at h1
  exact h1



theorem IsNormalizedBrownian.setIntegral_stop_shift (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    ∫ ω in A, f (fun t : I => B (T ω + t) ω - B (T ω) ω) ∂P =
      P.real A * ∫ x, f x ∂(projectiveFamily I) := by
  have := hB.isProbabilityMeasure
  have hTm := measurable_of_isStoppingTime hT
  have hAm := hT.measurableSpace_le _ hA
  set m : ℝ := ∫ x, f x ∂(projectiveFamily I) with hm
  have hmeas {S : Ω → ℝ≥0} (hS : Measurable S) :
      Measurable fun ω => f (fun t : I => B (S ω + t) ω - B (S ω) ω) :=
    f.continuous.measurable.comp (Measurable.of_eval fun t => (hB.measurable_time hS _).sub
      (by simpa using hB.measurable_time hS 0))
  have hint {S : Ω → ℝ≥0} (hS : Measurable S) :
      Integrable (fun ω => f (fun t : I => B (S ω + t) ω - B (S ω) ω)) P :=
    Integrable.of_bound (hmeas hS).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have hceil (N : ℕ) : Measurable fun ω => ceilTime N (T ω) := (measurable_ceilTime N).comp hTm
  have h1 (N : ℕ) : ∫ ω in A, (f (fun t : I => B (ceilTime N (T ω) + t) ω -
      B (ceilTime N (T ω)) ω) - m) ∂P = 0 := by
    refine setIntegral_eq_zero_of_fibers hAm ((measurable_ceilIndex N).comp hTm)
      ((hint (hceil N)).sub (integrable_const _)) fun j => ?_
    have h2 := measurableSet_inter_ceilIndex hT hA N j
    have h3 := hB.past.le _ _ h2
    have h4 := hB.setIntegral_shift_const h2 I f
    rw [← hm] at h4
    refine (setIntegral_congr_fun h3 fun ω hω => ?_).trans (b := ∫ ω in
      A ∩ (fun ω => ceilIndex N (T ω)) ⁻¹' {j}, (f (fun t : I =>
        B ((j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0) + t) ω - B ((j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0)) ω) - m)
          ∂P) ?_
    · have h5 : ceilIndex N (T ω) = j := hω.2
      simp only [ceilTime, h5]
    · rw [integral_sub (hint (S := fun _ => (j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0))
        measurable_const).integrableOn (integrable_const _), h4, setIntegral_const, smul_eq_mul,
        sub_self]
  have h2 : Tendsto (fun N => ∫ ω in A, (f (fun t : I => B (ceilTime N (T ω) + t) ω -
      B (ceilTime N (T ω)) ω) - m) ∂P) atTop
        (𝓝 (∫ ω in A, (f (fun t : I => B (T ω + t) ω - B (T ω) ω) - m) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + ‖m‖)
      (fun N => (((hmeas (hceil N)).sub_const m).aestronglyMeasurable)) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact (norm_sub_le _ _).trans (by gcongr; exact f.norm_coe_le_norm _)
    · refine Tendsto.sub_const ((f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun t => ?_)) m
      exact (((hB.continuous ω).tendsto _).comp ((tendsto_ceilTime (T ω)).add_const _)).sub
        (((hB.continuous ω).tendsto _).comp (tendsto_ceilTime (T ω)))
  simp only [h1] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [integral_sub (hint hTm).integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
    sub_eq_zero] at h3
  exact h3



theorem IsNormalizedBrownian.stop_shift (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) :
    IsNormalizedBrownian (fun t ω => B (T ω + t) ω - B (T ω) ω) P := by
  have := hB.isProbabilityMeasure
  have hTm := measurable_of_isStoppingTime hT
  have hm (t : ℝ≥0) : Measurable fun ω => B (T ω + t) ω - B (T ω) ω :=
    (hB.measurable_time hTm t).sub (by simpa using hB.measurable_time hTm 0)
  refine ⟨⟨fun I => ⟨(Measurable.of_eval fun t : I => hm t).aemeasurable, ?_⟩⟩, hm, fun ω => ?_,
    fun ω => ?_⟩
  · have hI : Measurable fun ω (t : I) => B (T ω + t) ω - B (T ω) ω :=
      Measurable.of_eval fun t : I => hm t
    change P.map (fun ω (t : I) => B (T ω + t) ω - B (T ω) ω) = projectiveFamily I
    have : IsProbabilityMeasure (P.map fun ω (t : I) => B (T ω + t) ω - B (T ω) ω) :=
      (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hI.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := hB.setIntegral_stop_shift hT (@MeasurableSet.univ _ hT.measurableSpace) I f
    rw [setIntegral_univ, probReal_univ, one_mul] at h1
    exact h1
  · exact ((hB.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const
  · rw [add_zero, sub_self]



theorem IsNormalizedBrownian.indep_stop_shift (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) :
    Indep hT.measurableSpace
      (MeasurableSpace.comap (fun ω (t : ℝ≥0) => B (T ω + t) ω - B (T ω) ω) inferInstance) P := by
  have := hB.isProbabilityMeasure
  have h1 := (hB.stop_shift hT).measurable
  refine indep_comap_process_of_bcf hT.measurableSpace_le (fun t => (h1 t).aemeasurable)
    fun A hA I f => ?_
  have h2 := hB.setIntegral_stop_shift hT (@MeasurableSet.univ _ hT.measurableSpace) I f
  rw [setIntegral_univ, probReal_univ, one_mul] at h2
  exact (hB.setIntegral_stop_shift hT hA I f).trans (by rw [← h2])

 
theorem IsNormalizedBrownian.setIntegral_heat_const (hB : IsNormalizedBrownian B P) {s c : ℝ≥0}
    (hs : s ≤ c) {A : Set Ω} (hA : MeasurableSet[hB.past s] A) (F : ℝ →ᵇ ℝ) :
    ∫ ω in A, F (B c ω) ∂P = ∫ ω in A, heat (c - s) F (B s ω) ∂P := by
  have := hB.isProbabilityMeasure
  have hAm := hB.past.le s _ hA
  have hX : Measurable[hB.past s] fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, B s ω) :=
    (measurable_const.indicator hA).prodMk (hB.measurable_past s)
  have hX' := hX.mono (hB.past.le s) le_rfl
  have hY' : Measurable fun ω => B (s + (c - s)) ω - B s ω :=
    (hB.measurable _).sub (hB.measurable _)
  have hind : IndepFun (fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, B s ω))
      (fun ω => B (s + (c - s)) ω - B s ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hB.indep_shift s).symm ?_)
      hX.comap_le
    exact ((measurable_pi_apply (c - s)).comp
      (comap_measurable fun ω (t : ℝ≥0) => B (s + t) ω - B s ω)).comap_le
  have hlaw : P.map (fun ω => B (s + (c - s)) ω - B s ω) = gaussianReal 0 (c - s) :=
    ((hB.isPreBrownian.shift s).hasLaw_eval (c - s)).map_eq
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable).1 hind
  rw [hlaw] at h1
  have hφ : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 * F (p.1.2 + p.2) :=
    (measurable_fst.comp measurable_fst).mul (F.continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  have h2 : ∫ ω in A, F (B c ω) ∂P = ∫ p, p.1.1 * F (p.1.2 + p.2) ∂(P.map fun ω =>
      ((A.indicator (fun _ => (1 : ℝ)) ω, B s ω), B (s + (c - s)) ω - B s ω)) := by
    rw [integral_map (hX'.prodMk hY').aemeasurable hφ.aestronglyMeasurable,
      ← integral_indicator hAm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A
    · simp only [indicator_of_mem h, one_mul, add_tsub_cancel_of_le hs, add_sub_cancel]
    · simp only [indicator_of_notMem h, zero_mul]
  have : IsProbabilityMeasure (P.map fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, B s ω)) :=
    (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable).2 inferInstance
  have hae : ∀ᵐ p ∂((P.map fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, B s ω)).prod
      (gaussianReal 0 (c - s))), ‖p.1.1 * F (p.1.2 + p.2)‖ ≤ ‖F‖ := by
    rw [← h1]
    refine (ae_map_iff (hX'.prodMk hY').aemeasurable
      (measurableSet_le hφ.norm measurable_const)).2 (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (F.norm_coe_le_norm _)
    by_cases h : ω ∈ A
    · simp only [indicator_of_mem h, norm_one, le_refl]
    · simp only [indicator_of_notMem h, norm_zero, zero_le_one]
  rw [h2, h1, integral_prod _ (Integrable.of_bound hφ.aestronglyMeasurable ‖F‖ hae),
    integral_map hX'.aemeasurable, ← integral_indicator hAm]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A
    · simp only [indicator_of_mem h, one_mul, heat]
    · simp only [indicator_of_notMem h, zero_mul, integral_zero]
  · exact hφ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

theorem IsNormalizedBrownian.measurable_heat_time (hB : IsNormalizedBrownian B P) (F : ℝ →ᵇ ℝ)
    {S : Ω → ℝ≥0} (hS : Measurable S) : Measurable fun ω => heat (1 - S ω) F (B (S ω) ω) := by
  have h1 : Measurable fun ω => B (S ω) ω := by simpa using hB.measurable_time hS 0
  have h2 : Measurable fun ω => (1 : ℝ≥0) - S ω :=
    (continuous_const.sub continuous_id).measurable.comp hS
  exact measurable_heat F h2 h1

theorem IsNormalizedBrownian.integrable_heat_time (hB : IsNormalizedBrownian B P) (F : ℝ →ᵇ ℝ)
    {S : Ω → ℝ≥0} (hS : Measurable S) : Integrable (fun ω => heat (1 - S ω) F (B (S ω) ω)) P := by
  have := hB.isProbabilityMeasure
  exact Integrable.of_bound (hB.measurable_heat_time F hS).aestronglyMeasurable ‖F‖
    (ae_of_all _ fun ω => abs_heat_le _ _ _)

theorem IsNormalizedBrownian.integrable_bcf (hB : IsNormalizedBrownian B P) (F : ℝ →ᵇ ℝ)
    (c : ℝ≥0) : Integrable (fun ω => F (B c ω)) P := by
  have := hB.isProbabilityMeasure
  exact Integrable.of_bound (F.continuous.measurable.comp (hB.measurable c)).aestronglyMeasurable
    ‖F‖ (ae_of_all _ fun ω => F.norm_coe_le_norm _)

 
theorem IsNormalizedBrownian.setIntegral_heat_grid (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) (hT1 : ∀ ω, T ω ≤ 1) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (F : ℝ →ᵇ ℝ) (N : ℕ) :
    ∫ ω in A, (F (B 1 ω) - heat (1 - ceilTime N (T ω)) F (B (ceilTime N (T ω)) ω)) ∂P = 0 := by
  have hTm := measurable_of_isStoppingTime hT
  refine setIntegral_eq_zero_of_fibers (hT.measurableSpace_le _ hA)
    ((measurable_ceilIndex N).comp hTm) ((hB.integrable_bcf F 1).sub
      (hB.integrable_heat_time F ((measurable_ceilTime N).comp hTm))) fun j => ?_
  by_cases hj : j ≤ N + 1
  · have h2 := measurableSet_inter_ceilIndex hT hA N j
    have h3 := hB.past.le _ _ h2
    set s : ℝ≥0 := (j : ℝ≥0) / ((N + 1 : ℕ) : ℝ≥0) with hs
    have hj1 : s ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) zero_le
    have h4 := hB.setIntegral_heat_const hj1 h2 F
    refine (setIntegral_congr_fun h3 fun ω hω => ?_).trans (b := ∫ ω in
      A ∩ (fun ω => ceilIndex N (T ω)) ⁻¹' {j}, (F (B 1 ω) - heat (1 - s) F (B s ω)) ∂P) ?_
    · have h5 : ceilIndex N (T ω) = j := hω.2
      have h6 : ceilTime N (T ω) = s := by rw [ceilTime, h5]
      simp only [h6]
    · rw [integral_sub (hB.integrable_bcf F 1).integrableOn (hB.integrable_heat_time F
        (S := fun _ => s) measurable_const).integrableOn, h4, sub_self]
  · have h2 : A ∩ (ceilIndex N ∘ T) ⁻¹' {j} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hj ?_
      have h5 : ceilIndex N (T ω) = j := hω.2
      exact h5 ▸ ceilIndex_le N (hT1 ω)
    rw [h2, Measure.restrict_empty, integral_zero_measure]



theorem IsNormalizedBrownian.setIntegral_heat (hB : IsNormalizedBrownian B P)
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) (hT1 : ∀ ω, T ω ≤ 1) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (F : ℝ →ᵇ ℝ) :
    ∫ ω in A, F (B 1 ω) ∂P = ∫ ω in A, heat (1 - T ω) F (B (T ω) ω) ∂P := by
  have := hB.isProbabilityMeasure
  have hTm := measurable_of_isStoppingTime hT
  have hF := hB.integrable_bcf F 1
  have h2 : Tendsto (fun N => ∫ ω in A, (F (B 1 ω) -
      heat (1 - ceilTime N (T ω)) F (B (ceilTime N (T ω)) ω)) ∂P) atTop
        (𝓝 (∫ ω in A, (F (B 1 ω) - heat (1 - T ω) F (B (T ω) ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖ + ‖F‖) (fun N => ?_)
      (integrable_const _) (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact (hF.sub (hB.integrable_heat_time F
        ((measurable_ceilTime N).comp hTm))).aestronglyMeasurable.restrict
    · exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (abs_heat_le _ _ _))
    · refine Tendsto.const_sub _ (tendsto_heat F ?_ ?_)
      · exact (tendsto_ceilTime (T ω)).const_sub _
      · exact ((hB.continuous ω).tendsto _).comp (tendsto_ceilTime (T ω))
  simp only [hB.setIntegral_heat_grid hT hT1 hA F] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [integral_sub hF.integrableOn (hB.integrable_heat_time F hTm).integrableOn, sub_eq_zero] at h3
  exact h3

end StrongMarkov

end CovarianceLoss.GaussianInterval
