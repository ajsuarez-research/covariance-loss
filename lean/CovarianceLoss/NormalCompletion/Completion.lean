import CovarianceLoss.GaussianInterval.FourthMoment
import CovarianceLoss.GaussianInterval.MomentConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd











namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

 
noncomputable def stdNormal : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure

theorem coe_stdNormal : (stdNormal : Measure ℝ) = gaussianReal 0 1 := rfl

 
noncomputable def complete (q : (ℝ × I) × ℝ) : ℝ := q.1.1 + √(1 - (q.1.2 : ℝ)) * q.2

theorem continuous_complete : Continuous complete := by
  unfold complete
  fun_prop



noncomputable def completedLaw (ρ : ProbabilityMeasure (ℝ × I)) : ProbabilityMeasure ℝ :=
  (ρ.prod stdNormal).map complete

theorem continuous_completedLaw : Continuous completedLaw :=
  (ProbabilityMeasure.continuous_map continuous_complete).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const))



def completions : Set (ProbabilityMeasure (ℝ × I)) := {ρ | completedLaw ρ = stdNormal}

 
noncomputable def completable : Set (ProbabilityMeasure ℝ) :=
  (fun ρ : ProbabilityMeasure (ℝ × I) => ρ.map Prod.fst) '' completions

 
theorem stdNormal_mem_completable : stdNormal ∈ completable := by
  refine ⟨stdNormal.prod (Measure.dirac (1 : I)).toProbabilityMeasure, ?_,
    ProbabilityMeasure.map_fst_prod _ _⟩
  refine Subtype.ext ?_
  change (((gaussianReal 0 1).prod (Measure.dirac (1 : I))).prod (gaussianReal 0 1)).map complete =
    gaussianReal 0 1
  have h1 : complete =ᵐ[((gaussianReal 0 1).prod (Measure.dirac (1 : I))).prod (gaussianReal 0 1)]
      fun q => q.1.1 := by
    have h2 : ∀ᵐ p ∂((gaussianReal 0 1).prod (Measure.dirac (1 : I))), p.2 = 1 := by
      rw [Measure.prod_dirac]
      exact (ae_map_iff (by fun_prop)
        (measurableSet_singleton (1 : I) |>.preimage measurable_snd)).2 (ae_of_all _ fun _ => rfl)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2] with q hq
    rw [complete, hq]
    simp
  rw [Measure.map_congr h1, show (fun q : (ℝ × I) × ℝ => q.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst]
  simp

section Moments

variable {ρ : ProbabilityMeasure (ℝ × I)}

theorem map_complete (h : ρ ∈ completions) :
    ((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)).map complete = gaussianReal 0 1 :=
  congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) h

theorem memLp_noise (ρ : ProbabilityMeasure (ℝ × I)) :
    MemLp (fun q : (ℝ × I) × ℝ => √(1 - (q.1.2 : ℝ)) * q.2) 2
      ((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)) := by
  have h1 : MemLp (fun q : (ℝ × I) × ℝ => q.2) 2
      ((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
  refine h1.mono (by fun_prop) (ae_of_all _ fun q => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.2 (by linarith [q.1.2.2.1])

theorem memLp_complete (h : ρ ∈ completions) :
    MemLp complete 2 ((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)) := by
  have h2 : MemLp (fun y : ℝ => y) 2
      (((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)).map complete) := by
    rw [map_complete h]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff (by fun_prop) continuous_complete.measurable.aemeasurable).1 h2

 
theorem memLp_fst (h : ρ ∈ completions) :
    MemLp (fun p : ℝ × I => p.1) 2 (ρ : Measure (ℝ × I)) := by
  have h3 : MemLp (fun q : (ℝ × I) × ℝ => q.1.1) 2
      ((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)) :=
    ((memLp_complete h).sub (memLp_noise ρ)).congr_norm (by fun_prop) (ae_of_all _ fun q => by
      simp [complete])
  have h4 : ((ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)).map Prod.fst = ρ := by simp
  rw [← h4]
  exact (memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).2 h3

theorem integral_normal_id : ∫ z, z ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal

theorem integral_normal_sq : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h1 := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id integral_normal_id] at h1
  simpa using h1

 
theorem integral_fst_eq_zero (h : ρ ∈ completions) :
    ∫ p, p.1 ∂(ρ : Measure (ℝ × I)) = 0 := by
  set m := (ρ : Measure (ℝ × I)).prod (gaussianReal 0 1) with hm
  have h1 : ∫ q, complete q ∂m = 0 := by
    have h2 := integral_map (μ := m) (φ := complete) continuous_complete.measurable.aemeasurable
      (f := fun y : ℝ => y) (by fun_prop)
    rw [← h2, map_complete h, integral_normal_id]
  have h3 : Integrable (fun q : (ℝ × I) × ℝ => q.1.1) m :=
    ((memLp_fst h).integrable (by norm_num)).comp_fst _
  have h4 : ∫ q, √(1 - (q.1.2 : ℝ)) * q.2 ∂m = 0 := by
    rw [integral_prod_mul (fun p : ℝ × I => √(1 - (p.2 : ℝ))) fun z : ℝ => z, integral_normal_id,
      mul_zero]
  have h5 : ∫ q, q.1.1 ∂m = ∫ p, p.1 ∂(ρ : Measure (ℝ × I)) := by
    rw [hm, integral_fun_fst fun p : ℝ × I => p.1]
    simp
  have h6 : ∫ q, complete q ∂m = ∫ q, q.1.1 ∂m + ∫ q, √(1 - (q.1.2 : ℝ)) * q.2 ∂m :=
    integral_add h3 ((memLp_noise ρ).integrable (by norm_num))
  linarith

theorem integrable_snd (ρ : ProbabilityMeasure (ℝ × I)) :
    Integrable (fun p : ℝ × I => (p.2 : ℝ)) (ρ : Measure (ℝ × I)) :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg p.2.2.1]
    exact p.2.2.2)

 
theorem integral_sq_fst (h : ρ ∈ completions) :
    ∫ p, p.1 ^ 2 ∂(ρ : Measure (ℝ × I)) = ∫ p, (p.2 : ℝ) ∂(ρ : Measure (ℝ × I)) := by
  set m := (ρ : Measure (ℝ × I)).prod (gaussianReal 0 1) with hm
  have h1 : ∫ q, complete q ^ 2 ∂m = 1 := by
    have h2 := integral_map (μ := m) (φ := complete) continuous_complete.measurable.aemeasurable
      (f := fun y : ℝ => y ^ 2) (by fun_prop)
    rw [← h2, map_complete h, integral_normal_sq]
  have h3 : Integrable (fun q : (ℝ × I) × ℝ => q.1.1 ^ 2) m :=
    ((memLp_fst h).integrable_sq).comp_fst _
  have h4 : Integrable (fun q : (ℝ × I) × ℝ => (√(1 - (q.1.2 : ℝ)) * q.2) ^ 2) m :=
    (memLp_noise ρ).integrable_sq
  have h5 : Integrable (fun q : (ℝ × I) × ℝ => 2 * (q.1.1 * √(1 - (q.1.2 : ℝ))) * q.2) m := by
    have h6 : MemLp (fun q : (ℝ × I) × ℝ => q.1.1) 2 m :=
      (memLp_fst h).comp_measurePreserving measurePreserving_fst
    exact ((h6.integrable_mul (memLp_noise ρ)).const_mul 2).congr
      (ae_of_all _ fun q => by simp only [Pi.mul_apply]; ring)
  have h7 : ∫ q, 2 * (q.1.1 * √(1 - (q.1.2 : ℝ))) * q.2 ∂m = 0 := by
    rw [integral_prod_mul (fun p : ℝ × I => 2 * (p.1 * √(1 - (p.2 : ℝ)))) fun z : ℝ => z,
      integral_normal_id, mul_zero]
  have h8 : ∫ q, (√(1 - (q.1.2 : ℝ)) * q.2) ^ 2 ∂m =
      1 - ∫ p, (p.2 : ℝ) ∂(ρ : Measure (ℝ × I)) := by
    have h9 : ∀ q : (ℝ × I) × ℝ, (√(1 - (q.1.2 : ℝ)) * q.2) ^ 2 = (1 - (q.1.2 : ℝ)) * q.2 ^ 2 :=
      fun q => by rw [mul_pow, Real.sq_sqrt (by linarith [q.1.2.2.2])]
    simp only [h9]
    rw [integral_prod_mul (fun p : ℝ × I => 1 - (p.2 : ℝ)) fun z : ℝ => z ^ 2, integral_normal_sq,
      mul_one, integral_sub (integrable_const _) (integrable_snd ρ)]
    simp
  have h10 : ∫ q, q.1.1 ^ 2 ∂m = ∫ p, p.1 ^ 2 ∂(ρ : Measure (ℝ × I)) := by
    rw [hm, integral_fun_fst fun p : ℝ × I => p.1 ^ 2]
    simp
  have h11 : ∫ q, complete q ^ 2 ∂m = ∫ q, q.1.1 ^ 2 ∂m +
      (∫ q, 2 * (q.1.1 * √(1 - (q.1.2 : ℝ))) * q.2 ∂m +
        ∫ q, (√(1 - (q.1.2 : ℝ)) * q.2) ^ 2 ∂m) := by
    have h12 : ∫ q, complete q ^ 2 ∂m = ∫ q, (q.1.1 ^ 2 +
        (2 * (q.1.1 * √(1 - (q.1.2 : ℝ))) * q.2 + (√(1 - (q.1.2 : ℝ)) * q.2) ^ 2)) ∂m :=
      integral_congr_ae (ae_of_all _ fun q => by
        simp only [complete]
        ring)
    exact h12.trans ((integral_add h3 (h5.add h4)).trans (congrArg _ (integral_add h5 h4)))
  linarith

theorem integral_snd_le_one (ρ : ProbabilityMeasure (ℝ × I)) :
    ∫ p, (p.2 : ℝ) ∂(ρ : Measure (ℝ × I)) ≤ 1 := by
  have h1 := integral_mono (integrable_snd ρ) (integrable_const (1 : ℝ)) fun p => p.2.2.2
  simpa using h1

end Moments

 
theorem moments_of_mem_completable {ν : ProbabilityMeasure ℝ} (h : ν ∈ completable) :
    MemLp (fun x : ℝ => x) 2 (ν : Measure ℝ) ∧ ∫ x, x ∂(ν : Measure ℝ) = 0 ∧
      ∫ x, x ^ 2 ∂(ν : Measure ℝ) ≤ 1 := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  have h1 : ((ρ.map Prod.fst : ProbabilityMeasure ℝ) : Measure ℝ) =
    (ρ : Measure (ℝ × I)).map Prod.fst := rfl
  rw [h1]
  refine
    ⟨(memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).2 (memLp_fst hρ), ?_, ?_⟩
  · rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
    exact integral_fst_eq_zero hρ
  · rw [integral_map measurable_fst.aemeasurable (by fun_prop), integral_sq_fst hρ]
    exact integral_snd_le_one ρ

 
theorem isTightMeasureSet_of_lintegral_sq_le {S : Set (Measure ℝ)} {C : ℝ}
    (h : ∀ ν ∈ S, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≤ ENNReal.ofReal C) : IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  have h1 : Tendsto (fun M : ℝ => ENNReal.ofReal (C / M ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  obtain ⟨M, hM, hM0⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨Icc (-M) M, isCompact_Icc, fun ν hν => le_trans ?_ hM⟩
  have h2 : (Icc (-M) M)ᶜ ⊆ {x : ℝ | ENNReal.ofReal (M ^ 2) ≤ ENNReal.ofReal (x ^ 2)} := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : M < |x| := by
      by_contra h4
      exact hx (abs_le.1 (not_lt.1 h4))
    calc M ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ hM0.le h3.le 2
      _ = x ^ 2 := sq_abs x
  have h5 := mul_meas_ge_le_lintegral (μ := ν) (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
    (by fun_prop) (ENNReal.ofReal (M ^ 2))
  have hM2 : 0 < M ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos hM2, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hM2.ne'))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ((mul_le_mul_right (measure_mono h2) _).trans h5).trans (h ν hν)

 
theorem isCompact_completions : IsCompact completions := by
  have h1 : IsClosed completions := isClosed_singleton.preimage continuous_completedLaw
  have h2 : IsTightMeasureSet
      {((ρ : ProbabilityMeasure (ℝ × I)) : Measure (ℝ × I)) | ρ ∈ completions} := by
    refine IsTightMeasureSet.prodMk ?_ IsTightMeasureSet.of_compactSpace
    refine isTightMeasureSet_of_lintegral_sq_le (C := 1) ?_
    rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
    rw [Measure.fst, lintegral_map (by fun_prop) measurable_fst,
      ← ofReal_integral_eq_lintegral_ofReal (memLp_fst hρ).integrable_sq
        (ae_of_all _ fun p => sq_nonneg _), integral_sq_fst hρ]
    exact ENNReal.ofReal_le_ofReal (integral_snd_le_one ρ)
  have h3 := isCompact_closure_of_isTightMeasureSet h2
  rwa [h1.closure_eq] at h3

 
theorem isCompact_completable : IsCompact completable :=
  isCompact_completions.image (ProbabilityMeasure.continuous_map continuous_fst)

 
theorem isClosed_completable : IsClosed completable := isCompact_completable.isClosed

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω} [IsProbabilityMeasure W] {X A Z : Ω → ℝ}

 
theorem map_mem_completable (hX : Measurable X) (hA : Measurable A) (hZ : Measurable Z)
    (hA1 : ∀ᵐ ω ∂W, A ω ∈ Icc (0 : ℝ) 1) (hZ1 : W.map Z = gaussianReal 0 1)
    (hi : IndepFun (fun ω => (X ω, A ω)) Z W)
    (h : W.map (fun ω => X ω + √(1 - A ω) * Z ω) = gaussianReal 0 1) :
    (W.map X).toProbabilityMeasure ∈ completable := by
  have hP : Measurable fun x : ℝ × ℝ => (x.1, projIcc (0 : ℝ) 1 zero_le_one x.2) :=
    measurable_fst.prodMk (continuous_projIcc.measurable.comp measurable_snd)
  have hXA : Measurable fun ω => (X ω, projIcc (0 : ℝ) 1 zero_le_one (A ω)) :=
    hP.comp (hX.prodMk hA)
  refine ⟨(W.map fun ω => (X ω, projIcc (0 : ℝ) 1 zero_le_one (A ω))).toProbabilityMeasure, ?_, ?_⟩
  · refine Subtype.ext ?_
    change ((W.map fun ω => (X ω, projIcc (0 : ℝ) 1 zero_le_one (A ω))).prod
      (gaussianReal 0 1)).map complete = gaussianReal 0 1
    have h1 : IndepFun (fun ω => (X ω, projIcc (0 : ℝ) 1 zero_le_one (A ω))) Z W :=
      hi.comp hP measurable_id
    rw [← hZ1, ← (indepFun_iff_map_prod_eq_prod_map_map hXA.aemeasurable hZ.aemeasurable).1 h1,
      Measure.map_map continuous_complete.measurable (hXA.prodMk hZ), hZ1, ← h]
    refine Measure.map_congr ?_
    filter_upwards [hA1] with ω hω
    simp only [Function.comp_apply, complete]
    rw [projIcc_of_mem _ hω]
  · refine Subtype.ext ?_
    exact Measure.map_map measurable_fst hXA

end RandomVariables




theorem mem_completable_iff {ν : ProbabilityMeasure ℝ} : ν ∈ completable ↔
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : Measure Ω) (X A Z : Ω → ℝ),
      IsProbabilityMeasure W ∧ Measurable X ∧ Measurable A ∧ Measurable Z ∧
        W.map X = (ν : Measure ℝ) ∧ (∀ᵐ ω ∂W, A ω ∈ Icc (0 : ℝ) 1) ∧
        W.map Z = gaussianReal 0 1 ∧ IndepFun (fun ω => (X ω, A ω)) Z W ∧
        W.map (fun ω => X ω + √(1 - A ω) * Z ω) = gaussianReal 0 1 := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨(ℝ × I) × ℝ, inferInstance, (ρ : Measure (ℝ × I)).prod (gaussianReal 0 1),
      fun q => q.1.1, fun q => (q.1.2 : ℝ), fun q => q.2, inferInstance, by fun_prop, by fun_prop,
      by fun_prop, ?_, ae_of_all _ fun q => q.1.2.2, ?_, ?_, map_complete hρ⟩
    · rw [show (fun q : (ℝ × I) × ℝ => q.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_fst measurable_fst]
      simp
    · change Measure.map Prod.snd _ = _
      simp
    · exact indepFun_prod (X := fun p : ℝ × I => (p.1, (p.2 : ℝ))) (Y := fun z : ℝ => z)
        (by fun_prop) measurable_id
  · rintro ⟨Ω, _, W, X, A, Z, _, hX, hA, hZ, h1, h2, h3, h4, h5⟩
    have h6 := map_mem_completable hX hA hZ h2 h3 h4 h5
    rwa [show (W.map X).toProbabilityMeasure = ν from Subtype.ext h1] at h6

end CovarianceLoss.NormalCompletion
