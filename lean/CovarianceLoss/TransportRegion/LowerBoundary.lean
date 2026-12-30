import CovarianceLoss.ObservedCost
import CovarianceLoss.TransportRegion.LineBound
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Probability.Moments.CovarianceBilin






















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section General

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {U V : Ω → H}



theorem contraction_lower (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (T : H →L[ℝ] H)
    (hT : ∀ u, ‖T u‖ ≤ ‖u‖) (h : ∀ᵐ ω ∂μ, T (U ω) = 0) :
    ENNReal.ofReal (∫ ω, ‖T (V ω)‖ ^ 2 ∂μ) ≤ quadraticTransportSq (μ.map U) (μ.map V) := by
  refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_iInf fun hπ₁ ↦ le_iInf fun hπ₂ ↦ ?_
  have hId (ν : Measure H) : AEStronglyMeasurable (id : H → H) ν :=
    measurable_id.stronglyMeasurable.aestronglyMeasurable
  have ha := hU.aestronglyMeasurable.aemeasurable
  have hb := hV.aestronglyMeasurable.aemeasurable
  have hf : MemLp Prod.fst 2 π := by
    have h : MemLp id 2 (π.map Prod.fst) := by
      rw [hπ₁, memLp_map_measure_iff (hId _) ha]
      exact hU
    exact h.comp_of_map measurable_fst.aemeasurable
  have hg : MemLp Prod.snd 2 π := by
    have h : MemLp id 2 (π.map Prod.snd) := by
      rw [hπ₂, memLp_map_measure_iff (hId _) hb]
      exact hV
    exact h.comp_of_map measurable_snd.aemeasurable
  have hker : ∀ᵐ z ∂π, T z.1 = 0 := by
    have h' : ∀ᵐ u ∂π.map Prod.fst, T u = 0 := by
      rw [hπ₁]
      exact (ae_map_iff ha (measurableSet_eq_fun T.measurable measurable_const)).2 h
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have hc : Continuous fun u : H ↦ ‖T u‖ ^ 2 := T.continuous.norm.pow 2
  have i₁ : Integrable (fun z : H × H ↦ ‖T z.2‖ ^ 2) π := (T.comp_memLp' hg).norm.integrable_sq
  have i₂ := (hf.sub hg).norm.integrable_sq
  simp only [Pi.sub_apply] at i₂
  rw [squared_cost_integral hf hg, ← integral_snd_coupling hπ₂ hb hc]
  refine ENNReal.ofReal_le_ofReal (integral_mono_ae i₁ i₂ (hker.mono fun z hz ↦ ?_))
  have e : T z.2 = -T (z.1 - z.2) := by rw [map_sub, hz, zero_sub, neg_neg]
  simp only [e, norm_neg]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT _) 2

variable [CompleteSpace H]



theorem covarianceOperator_map_inner (hU : MemLp U 2 μ) (x y : H) :
    ⟪covarianceOperator (μ.map U) x, y⟫ = ∫ ω, ⟪x, U ω⟫ * ⟪y, U ω⟫ ∂μ := by
  have ha := hU.aestronglyMeasurable.aemeasurable
  have h : MemLp id 2 (μ.map U) := (memLp_map_measure_iff aestronglyMeasurable_id ha).2 hU
  have hc : Continuous fun z : H ↦ ⟪x, z⟫ * ⟪y, z⟫ := by fun_prop
  rw [covarianceOperator_inner h, integral_map ha hc.aestronglyMeasurable]

 
theorem covarianceOperator_map_symm (hU : MemLp U 2 μ) (x y : H) :
    ⟪covarianceOperator (μ.map U) x, y⟫ = ⟪x, covarianceOperator (μ.map U) y⟫ := by
  rw [covarianceOperator_map_inner hU, ← real_inner_comm, covarianceOperator_map_inner hU]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)



theorem covarianceOperator_map_eq_zero_iff (hU : MemLp U 2 μ) (x : H) :
    covarianceOperator (μ.map U) x = 0 ↔ ∀ᵐ ω ∂μ, ⟪x, U ω⟫ = 0 := by
  constructor
  · intro h
    have h₀ : (∫ ω, ⟪x, U ω⟫ ^ 2 ∂μ) = 0 := by
      have e := covarianceOperator_map_inner hU x x
      rw [h, inner_zero_left] at e
      rw [e]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq _)
    have hz := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _)
      (hU.const_inner x).integrable_sq).1 h₀
    exact hz.mono fun ω hω ↦ by simpa using hω
  · intro h
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [covarianceOperator_map_inner hU, inner_zero_left]
    exact integral_eq_zero_of_ae (h.mono fun ω hω ↦ by simp [hω])

omit [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] in


theorem ae_mem_orthogonal (N : Submodule ℝ H) [N.HasOrthogonalProjection] {X : Ω → H}
    (h : ∀ x ∈ N, ∀ᵐ ω ∂μ, ⟪x, X ω⟫ = 0) : ∀ᵐ ω ∂μ, X ω ∈ Nᗮ := by
  have hd := TopologicalSpace.denseRange_denseSeq H
  have hall : ∀ᵐ ω ∂μ, ∀ j, ⟪N.starProjection (TopologicalSpace.denseSeq H j), X ω⟫ = 0 :=
    ae_all_iff.2 fun j ↦ h _ (N.starProjection_apply_mem _)
  refine hall.mono fun ω hω ↦ ?_
  rw [← Submodule.starProjection_apply_eq_zero_iff]
  have hz : ∀ y : H, ⟪y, N.starProjection (X ω)⟫ = 0 := by
    intro y
    refine hd.induction_on y (isClosed_eq (by fun_prop) continuous_const) fun j ↦ ?_
    rw [← Submodule.inner_starProjection_left_eq_right]
    exact hω j
  exact inner_self_eq_zero.1 (hz _)




theorem projection_of_comp_eq_zero (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (h : covarianceOperator (μ.map U) ∘L covarianceOperator (μ.map fun ω ↦ V ω - U ω) = 0) :
    ∀ᵐ ω ∂μ, U ω = (LinearMap.range
      (covarianceOperator (μ.map U) : H →ₗ[ℝ] H)).topologicalClosure.starProjection (V ω) := by
  have hW : MemLp (fun ω ↦ V ω - U ω) 2 μ := hV.sub hU
  have hAD (x : H) : covarianceOperator (μ.map U)
      (covarianceOperator (μ.map fun ω ↦ V ω - U ω) x) = 0 := by
    have e := congrArg (fun T : H →L[ℝ] H ↦ T x) h
    simpa using e
  let K : Submodule ℝ H :=
    (LinearMap.range (covarianceOperator (μ.map U) : H →ₗ[ℝ] H)).topologicalClosure
  let N : Submodule ℝ H :=
    LinearMap.ker (covarianceOperator (μ.map fun ω ↦ V ω - U ω) : H →ₗ[ℝ] H)
  have hKN : K ≤ N := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (covarianceOperator (μ.map fun ω ↦ V ω - U ω)).isClosed_ker
    rintro _ ⟨y, rfl⟩
    refine LinearMap.mem_ker.2 (ext_inner_right ℝ fun z ↦ ?_)
    change ⟪covarianceOperator (μ.map fun ω ↦ V ω - U ω) (covarianceOperator (μ.map U) y), z⟫ =
      ⟪0, z⟫
    rw [covarianceOperator_map_symm hW, covarianceOperator_map_symm hU, hAD, inner_zero_right,
      inner_zero_left]
  have h₁ : ∀ᵐ ω ∂μ, U ω ∈ Kᗮᗮ := by
    refine ae_mem_orthogonal Kᗮ fun x hx ↦ (covarianceOperator_map_eq_zero_iff hU x).1 ?_
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [covarianceOperator_map_symm hU, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ y)) hx
  have h₂ : ∀ᵐ ω ∂μ, V ω - U ω ∈ Kᗮ :=
    ae_mem_orthogonal K fun x hx ↦
      (covarianceOperator_map_eq_zero_iff hW x).1 (LinearMap.mem_ker.1 (hKN hx))
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  rw [Submodule.orthogonal_orthogonal] at hω₁
  have e₁ := Submodule.starProjection_eq_self_iff.2 hω₁
  have e₂ := (Submodule.starProjection_apply_eq_zero_iff _).2 hω₂
  rw [map_sub, sub_eq_zero] at e₂
  exact (e₂.trans e₁).symm




theorem covarianceOperator_comp_eq_zero_iff (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    covarianceOperator (μ.map U) ∘L covarianceOperator (μ.map fun ω ↦ V ω - U ω) = 0 ↔
      ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection),
        ∀ᵐ ω ∂μ, U ω = K.starProjection (V ω) := by
  have hW : MemLp (fun ω ↦ V ω - U ω) 2 μ := hV.sub hU
  constructor
  · exact fun h ↦ ⟨_, inferInstance, projection_of_comp_eq_zero hU hV h⟩
  · rintro ⟨K, hK, h⟩
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change covarianceOperator (μ.map U) (covarianceOperator (μ.map fun ω ↦ V ω - U ω) x) = 0
    rw [covarianceOperator_map_eq_zero_iff hU]
    have hD : K.starProjection (covarianceOperator (μ.map fun ω ↦ V ω - U ω) x) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      intro k hk
      rw [real_inner_comm, covarianceOperator_map_inner hW]
      refine integral_eq_zero_of_ae (h.mono fun ω hω ↦ ?_)
      have e : ⟪k, V ω - U ω⟫ = 0 := by
        rw [hω, real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero _ _ hk
      simp [e]
    refine h.mono fun ω hω ↦ ?_
    rw [hω, ← Submodule.inner_starProjection_left_eq_right, hD, inner_zero_left]

 
theorem covarianceOperator_map_eq_covarianceBilin [IsFiniteMeasure μ] (hU : MemLp U 2 μ)
    (h₀ : (∫ ω, U ω ∂μ) = 0) (x y : H) :
    ⟪covarianceOperator (μ.map U) x, y⟫ = covarianceBilin (μ.map U) x y := by
  have ha := hU.aestronglyMeasurable.aemeasurable
  have h : MemLp id 2 (μ.map U) := (memLp_map_measure_iff aestronglyMeasurable_id ha).2 hU
  have hz : (∫ z, id z ∂μ.map U) = 0 := by
    rw [integral_map ha aestronglyMeasurable_id]
    exact h₀
  rw [covarianceOperator_inner h, covarianceBilin_apply h, hz]
  simp only [sub_zero]

end General

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}



noncomputable def centeredInitial (Φ : E → H) (n : ℕ) (x : Fin n → E)
    (ω : CoupledPath (Fin n → E) E) : H :=
  (∫ y, Φ y ∂initialMeasure (Fin n → E) E ω) - ∫ y, Φ y ∂R.opinion n x

 
noncomputable def centeredTerminal (Φ : E → H) (n : ℕ) (x : Fin n → E)
    (ω : CoupledPath (Fin n → E) E) : H :=
  (R.jointLaw ha n x)[fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω |
    ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω - ∫ y, Φ y ∂R.opinion n x

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem initial_mean (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    MemLp (fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω) 2 (R.jointLaw ha n x) ∧
      (∫ ω, ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω ∂R.jointLaw ha n x) =
        ∫ y, Φ y ∂R.opinion n x := by
  have hβ := R.jointLaw_initial_beta ha n x
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hiM : MemLp Φ 2 (initialMeasure (Fin n → E) E ∘ₘ R.jointLaw ha n x) := by
    rw [hm]
    exact hi
  refine ⟨memLp_feature_mean hiM, ?_⟩
  have h := setIntegral_feature_mean (hiM.integrable (by norm_num)) Set.univ
  rwa [Measure.restrict_univ, hm] at h

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem memLp_centeredInitial (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    MemLp (centeredInitial R Φ n x) 2 (R.jointLaw ha n x) :=
  (initial_mean R ha n x hi).1.sub (memLp_const _)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem memLp_centeredTerminal (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    MemLp (centeredTerminal R ha Φ n x) 2 (R.jointLaw ha n x) :=
  ((initial_mean R ha n x hi).1.condExp (by norm_num)).sub (memLp_const _)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_centeredInitial (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    (∫ ω, centeredInitial R Φ n x ω ∂R.jointLaw ha n x) = 0 := by
  obtain ⟨hv, hmean⟩ := initial_mean R ha n x hi
  unfold centeredInitial
  rw [integral_sub (hv.integrable (by norm_num)) (integrable_const _), hmean, integral_const,
    probReal_univ, one_smul, sub_self]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_centeredTerminal (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    (∫ ω, centeredTerminal R ha Φ n x ω ∂R.jointLaw ha n x) = 0 := by
  obtain ⟨hv, hmean⟩ := initial_mean R ha n x hi
  have hle : (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) ≤
      (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le fun k ↦ (observed (Fin n → E) E (ProbabilityMeasure E)).le k
  unfold centeredTerminal
  rw [integral_sub ((hv.condExp (by norm_num)).integrable (by norm_num)) (integrable_const _),
    integral_condExp hle, hmean, integral_const, probReal_univ, one_smul, sub_self]



theorem centeredTerminal_ae_eq (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha Φ n x ω =
      R.terminalFeature Φ n x (observations ω) - ∫ y, Φ y ∂R.opinion n x := by
  filter_upwards [R.terminalFeature_eq_joint ha n x hΦ hi] with ω hω
  unfold centeredTerminal
  rw [← hω, Function.comp_apply]



theorem featureLoss_eq_residual (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    R.featureLoss Φ n x = n * ∫ ω, ‖centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω‖ ^ 2
      ∂R.jointLaw ha n x := by
  obtain ⟨_, _, _, _, _, hcost, _⟩ := R.jointLaw_hilbert ha n x hΦ hi
  rw [R.featureLoss_eq_joint ha hΦ n x, ← integral_const_mul]
  refine hcost.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
  change ‖Real.sqrt n • centeredTerminal R ha Φ n x ω -
    Real.sqrt n • centeredInitial R Φ n x ω‖ ^ 2 = _
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n),
    norm_sub_rev]




theorem lower_boundary_of_projection (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hP : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    W ^ 2 = R.featureLoss Φ n x := by
  intro q F L L' W
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨hfin, hlo, -⟩ := R.observed_transport ha n x hΦ hi
  refine le_antisymm hlo ?_
  have hU := (memLp_centeredTerminal R ha n x hi).const_smul (Real.sqrt n)
  have hV := (memLp_centeredInitial R ha n x hi).const_smul (Real.sqrt n)
  have key := contraction_lower hU hV Kᗮ.starProjection
    (fun u ↦ Kᗮ.norm_starProjection_apply_le u) (hP.mono fun ω hω ↦ by
      rw [Pi.smul_apply, map_smul, hω,
        Submodule.starProjection_orthogonal_apply_eq_zero (K.starProjection_apply_mem _),
        smul_zero])
  have hL : quadraticTransportSq L L' = quadraticTransportSq
      ((R.jointLaw ha n x).map (Real.sqrt n • centeredTerminal R ha Φ n x))
      ((R.jointLaw ha n x).map (Real.sqrt n • centeredInitial R Φ n x)) := by
    unfold L L' q
    rw [R.terminalFeature_map ha n x hΦ hi hF, R.initialFeature_map ha n x hΦ hF]
    rfl
  change R.featureLoss Φ n x ≤ Real.sqrt (quadraticTransportSq L L').toReal ^ 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ← ENNReal.ofReal_le_iff_le_toReal hfin, hL]
  refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) key
  rw [featureLoss_eq_residual R ha n x hΦ hi, ← integral_const_mul]
  refine integral_congr_ae (hP.mono fun ω hω ↦ ?_)
  beta_reduce
  rw [Pi.smul_apply, map_smul, Submodule.starProjection_orthogonal_val, ← hω, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]




theorem covariance_criterion (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    covarianceOperator ((R.jointLaw ha n x).map (centeredTerminal R ha Φ n x)) ∘L
        covarianceOperator ((R.jointLaw ha n x).map fun ω ↦
          centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) = 0 ↔
      ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
        centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) :=
  covarianceOperator_comp_eq_zero_iff (memLp_centeredTerminal R ha n x hi)
    (memLp_centeredInitial R ha n x hi)

 
theorem lower_boundary_of_covariance (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (hAD : covarianceOperator ((R.jointLaw ha n x).map (centeredTerminal R ha Φ n x)) ∘L
      covarianceOperator ((R.jointLaw ha n x).map fun ω ↦
        centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) = 0) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    W ^ 2 = R.featureLoss Φ n x := by
  obtain ⟨K, hK, hP⟩ := (covariance_criterion R ha n x hi).1 hAD
  exact lower_boundary_of_projection R ha n x hΦ hi K hP

 
theorem covariance_centeredTerminal (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x))
    (h k : H) :
    ⟪covarianceOperator ((R.jointLaw ha n x).map (centeredTerminal R ha Φ n x)) h, k⟫ =
      covarianceBilin ((R.jointLaw ha n x).map (centeredTerminal R ha Φ n x)) h k :=
  covarianceOperator_map_eq_covarianceBilin (memLp_centeredTerminal R ha n x hi)
    (integral_centeredTerminal R ha n x hi) h k

 
theorem covariance_residual (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x))
    (h k : H) :
    ⟪covarianceOperator ((R.jointLaw ha n x).map fun ω ↦
        centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) h, k⟫ =
      covarianceBilin ((R.jointLaw ha n x).map fun ω ↦
        centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) h k := by
  have hV := memLp_centeredInitial R ha n x hi
  have hU := memLp_centeredTerminal R ha n x hi
  refine covarianceOperator_map_eq_covarianceBilin (hV.sub hU) ?_ h k
  rw [integral_sub' (hV.integrable (by norm_num)) (hU.integrable (by norm_num)),
    integral_centeredInitial R ha n x hi, integral_centeredTerminal R ha n x hi, sub_zero]

 
theorem lower_boundary_of_loss_zero (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (h₀ : R.featureLoss Φ n x = 0) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    W ^ 2 = R.featureLoss Φ n x := by
  intro q F L L' W
  obtain ⟨-, hlo, -⟩ := R.observed_transport ha n x hΦ hi
  refine le_antisymm hlo ?_
  rw [h₀]
  exact sq_nonneg W



theorem lower_boundary_of_frozen (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (h : ∀ᵐ y ∂continuation (R.future n) x,
      R.terminalFeature Φ n x y = ∫ z, Φ z ∂R.opinion n x) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    W ^ 2 = R.featureLoss Φ n x := by
  refine lower_boundary_of_projection R ha n x hΦ hi ⊥ ?_
  rw [← R.jointLaw_observations ha n x] at h
  filter_upwards [ae_of_ae_map measurable_observations.aemeasurable h,
    centeredTerminal_ae_eq R ha n x hΦ hi] with ω hω hjoint
  rw [Submodule.starProjection_bot, hjoint, hω, sub_self]
  rfl

end Rule

end CovarianceLoss.TransportRegion
