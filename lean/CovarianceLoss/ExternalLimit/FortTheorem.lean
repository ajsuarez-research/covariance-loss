import CovarianceLoss.ExternalLimit.LocalizedRecursion
import CovarianceLoss.LocalizedSampling.FortHypotheses



























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix LocalizedSampling SpectralCollapse
  CovarianceOrder
open scoped Topology ENNReal RealInnerProductSpace symmDiff

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {m : Type*} [Fintype m] [DecidableEq m]





theorem exists_contracting_coordinates {J : Matrix m m ℝ} {L a : ℝ} (hL : 1 / 2 < L)
    (hJ : IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L)) (ha : 0 ≤ a) :
    (∀ z ∈ spectrum ℂ ((-J).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) ∧
      ∃ (ρ : ℝ) (N : ℕ) (T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m),
        1 / 2 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ N ∧ T * T' = 1 ∧ T' * T = 1 ∧ ∀ k ≥ N,
          ‖1 - (a + k + 1)⁻¹ • (T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T')‖ ≤
            1 - ρ * (a + k + 1)⁻¹ := by
  have hre (z : ℂ) (hz : z ∈ spectrum ℂ ((-J).map Complex.ofRealHom)) : L ≤ z.re := by
    have e : (-J).map Complex.ofRealHom = -(J.map Complex.ofRealHom) := by
      ext i j
      simp
    rw [e, ← spectrum.neg_eq, Set.mem_neg] at hz
    have h4 := hJ.2 ⟨-z, hz, rfl⟩
    rw [Complex.neg_re] at h4
    linarith
  refine ⟨fun z hz => by linarith [hre z hz, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num], ?_⟩
  obtain ⟨ρ', hρ', hρ'L⟩ := exists_between (lt_min hL (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨ρ, hρ, hρρ'⟩ := exists_between hρ'
  have hAρ : ∀ z ∈ spectrum ℂ ((-J).map Complex.ofRealHom), ρ' < z.re := fun z hz =>
    (hρ'L.trans_le (min_le_left _ _)).trans_le (hre z hz)
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hAρ
  obtain ⟨T, T', hTT', hT'T, -, hin⟩ := exists_sqrt_coordinates hG
  obtain ⟨N, hN, hcon⟩ := exists_step_contraction (coercive_coordinates hco hTT' hin) (ε := 0)
    (ρ := ρ) (a := a) (by linarith) ha
  exact ⟨ρ, N, T, T', hρ, (hρρ'.trans (hρ'L.trans_le (min_le_right _ _))).le, hN, hTT', hT'T,
    fun k hk => (hcon k hk).2 _ (by rw [sub_self, norm_zero])⟩



theorem measurableSet_eventually_mem (ℱ : Filtration ℕ m₀) {B : ℕ → Set Ω}
    (hB : ∀ k, MeasurableSet[ℱ k] (B k)) :
    MeasurableSet[⨆ k, ℱ k] {ω | ∀ᶠ k in atTop, ω ∈ B k} := by
  have e : {ω | ∀ᶠ k in atTop, ω ∈ B k} = ⋃ K : ℕ, ⋂ k : ℕ, ⋂ _ : K ≤ k, B k := by
    ext ω
    simp only [Set.mem_ofPred_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (le_iSup (fun k => (ℱ k : MeasurableSpace Ω)) k) _ (hB k)

section General

variable {γ : ℕ → ℝ} {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U : Matrix m m ℝ}
  {Q D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L γs : ℝ}



theorem stronglyMeasurable_state_of_fortHypotheses
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (n : ℕ) : StronglyMeasurable[ℱ n] (θ n) := by
  induction n with
  | zero => exact hθ0
  | succ n ih =>
    have h1 : θ (n + 1) = fun ω => θ n ω + γ (n + 1) • h (θ n ω) + γ (n + 1) • e (n + 1) ω +
        γ (n + 1) • (r₁ (n + 1) ω + r₂ (n + 1) ω) := funext fun ω => hF.recursion n ω
    rw [h1]
    have h2 : StronglyMeasurable[ℱ (n + 1)] fun ω => h (θ n ω) :=
      ((hF.measurable_field.comp ih.measurable).stronglyMeasurable).mono (ℱ.mono n.le_succ)
    exact (((ih.mono (ℱ.mono n.le_succ)).add (h2.const_smul (γ (n + 1)))).add
      ((hF.adapted_increment n).const_smul (γ (n + 1)))).add
        ((hF.adapted_remainder n).const_smul (γ (n + 1)))



theorem measurableSet_tendsto_of_fortHypotheses
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs)
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) :
    MeasurableSet[⨆ k, ℱ k] {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} :=
  measurableSet_tendsto (𝓝 ϑ) fun q =>
    ((stronglyMeasurable_state_of_fortHypotheses hF hθ0 q).mono
      (le_iSup (fun k => (ℱ k : MeasurableSpace Ω)) q)).measurable

 
theorem measure_tendsto_ne_zero_of_fortHypotheses
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs) :
    μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ≠ 0 := by
  intro h0
  have h1 : cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} = 0 := by
    rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 h0, smul_zero]
  have h2 := hF.tendsto_prob
  rw [h1] at h2
  simp only [FunLike.coe_zero, Pi.zero_apply] at h2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)



theorem tendsto_inter_eventually_eq_of_fortHypotheses
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ D₂ B B' L γs) (i : ℕ) :
    {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k} =
      {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ B' i := by
  ext ω
  refine ⟨fun hω => ⟨hω.1, ?_⟩, fun hω => ⟨hω.1, ?_⟩⟩
  · have h1 : ∀ᶠ k in atTop, ω ∈ B i k := hω.2
    obtain ⟨k, hk1, hk2⟩ := ((hF.tendsto_events i ω hω.1).and h1).exists
    exact hk1.1 hk2
  · have h1 : ∀ᶠ k in atTop, (ω ∈ B i k ↔ ω ∈ B' i) := hF.tendsto_events i ω hω.1
    exact h1.mono fun k hk => hk.2 hω.2

end General

section Fort

variable [IsProbabilityMeasure μ] {θ e r₁ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {Q D₁ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L a : ℝ}




theorem tendsto_setIntegral_cexp_fort_event
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ)
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (i : ℕ) (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real ({ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
        {ω | ∀ᶠ k in atTop, ω ∈ B i k}) : ℂ) *
          (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  have hL : 1 / 2 < L := by
    have h1 := hF.gain
    rw [div_lt_one (by linarith [hF.hurwitz.1])] at h1
    linarith
  obtain ⟨hA2, ρ, N, T, T', hρ, hρ1, hN, hTT', hT'T, hc⟩ :=
    exists_contracting_coordinates hL hF.hurwitz.2 ha
  have hV' : lyapunovShift (-J) * V + V * (lyapunovShift (-J))ᵀ = U :=
    (fort_covariance (-J) U V).1 (by rw [neg_neg]; exact hV)
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      A₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) * T' := ⟨_, rfl⟩
  obtain ⟨Γ₁, hΓ₁⟩ : ∃ Γ₁ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
      Γ₁ = T * toEuclideanCLM (n := m) (𝕜 := ℝ) U * star T := ⟨_, rfl⟩
  rw [← hA₁] at hc
  have hrec (n : ℕ) (ω : Ω) : T (θ (n + 1) ω - ϑ) = (1 - (a + n + 1)⁻¹ • A₁) (T (θ n ω - ϑ)) +
      (a + n + 1)⁻¹ • (T (e (n + 1) ω) + T (r₁ (n + 1) ω)) := by
    have e3 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (θ n ω - ϑ) =
        -toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ) := by
      rw [map_neg]
      rfl
    have e1 : A₁ (T (θ n ω - ϑ)) = -T (toEuclideanCLM (n := m) (𝕜 := ℝ) J (θ n ω - ϑ)) := by
      rw [hA₁]
      change T (toEuclideanCLM (n := m) (𝕜 := ℝ) (-J) (T' (T (θ n ω - ϑ)))) = _
      rw [apply_apply_of_mul_eq_one hT'T, e3, map_neg]
    have e2 : (1 - (a + n + 1)⁻¹ • A₁) (T (θ n ω - ϑ)) =
        T (θ n ω - ϑ) - (a + n + 1)⁻¹ • A₁ (T (θ n ω - ϑ)) := rfl
    have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    have e5 : θ (n + 1) ω = θ n ω + (a + ((n + 1 : ℕ) : ℝ))⁻¹ • h (θ n ω) +
        (a + ((n + 1 : ℕ) : ℝ))⁻¹ • e (n + 1) ω +
          (a + ((n + 1 : ℕ) : ℝ))⁻¹ • (r₁ (n + 1) ω + 0) := hF.recursion n ω
    rw [add_zero, hlin, e4] at e5
    rw [e2, e1, e5]
    simp only [map_add, map_sub, map_smul, smul_neg, sub_neg_eq_add, smul_add, smul_sub]
    module
  have hξ (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => T (e (k + 1) ω) :=
    T.continuous.comp_stronglyMeasurable (hF.adapted_increment k)
  have hξ2 (k : ℕ) : MemLp (fun ω => T (e (k + 1) ω)) 2 μ := T.comp_memLp' (he2 k)
  have hξ0 (k : ℕ) : μ[fun ω => T (e (k + 1) ω) | ℱ k] =ᵐ[μ] 0 := by
    have h0 : (T ∘ μ[e (k + 1) | ℱ k]) =ᵐ[μ] μ[T ∘ e (k + 1) | ℱ k] :=
      T.comp_condExp_comm ((he2 k).integrable one_le_two)
    filter_upwards [h0, hF.increment k] with ω h1 h2
    have h3 : μ[fun ω => T (e (k + 1) ω) | ℱ k] ω = T (μ[e (k + 1) | ℱ k] ω) := h1.symm
    rw [h3, h2, Pi.zero_apply, map_zero]
  have hQ (k : ℕ) (v : EuclideanSpace ℝ m) : μ[fun ω => ⟪v, T (e (k + 1) ω)⟫ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω => ⟪v, (T * Q k ω * star T) v⟫ := by
    have h1 : (fun ω => ⟪v, T (e (k + 1) ω)⟫ ^ 2) = fun ω => ⟪star T v, e (k + 1) ω⟫ ^ 2 := by
      funext ω
      rw [inner_star_apply]
    rw [h1]
    filter_upwards [hF.covariance k (star T v)] with ω hω
    exact hω.trans (inner_star_apply T v (Q k ω (star T v)))
  have hQlim : ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ) →
      Tendsto (fun k => T * Q k ω * star T) atTop (𝓝 Γ₁) := by
    filter_upwards [hF.tendsto_D₁] with ω hω hθ
    have h1 : Tendsto (fun k => Q k ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) U)) := by
      have h2 := (hω hθ).const_add (toEuclideanCLM (n := m) (𝕜 := ℝ) U)
      rw [add_zero] at h2
      refine h2.congr fun k => ?_
      have h3 : Q k ω = toEuclideanCLM (n := m) (𝕜 := ℝ) U + D₁ k ω + 0 :=
        hF.covariance_split k ω
      rw [h3, add_zero]
    rw [hΓ₁]
    exact (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
  have hΓ0 (x : EuclideanSpace ℝ m) : 0 ≤ ⟪x, Γ₁ x⟫ := by
    have h1 : ⟪x, Γ₁ x⟫ = ⟪star T x, toEuclideanCLM (n := m) (𝕜 := ℝ) U (star T x)⟫ := by
      rw [hΓ₁]
      exact (inner_star_apply T x (toEuclideanCLM (n := m) (𝕜 := ℝ) U (star T x))).symm
    rw [h1, inner_toEuclideanCLM]
    have h2 := hF.posDef.posSemidef.dotProduct_mulVec_nonneg (star T x).ofLp
    rwa [star_trivial] at h2
  obtain ⟨b, hb⟩ := hbd i
  obtain ⟨bb, z, hbb, hz, hz0, hrz⟩ := hF.remainder₁ i
  have hz0' : Tendsto (fun n => ∫ ω, ‖T (z n ω)‖ ∂μ) atTop (𝓝 0) := by
    have h1 := hz0.const_mul ‖T‖
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) h1
    rw [← integral_const_mul]
    exact integral_mono (T.integrable_comp (hz n)).norm ((hz n).norm.const_mul _)
      fun ω => T.le_opNorm _
  have hrz' (ω : Ω) (hω : ω ∈ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩
      {ω | ∀ᶠ k in atTop, ω ∈ B i k}) (n : ℕ) :
      √(a + n + 1) • T (r₁ (n + 1) ω) = bb n ω • T (z n ω) := by
    rw [tendsto_inter_eventually_eq_of_fortHypotheses hF i] at hω
    have h1 : (√((a + ((n + 1 : ℕ) : ℝ))⁻¹))⁻¹ • r₁ (n + 1) ω = bb n ω • z n ω :=
      hrz n ω hω.2
    have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    rw [e4, Real.sqrt_inv, inv_inv] at h1
    have h2 := congrArg T h1
    rwa [T.map_smul, T.map_smul] at h2
  have hst := tendsto_setIntegral_cexp_state (μ := μ) (ℱ := ℱ) (A := A₁) (Γ := Γ₁)
    (Y := fun n ω => T (θ n ω - ϑ)) (ξ := fun k ω => T (e (k + 1) ω))
    (r := fun k ω => T (r₁ (k + 1) ω)) (Q := fun k ω => T * Q k ω * star T) (B := B i)
    (E := {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k})
    (b := ‖T‖ * b) (bb := bb) (z := fun n ω => T (z n ω)) ha hρ hρ1 hN hc hrec
    (fun n => T.continuous.comp_stronglyMeasurable
      (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const))
    hξ hξ2 hξ0 (hF.measurable_events i)
    (fun k => (hb k).mono fun ω h1 h2 =>
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h1 h2) (norm_nonneg _)))
    hQ ((measurableSet_tendsto_of_fortHypotheses hF hθ0).inter
      (measurableSet_eventually_mem ℱ (hF.measurable_events i)))
    (.of_forall fun ω hω => hω.2) (hQlim.mono fun ω h1 hω => h1 hω.1) hΓ0
    (hbb.mono fun ω h1 _ => h1) (fun n => T.integrable_comp (hz n)) hz0'
    (.of_forall fun ω hω n => hrz' ω hω n) (star T' u) 1
  have hw : Scheme.limitVariance A₁ Γ₁ (star T' u) = u.ofLp ⬝ᵥ V *ᵥ u.ofLp := by
    rw [hA₁, hΓ₁, limitVariance_conj hTT' hT'T, limitVariance_eq hA2 hV']
  have e0 : (1 : ℝ) ^ 2 / 2 * (u.ofLp ⬝ᵥ V *ᵥ u.ofLp) = u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2 := by ring
  rw [hw, e0] at hst
  refine hst.congr fun n => ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e1 : ⟪star T' u, T (θ n ω - ϑ)⟫ = ⟪u, θ n ω - ϑ⟫ := by
    rw [inner_star_apply, apply_apply_of_mul_eq_one hT'T]
  change Complex.exp ((1 * (√(a + n) * ⟪star T' u, T (θ n ω - ϑ)⟫) : ℝ) * Complex.I) =
    Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I)
  rw [one_mul, e1]







theorem tendsto_setIntegral_cexp_of_fortHypotheses
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ)
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (u : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)},
        Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) *
        (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ))) := by
  have hle : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Set Ω, E₀ = {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} := ⟨_, rfl⟩
  obtain ⟨Ei, hEi⟩ : ∃ Ei : ℕ → Set Ω,
      Ei = fun i => E₀ ∩ {ω | ∀ᶠ k in atTop, ω ∈ B i k} := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Ω → ℂ, f = fun (n : ℕ) (ω : Ω) =>
      Complex.exp ((√(a + n) * ⟪u, θ n ω - ϑ⟫ : ℝ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ, g = (Real.exp (-(u.ofLp ⬝ᵥ V *ᵥ u.ofLp / 2)) : ℂ) := ⟨_, rfl⟩
  have hE₀m : MeasurableSet E₀ := by
    rw [hE₀]
    exact hle _ (measurableSet_tendsto_of_fortHypotheses hF hθ0)
  have hEim (i : ℕ) : MeasurableSet (Ei i) := by
    rw [hEi]
    exact hE₀m.inter (hle _ (measurableSet_eventually_mem ℱ (hF.measurable_events i)))
  have hsub (i : ℕ) : Ei i ⊆ E₀ := by
    rw [hEi]
    exact Set.inter_subset_left
  have hp0 : μ.real E₀ ≠ 0 := by
    rw [hE₀]
    exact ENNReal.toReal_ne_zero.2
      ⟨measure_tendsto_ne_zero_of_fortHypotheses hF, measure_ne_top _ _⟩
  have hprob : Tendsto (fun i => μ.real (Ei i)) atTop (𝓝 (μ.real E₀)) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hF.tendsto_prob).const_mul
      (μ.real E₀)
    rw [ENNReal.toReal_one, mul_one] at h1
    refine h1.congr fun i => ?_
    have h2 : μ.real E₀ * (cond μ E₀ (B' i)).toReal = μ.real (E₀ ∩ B' i) := by
      rw [cond_apply hE₀m, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
        ← measureReal_def, mul_inv_cancel_left₀ hp0]
    have h3 : Ei i = E₀ ∩ B' i := by
      rw [hEi, hE₀]
      exact tendsto_inter_eventually_eq_of_fortHypotheses hF i
    rw [h3, ← h2, hE₀]
    rfl
  have hlim (i : ℕ) : Tendsto (fun n => ∫ ω in Ei i, f n ω ∂μ) atTop
      (𝓝 ((μ.real (Ei i) : ℂ) * g)) := by
    rw [hEi, hE₀, hf, hg]
    exact tendsto_setIntegral_cexp_fort_event hF ha hlin hθ0 he2 hbd hV i u
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    rw [hf]
    exact ((by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((s : ℝ) * Complex.I)).comp_stronglyMeasurable
        ((stronglyMeasurable_const.inner
          (((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const)).const_mul _)).aestronglyMeasurable
  have hnorm (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ 1 := by
    rw [hf]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  suffices key : Tendsto (fun n => ∫ ω in E₀, f n ω ∂μ) atTop (𝓝 ((μ.real E₀ : ℂ) * g)) by
    rw [hE₀, hf, hg] at key
    exact key
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ : ∃ i, (μ.real E₀ - μ.real (Ei i)) * (1 + ‖g‖) < ε / 2 := by
    have h1 := (hprob.const_sub (μ.real E₀)).mul_const (1 + ‖g‖)
    rw [sub_self, zero_mul] at h1
    exact (h1.eventually_lt_const (by positivity)).exists
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hlim i) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = μ.real E₀ - μ.real (Ei i) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact sub_nonneg.2 (measureReal_mono (hsub i))
  have h1 : ‖∫ ω in E₀, f n ω ∂μ - ∫ ω in Ei i, f n ω ∂μ‖ ≤ d := by
    have h := norm_setIntegral_sub_setIntegral_le (μ := μ) hE₀m (hEim i) (hfm n) (C := 1)
      (hnorm n)
    rwa [symmDiff_of_ge (hsub i), measureReal_sdiff (hsub i) (hEim i), one_mul, ← hd] at h
  have h2 := hn₀ n hn
  rw [dist_eq_norm] at h2 ⊢
  have h3 : ‖(μ.real (Ei i) : ℂ) * g - (μ.real E₀ : ℂ) * g‖ = d * ‖g‖ := by
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, ← hd, abs_of_nonneg hd0]
  have h4 : ∫ ω in E₀, f n ω ∂μ - (μ.real E₀ : ℂ) * g =
      (∫ ω in E₀, f n ω ∂μ - ∫ ω in Ei i, f n ω ∂μ) +
        (∫ ω in Ei i, f n ω ∂μ - (μ.real (Ei i) : ℂ) * g) +
          ((μ.real (Ei i) : ℂ) * g - (μ.real E₀ : ℂ) * g) := by ring
  rw [h4]
  refine (norm_add₃_le).trans_lt ?_
  rw [h3]
  rw [← hd] at hi
  have h5 : d * (1 + ‖g‖) = d + d * ‖g‖ := by ring
  linarith




theorem tendsto_charFun_of_fortHypotheses
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ)
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (t : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => charFun ((cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}).map
      fun ω => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ)) t) atTop
        (𝓝 (charFun (multivariateGaussian 0 V) t)) := by
  have hL : 1 / 2 < L := by
    have h1 := hF.gain
    rw [div_lt_one (by linarith [hF.hurwitz.1])] at h1
    linarith
  have hA2 := (exists_contracting_coordinates hL hF.hurwitz.2 ha).1
  have hV' : lyapunovShift (-J) * V + V * (lyapunovShift (-J))ᵀ = U :=
    (fort_covariance (-J) U V).1 (by rw [neg_neg]; exact hV)
  have hVpsd : V.PosSemidef :=
    stable_pos _ V U (lyapunovShift_spectrum_re hA2) hV' hF.posDef.posSemidef
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  have hp0 : (μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
      ⟨measure_tendsto_ne_zero_of_fortHypotheses hF, measure_ne_top _ _⟩)
  have h1 := (tendsto_setIntegral_cexp_of_fortHypotheses hF ha hlin hθ0 he2 hbd hV t).const_mul
    ((μ.real {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} : ℂ)⁻¹)
  rw [inv_mul_cancel_left₀ hp0] at h1
  have h2 : charFun (multivariateGaussian 0 V) t =
      (Real.exp (-(t.ofLp ⬝ᵥ V *ᵥ t.ofLp / 2)) : ℂ) := by
    rw [charFun_multivariateGaussian hVpsd]
    simp
  rw [h2]
  refine h1.congr fun n => ?_
  have hm0 : StronglyMeasurable fun ω => θ n ω - ϑ :=
    ((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const
  have hm : Measurable fun ω => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ) :=
    (hm0.const_smul (√((a + n)⁻¹))⁻¹).measurable
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), integral_cond_eq,
    Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only
  rw [real_inner_smul_left, real_inner_comm, Real.sqrt_inv, inv_inv]








theorem tendstoInDistribution_of_fortHypotheses
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0)) (he2 : ∀ k, MemLp (e (k + 1)) 2 μ)
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (multivariateGaussian 0 V) := by
  have hθm := stronglyMeasurable_state_of_fortHypotheses hF hθ0
  refine TendstoInDistribution.of_tendsto_charFun (fun n => ?_) aemeasurable_id fun t => ?_
  · have hm0 : StronglyMeasurable fun ω => θ n ω - ϑ :=
      ((hθm n).mono (ℱ.le n)).sub stronglyMeasurable_const
    exact (hm0.const_smul (√((a + n)⁻¹))⁻¹).measurable.aemeasurable
  · rw [Measure.map_id]
    exact tendsto_charFun_of_fortHypotheses hF ha hlin hθ0 he2 hbd hV t

end Fort

end CovarianceLoss.ExternalLimit
