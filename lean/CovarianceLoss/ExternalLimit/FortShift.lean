import CovarianceLoss.ExternalLimit.FortSampling






















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.LocalizedSampling
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {m : Type*} [Fintype m] [DecidableEq m]

 
def shiftFiltration (ℱ : Filtration ℕ m₀) (K : ℕ) : Filtration ℕ m₀ where
  seq k := ℱ (K + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij K)
  le' k := ℱ.le (K + k)

theorem shiftFiltration_apply (ℱ : Filtration ℕ m₀) (K k : ℕ) :
    shiftFiltration ℱ K k = ℱ (K + k) :=
  rfl

 
theorem tendsto_shift_iff {α : Type*} {f : ℕ → α} {l : Filter α} (K : ℕ) :
    Tendsto (fun q => f (K + q)) atTop l ↔ Tendsto f atTop l := by
  have e : (fun q => f (K + q)) = fun q => f (q + K) := funext fun q => by rw [Nat.add_comm]
  rw [e]
  exact tendsto_add_atTop_iff_nat K

section Shift

variable {γ : ℕ → ℝ} {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U : Matrix m m ℝ}
  {Q D₁ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L γs : ℝ}




theorem fortHypotheses_shift
    (hF : FortHypotheses μ ℱ γ θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁ (fun _ _ => 0) B B' L γs)
    (K : ℕ) :
    FortHypotheses μ (shiftFiltration ℱ K) (fun k => γ (K + k)) (fun k => θ (K + k))
      (fun k => e (K + k)) (fun k => r₁ (K + k)) (fun _ _ => 0) h ϑ J U (fun k => Q (K + k))
      (fun k => D₁ (K + k)) (fun _ _ => 0) (fun i k => B i (K + k)) B' L γs := by
  have hset : {ω | Tendsto (fun q => θ (K + q) ω) atTop (𝓝 ϑ)} =
      {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} :=
    Set.ext fun ω => tendsto_shift_iff (f := fun q => θ q ω) K
  have hK : Tendsto (fun k : ℕ => K + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k K) tendsto_id
  exact
    { recursion := fun n ω => hF.recursion (K + n) ω
      root := hF.root
      measurable_field := hF.measurable_field
      smooth := hF.smooth
      gradient := hF.gradient
      hurwitz := hF.hurwitz
      adapted_increment := fun n => hF.adapted_increment (K + n)
      increment := fun n => hF.increment (K + n)
      measurable_events := fun i k => hF.measurable_events i (K + k)
      moment := by
        obtain ⟨τ, hτ, hM⟩ := hF.moment
        exact ⟨τ, hτ, fun i => (hM i).imp fun M hM k => hM (K + k)⟩
      tendsto_events := fun i ω hω =>
        hK.eventually (hF.tendsto_events i ω ((tendsto_shift_iff K).1 hω))
      tendsto_prob := by
        rw [hset]
        exact hF.tendsto_prob
      covariance := fun k w => hF.covariance (K + k) w
      covariance_split := fun k ω => hF.covariance_split (K + k) ω
      posDef := hF.posDef
      tendsto_D₁ := hF.tendsto_D₁.mono fun ω hω hθ =>
        (hω ((tendsto_shift_iff K).1 hθ)).comp hK
      tendsto_D₂ := fun i => by simp
      adapted_remainder := fun n => hF.adapted_remainder (K + n)
      remainder₁ := fun i => by
        obtain ⟨b, z, hb, hz, hz0, hrz⟩ := hF.remainder₁ i
        exact ⟨fun n => b (K + n), fun n => z (K + n),
          hb.mono fun ω ⟨M, hM⟩ => ⟨M, fun n => hM (K + n)⟩, fun n => hz (K + n),
          hz0.comp hK, fun n ω hω => hrz (K + n) ω hω⟩
      remainder₂ := fun i => ⟨fun _ _ => 0, fun _ _ => 0,
        .of_forall fun ω => ⟨0, fun n => by simp⟩, fun n => integrable_zero _ _ _, by simp,
        fun n ω _ => by simp⟩
      steps_pos := fun k => hF.steps_pos (K + k)
      steps_diverge := fun hs => hF.steps_diverge ((summable_nat_add_iff K).1
        (hs.congr fun k => congrArg γ (by omega)))
      steps_square := ((summable_nat_add_iff K).2 hF.steps_square).congr fun k =>
        congrArg (fun x => γ x ^ 2) (by omega : k + K + 1 = K + (k + 1))
      steps_ratio := hF.steps_ratio.comp hK
      gain := hF.gain }






theorem exists_forall_memLp_two_of_fortHypotheses
    (hF : FortHypotheses μ ℱ γ θ e r₁ r₂ h ϑ J U Q D₁ (fun _ _ => 0) B B' L γs) :
    ∃ K, ∀ k ≥ K, MemLp (e (k + 1)) 2 μ := by
  have hE0 : μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} ≠ 0 :=
    measure_tendsto_ne_zero_of_fortHypotheses hF
  have hw (j : m) : ∃ K, ∀ k ≥ K, Integrable (fun ω => (e (k + 1) ω) j ^ 2) μ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ m, w = EuclideanSpace.single j 1 := ⟨_, rfl⟩
    have hwe (k : ℕ) : (fun ω => ⟪w, e (k + 1) ω⟫ ^ 2) = fun ω => (e (k + 1) ω) j ^ 2 := by
      funext ω
      rw [hw, EuclideanSpace.inner_single_left]
      simp
    have h1 : ∀ᵐ ω ∂μ, ∀ k, ¬Integrable (fun ω => (e (k + 1) ω) j ^ 2) μ →
        ⟪w, Q k ω w⟫ = 0 := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : Integrable (fun ω => (e (k + 1) ω) j ^ 2) μ
      · exact .of_forall fun ω hn => absurd hk hn
      · have h2 := hF.covariance k w
        rw [hwe k, condExp_of_not_integrable hk] at h2
        filter_upwards [h2] with ω hω _
        exact hω.symm
    obtain ⟨ω, hωE, hω1, hω2⟩ := ((frequently_ae_mem_iff.2 hE0).and_eventually
      (h1.and hF.tendsto_D₁)).exists
    obtain ⟨U₀, hU₀⟩ : ∃ U₀ : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m,
        U₀ = toEuclideanCLM (n := m) (𝕜 := ℝ) U := ⟨_, rfl⟩
    have h5 : Tendsto (fun k => Q k ω) atTop (𝓝 U₀) := by
      have h4 := (hω2 hωE).const_add U₀
      rw [add_zero] at h4
      refine h4.congr fun k => ?_
      rw [hF.covariance_split k ω, add_zero, hU₀]
    have h3 : Tendsto (fun k => ⟪w, Q k ω w⟫) atTop (𝓝 ⟪w, U₀ w⟫) := by
      have hc : Continuous fun A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m => ⟪w, A w⟫ :=
        continuous_const.inner (continuous_id.clm_apply continuous_const)
      exact (hc.tendsto U₀).comp h5
    have h6 : 0 < ⟪w, U₀ w⟫ := by
      rw [hU₀, inner_toEuclideanCLM]
      have hw0 : w.ofLp ≠ 0 := fun h0 => by
        have h7 := congrFun h0 j
        rw [hw] at h7
        simp at h7
      have h8 := hF.posDef.dotProduct_mulVec_pos hw0
      rwa [star_trivial] at h8
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h3.eventually (lt_mem_nhds h6))
    obtain ⟨k, hk, hkn⟩ := hcon K
    have h9 := hK k hk
    rw [hω1 k hkn] at h9
    exact lt_irrefl _ h9
  choose Kf hKf using hw
  refine ⟨Finset.univ.sup Kf, fun k hk => ?_⟩
  have hm : AEStronglyMeasurable (e (k + 1)) μ :=
    ((hF.adapted_increment k).mono (ℱ.le _)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have e1 : (fun ω => ‖e (k + 1) ω‖ ^ 2) = fun ω => ∑ j, (e (k + 1) ω) j ^ 2 :=
    funext fun ω => EuclideanSpace.real_norm_sq_eq _
  rw [e1]
  exact integrable_finsetSum _ fun j _ =>
    hKf j k ((Finset.le_sup (f := Kf) (Finset.mem_univ j)).trans hk)

end Shift

section Fort

variable [IsProbabilityMeasure μ] {θ e r₁ : ℕ → Ω → EuclideanSpace ℝ m}
  {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ϑ : EuclideanSpace ℝ m} {J U V : Matrix m m ℝ}
  {Q D₁ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {B : ℕ → ℕ → Set Ω}
  {B' : ℕ → Set Ω} {L a : ℝ}







theorem tendsto_charFun_of_fortHypotheses_of_bounded
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0))
    (hbd : ∀ i, ∃ b, ∀ k, ∀ᵐ ω ∂μ, ω ∈ B i k → ‖e (k + 1) ω‖ ≤ b)
    (hV : V * (1 + (2 * 1 : ℝ) • Jᵀ) + (1 + (2 * 1 : ℝ) • J) * V = -((2 * 1 : ℝ) • U))
    (t : EuclideanSpace ℝ m) :
    Tendsto (fun n : ℕ => charFun ((cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}).map
      fun ω => (√((a + n)⁻¹))⁻¹ • (θ n ω - ϑ)) t) atTop
        (𝓝 (charFun (multivariateGaussian 0 V) t)) := by
  obtain ⟨K, hK⟩ := exists_forall_memLp_two_of_fortHypotheses hF
  have hγ : (fun k : ℕ => (a + ((K + k : ℕ) : ℝ))⁻¹) = fun k : ℕ => (a + K + (k : ℝ))⁻¹ := by
    funext k
    push_cast
    rw [add_assoc]
  have hF' : FortHypotheses μ (shiftFiltration ℱ K) (fun k : ℕ => (a + K + (k : ℝ))⁻¹)
      (fun k => θ (K + k)) (fun k => e (K + k)) (fun k => r₁ (K + k)) (fun _ _ => 0) h ϑ J U
      (fun k => Q (K + k)) (fun k => D₁ (K + k)) (fun _ _ => 0) (fun i k => B i (K + k)) B' L
      1 := by
    rw [← hγ]
    exact fortHypotheses_shift hF K
  have hset : {ω | Tendsto (fun q => θ (K + q) ω) atTop (𝓝 ϑ)} =
      {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} :=
    Set.ext fun ω => tendsto_shift_iff (f := fun q => θ q ω) K
  have h1 : Tendsto (fun n : ℕ => charFun
      ((cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}).map
        fun ω => (√((a + K + n)⁻¹))⁻¹ • (θ (K + n) ω - ϑ)) t) atTop
      (𝓝 (charFun (multivariateGaussian 0 V) t)) := by
    rw [← hset]
    exact tendsto_charFun_of_fortHypotheses hF' (add_nonneg ha (Nat.cast_nonneg K)) hlin
      (stronglyMeasurable_state_of_fortHypotheses hF hθ0 K)
      (fun k => hK (K + k) (Nat.le_add_right K k))
      (fun i => (hbd i).imp fun b hb k => hb (K + k)) hV t
  refine (tendsto_add_atTop_iff_nat K).1 (h1.congr fun n => ?_)
  have e1 : a + K + (n : ℝ) = a + ((n + K : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e1, Nat.add_comm K n]






theorem tendstoInDistribution_of_fortHypotheses_of_bounded
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hF : FortHypotheses μ ℱ (fun k => (a + k)⁻¹) θ e r₁ (fun _ _ => 0) h ϑ J U Q D₁
      (fun _ _ => 0) B B' L 1)
    (ha : 0 ≤ a) (hlin : ∀ x, h x = toEuclideanCLM (n := m) (𝕜 := ℝ) J (x - ϑ))
    (hθ0 : StronglyMeasurable[ℱ 0] (θ 0))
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
    exact tendsto_charFun_of_fortHypotheses_of_bounded hF ha hlin hθ0 hbd hV t

end Fort

omit [DecidableEq m] in
 
theorem tendstoInDistribution_of_isEmpty [IsEmpty m] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (EuclideanSpace ℝ m)} [IsProbabilityMeasure ν]
    (Y : ℕ → Ω → EuclideanSpace ℝ m) : TendstoInDistribution Y atTop id (fun _ => P) ν := by
  have hsub : Subsingleton (EuclideanSpace ℝ m) :=
    ⟨fun x y => by
      ext i
      exact isEmptyElim i⟩
  have hY (n : ℕ) : AEMeasurable (Y n) P := (measurable_of_subsingleton_codomain _).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hY aemeasurable_id fun t => ?_
  have ht : t = 0 := Subsingleton.elim _ _
  have h1 (n : ℕ) : charFun (P.map (Y n)) t = 1 := by
    rw [ht, charFun_zero, probReal_univ, Complex.ofReal_one]
  have h2 : charFun (ν.map id) t = 1 := by
    rw [Measure.map_id, ht, charFun_zero, probReal_univ, Complex.ofReal_one]
  simp only [h1, h2]
  exact tendsto_const_nhds

namespace Scheme

variable [IsProbabilityMeasure μ] {a : ℝ} {S : Scheme μ ℱ (EuclideanSpace ℝ m) a}
  {A Γ V : Matrix m m ℝ}



theorem tendstoInDistribution_state_fort
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γ.PosDef)
    (hθ : ∀ᵐ ω ∂μ, Tendsto (fun k => S.state k ω) atTop (𝓝 0))
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => √(n : ℝ) • S.state n ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 V) := by
  cases isEmpty_or_nonempty m
  · exact tendstoInDistribution_of_isEmpty _
  · exact tendstoInDistribution_state_of_fort C ha hs hlim hΓ hθ hV

end Scheme

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} {U : Matrix E m ℝ}




theorem tendstoInDistribution_sampling_fort (S : PersistentSmoother E) (ha : 0 < a)
    (q₀ p : openSimplex E) (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    {V : Matrix m m ℝ}
    (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
        V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V) := by
  cases isEmpty_or_nonempty m
  · exact tendstoInDistribution_of_isEmpty _
  · exact tendstoInDistribution_sampling_of_fort S ha q₀ p hcont hU hP hA hV hq

end CovarianceLoss.ExternalLimit
