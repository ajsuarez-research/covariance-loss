import CovarianceLoss.BergerCorollary.PastNoise























namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling SpectralCollapse
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω H ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {β δ γ θ τ : ℝ} {U V T : ℕ → Ω → H}
  {D : ℕ → Ω → H →L[ℝ] H} {Γ S : H →L[ℝ] H} {T₀ : Ω → H}

 
noncomputable def perturbation (T : ℕ → Ω → H) (T₀ : Ω → H) (k : ℕ) (ω : Ω) : H :=
  (k : ℝ) ^ (-(1 / 2) : ℝ) • (T k ω - T₀ ω)

 
theorem tendsto_drift (hU : BergerModel μ β δ γ U V T D Γ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 Γ) := by
  filter_upwards [hU.drift] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ hω)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hn) hU.delta_nonneg)

 
theorem shifted_recursion (hU : BergerModel μ β δ γ U V T D Γ) {z : Ω → H}
    (hz : ∀ ω, Γ (z ω) - (β / 2) • z ω = T₀ ω) (n : ℕ) (ω : Ω) :
    U (n + 1 + 1) ω = U (n + 1) ω - ((n : ℝ) + 1)⁻¹ • D (n + 1) ω (U (n + 1) ω) +
      ((n : ℝ) + 1) ^ (-(1 / 2 + β / 2)) • (V (n + 1) ω + perturbation T T₀ (n + 1) ω) +
        ((n : ℝ) + 1) ^ (-1 - β / 2) • (Γ (z ω) - (β / 2) • z ω) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((n : ℝ) + 1) ^ (-(1 / 2 + β / 2)) * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) =
      ((n : ℝ) + 1) ^ (-1 - β / 2) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  rw [hU.recursion (n + 1) (by omega) ω, hz, perturbation, smul_add, smul_smul]
  push_cast
  rw [h1, show -(1 + β) / 2 = -(1 / 2 + β / 2) by ring, smul_sub]
  abel

 
theorem norm_state_sub_lt [CompleteSpace H] {a h α K M ε ε₁ : ℝ} {v t : ℕ → H} {u z : H} {n : ℕ}
    (hn : 0 < n) (h0 : 0 ≤ h) (hα : α ≤ 0)
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow (Γ - (1 / 2 + h) • 1) s‖ ≤ s ^ α) (hαθ : 0 < α + θ)
    (hθ1 : θ ≤ 1 / 2) (haθ : 1 / 2 - θ < a) (ha1 : a ≤ 1) (hM : 0 ≤ M) (hM1 : M ≤ 1)
    (hS : ∀ m : ℕ, 1 ≤ m → m ≤ n → ‖∑ k ∈ range m, t (k + 1)‖ ≤ M * (√n * ((m : ℝ) / n) ^ θ))
    (hK : ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) *
      (1 + 2 ^ h * ‖powerSum (Γ - (1 / 2 + h) • 1) v k‖) < K)
    (hr : (n : ℝ) ^ h * ‖u - frozenSum Γ (1 / 2 + h) (fun k => v k + t k) n - (n : ℝ) ^ (-h) • z‖ <
      ε₁ * (1 + pastAverage a h (frozenSum Γ (1 / 2 + h) fun k => v k + t k) n))
    (hMε : (1 + ‖Γ - (1 / 2 + h) • 1‖ / (α + θ)) * M ≤ ε / 4) (hε₁ : 0 ≤ ε₁)
    (hKε : ε₁ * (1 + K + 2 ^ h * (2 * (1 + ‖Γ - (1 / 2 + h) • 1‖ / (α + θ))) /
      (a - (1 / 2 - θ))) ≤ ε / 4) (hε : 0 < ε) :
    ‖(n : ℝ) ^ h • u - z - powerSum (Γ - (1 / 2 + h) • 1) v n‖ < ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have haθ' : 0 < a - (1 / 2 - θ) := by linarith
  have h1 := pastAverage_le (v := v) h0 hα hΛ hαθ hθ1 haθ ha1 hM hS
  have h2 := norm_powerSum_le hα hΛ hαθ (by linarith) hM hS hn le_rfl
  rw [div_self hn'.ne', Real.one_rpow, mul_one] at h2
  have h3 := rpow_smul_frozenSum Γ h (fun k => v k + t k) hn
  rw [powerSum_add] at h3
  generalize Γ - (1 / 2 + h) • (1 : H →L[ℝ] H) = Λ at *
  generalize frozenSum Γ (1 / 2 + h) (fun k => v k + t k) = q at *
  have h4 : 0 ≤ 1 + ‖Λ‖ / (α + θ) := by positivity
  have h5 : 2 ^ h * (2 * ((1 + ‖Λ‖ / (α + θ)) * M)) / (a - (1 / 2 - θ)) ≤
      2 ^ h * (2 * (1 + ‖Λ‖ / (α + θ))) / (a - (1 / 2 - θ)) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)) haθ'.le
    exact mul_le_of_le_one_right h4 hM1
  have h6 := mul_le_mul_of_nonneg_left (show 1 + pastAverage a h q n ≤ 1 + K +
    2 ^ h * (2 * (1 + ‖Λ‖ / (α + θ))) / (a - (1 / 2 - θ)) by linarith) hε₁
  have h7 : (n : ℝ) ^ h * (n : ℝ) ^ (-h) = 1 := by
    rw [← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero]
  have h8 : (n : ℝ) ^ h • u - z - powerSum Λ v n =
      (n : ℝ) ^ h • (u - q n - (n : ℝ) ^ (-h) • z) + powerSum Λ t n := by
    rw [smul_sub, smul_sub, h3, smul_smul, h7, one_smul]
    abel
  rw [h8]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)]
  linarith

omit [InnerProductSpace ℝ H] in
theorem measurable_pastAverage {q : Ω → ℕ → H} (hq : ∀ n, StronglyMeasurable fun ω => q ω n)
    (a h : ℝ) (n : ℕ) : Measurable fun ω => pastAverage a h (q ω) n := by
  unfold pastAverage
  exact (Finset.measurable_fun_sum _ fun k _ =>
    (((hq k).norm.measurable.const_mul _).const_add _).const_mul _).const_mul _

variable [IsProbabilityMeasure μ] [CompleteSpace H]

 
theorem tendstoInMeasure_error_ratio (hU : BergerModel μ β δ γ U V T D Γ)
    (hV : ∀ n, StronglyMeasurable (V (n + 1))) (hT : ∀ n, StronglyMeasurable (T (n + 1)))
    (hT₀ : StronglyMeasurable T₀) {R : H →L[ℝ] H} (hR : ∀ v, Γ (R v) - (β / 2) • R v = v) {a : ℝ}
    (ha0 : 0 < a) (haγ : a + β / 2 < γ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ) ^ (β / 2) * ‖U (n + 1) ω -
      frozenSum Γ (1 / 2 + β / 2) (fun k => V k ω + perturbation T T₀ k ω) n -
        (n : ℝ) ^ (-(β / 2)) • R (T₀ ω)‖ / (1 + pastAverage a (β / 2)
          (frozenSum Γ (1 / 2 + β / 2) fun k => V k ω + perturbation T T₀ k ω) n)) atTop
      fun _ => 0 := by
  have hΓ (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) : ‖algPow Γ s‖ ≤ s ^ γ :=
    norm_algPow_le_rpow hU.semigroup hs
  have h0 : 0 ≤ β / 2 := by linarith [hU.beta_nonneg]
  have hrec := fun n ω => shifted_recursion (z := fun ω => R (T₀ ω)) hU (fun ω => hR _) n ω
  have hqm (n : ℕ) : StronglyMeasurable fun ω =>
      frozenSum Γ (1 / 2 + β / 2) (fun k => V k ω + perturbation T T₀ k ω) n :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.continuous _).comp_stronglyMeasurable
        ((hV k).add (((hT k).sub hT₀).const_smul _))).const_smul _
  have hp0 (n : ℕ) (ω : Ω) := pastAverage_nonneg a (β / 2)
    (frozenSum Γ (1 / 2 + β / 2) fun k => V k ω + perturbation T T₀ k ω) n
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · refine Measurable.aestronglyMeasurable (Measurable.div ?_ ?_)
    · exact (((hU.measurable_state (n + 1)).sub (hqm n)).sub
        ((R.continuous.comp_stronglyMeasurable hT₀).const_smul _)).norm.measurable.const_mul _
    · exact (measurable_pastAverage hqm a (β / 2) n).const_add 1
  · filter_upwards [tendsto_drift hU] with ω hω
    have h1 (ε : ℝ) (hε : 0 < ε) := eventually_norm_error_le (D := fun n => D n ω)
      (u := fun n => U (n + 1) ω) (ξ := fun k => V k ω + perturbation T T₀ k ω) (z := R (T₀ ω))
        hω hΓ h0 ha0 haγ (fun n => hrec n ω) hε
    refine tendsto_order.2 ⟨fun b hb => .of_forall fun n => hb.trans_le ?_, fun b hb => ?_⟩
    · exact div_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (by linarith [hp0 n ω])
    · filter_upwards [h1 (b / 2) (half_pos hb)] with n hn
      exact ((div_le_iff₀ (by linarith [hp0 n ω])).2 hn).trans_lt (half_lt_self hb)





theorem tendstoInMeasure_state_sub (hU : BergerModel μ β δ γ U V T D Γ)
    (hV : LocalDifferences μ ℱ V) (hB : BoundedAverages μ ℱ V)
    (hT : ∀ n, StronglyMeasurable (T (n + 1))) (hT₀ : StronglyMeasurable T₀)
    (hθ : θ ∈ Set.Ioo (max 0 ((1 + β) / 2 - γ)) (1 / 2))
    (hs : SmallPartialSums μ θ (perturbation T T₀)) :
    TendstoInMeasure μ ((fun (n : ℕ) ω => (n : ℝ) ^ (β / 2) • U (n + 1) ω -
      Ring.inverse (Γ - (β / 2) • 1) (T₀ ω)) - weightedSum (Γ - ((1 + β) / 2) • 1) V) atTop 0 := by
  have hθ0 : 0 < θ := (le_max_left _ _).trans_lt hθ.1
  have hθγ : (1 + β) / 2 - γ < θ := (le_max_right _ _).trans_lt hθ.1
  have hθ1 := hθ.2
  have h0 : 0 ≤ β / 2 := by linarith [hU.beta_nonneg]
  have hhγ : β / 2 < γ := by linarith [hU.rate]
  have hR (v : H) : Γ (Ring.inverse (Γ - (β / 2) • 1) v) -
      (β / 2) • Ring.inverse (Γ - (β / 2) • 1) v = v :=
    congrArg (fun A : H →L[ℝ] H => A v)
      (Ring.mul_inverse_cancel _ (isUnit_sub_smul_one hU.semigroup hhγ))
  have hΓ (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) : ‖algPow Γ s‖ ≤ s ^ γ :=
    norm_algPow_le_rpow hU.semigroup hs
  obtain ⟨κ, hκ, hκ2, hαθ⟩ : ∃ κ : ℝ, κ ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ 2 * κ ≤ γ - β / 2 ∧
      0 < 2 * κ - 1 / 2 + θ := by
    rcases le_total (1 / 4) ((γ - β / 2) / 2) with h1 | h1
    · exact ⟨1 / 4, ⟨by norm_num, le_rfl⟩, by linarith, by linarith⟩
    · exact ⟨(γ - β / 2) / 2, ⟨by linarith, h1⟩, by linarith, by linarith⟩
  have hΛ (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
      ‖algPow (Γ - (1 / 2 + β / 2) • 1) s‖ ≤ s ^ (2 * κ - 1 / 2) :=
    (norm_algPow_shift_le hΓ _ hs).trans
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith))
  obtain ⟨a, haθ, ha'⟩ := exists_between
    (show 1 / 2 - θ < min 1 (γ - β / 2) from lt_min (by linarith) (by linarith))
  have ha1 : a ≤ 1 := ha'.le.trans (min_le_left _ _)
  have haγ : a + β / 2 < γ := by linarith [ha'.trans_le (min_le_right _ _)]
  have ha0 : 0 < a := by linarith
  have hr := tendstoInMeasure_iff_measureReal_norm.1
    (tendstoInMeasure_error_ratio hU hV.stronglyMeasurable hT hT₀ hR ha0 haγ)
  rw [show (1 + β) / 2 = 1 / 2 + β / 2 by ring, tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun n => hb.trans_le measureReal_nonneg,
    fun η hη => ?_⟩
  have hη5 : 0 < η / 5 := by positivity
  obtain ⟨c, hc, hcη⟩ := hB.exists_level hη5
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ (1 + 2 ^ (β / 2) * √(c / (4 * κ))) / a / K ≤ η / 5 := by
    refine ⟨(1 + 2 ^ (β / 2) * √(c / (4 * κ))) / a / (η / 5), by positivity, le_of_eq ?_⟩
    rw [div_div_cancel₀ (by positivity)]
  have hKt : 0 < 1 + ‖Γ - (1 / 2 + β / 2) • 1‖ / (2 * κ - 1 / 2 + θ) := by positivity
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : ℝ, 0 < M ∧ M ≤ 1 ∧
      (1 + ‖Γ - (1 / 2 + β / 2) • 1‖ / (2 * κ - 1 / 2 + θ)) * M ≤ ε / 4 := by
    refine ⟨min 1 (ε / 4 / (1 + ‖Γ - (1 / 2 + β / 2) • 1‖ / (2 * κ - 1 / 2 + θ))),
      lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hKt.le).trans
      (mul_div_cancel₀ _ hKt.ne').le
  have haθ' : 0 < a - (1 / 2 - θ) := by linarith
  obtain ⟨ε₁, hε₁, hKε⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ * (1 + K + 2 ^ (β / 2) *
      (2 * (1 + ‖Γ - (1 / 2 + β / 2) • 1‖ / (2 * κ - 1 / 2 + θ))) / (a - (1 / 2 - θ))) ≤ ε / 4 :=
    ⟨_, div_pos (by positivity : 0 < ε / 4) (by positivity),
      (div_mul_cancel₀ (ε / 4) (by positivity)).le⟩
  filter_upwards [(hs M hM0).eventually_le_const (ENNReal.ofReal_pos.2 hη5),
    (hr ε₁ hε₁).eventually_le_const hη5, eventually_gt_atTop 0] with n h3 h4 hn
  have h5 := hV.measureReal_pastNoise_ge_le hc hκ hΛ ha0 ha1 (β / 2) n hK0
  have h6 := ENNReal.toReal_le_of_le_ofReal hη5.le h3
  refine (measureReal_mono (s₂ := {ω | K ≤ ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n,
    ((k : ℝ) + 1) ^ (a - 1) * (1 + 2 ^ (β / 2) *
      ‖powerSum (Γ - (1 / 2 + β / 2) • 1) (fun j => V j ω) k‖)} ∪
      {ω | ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        M ≤ (√n)⁻¹ * (((n : ℝ) / m) ^ θ * ‖∑ k ∈ range m, perturbation T T₀ (k + 1) ω‖)} ∪
      {ω | ε₁ ≤ ‖(n : ℝ) ^ (β / 2) * ‖U (n + 1) ω -
        frozenSum Γ (1 / 2 + β / 2) (fun k => V k ω + perturbation T T₀ k ω) n -
          (n : ℝ) ^ (-(β / 2)) • Ring.inverse (Γ - (β / 2) • 1) (T₀ ω)‖ /
            (1 + pastAverage a (β / 2) (frozenSum Γ (1 / 2 + β / 2)
              fun k => V k ω + perturbation T T₀ k ω) n) - 0‖}) ?_ (measure_ne_top _ _)).trans_lt ?_
  · intro ω hω
    by_contra hcon
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcon
    obtain ⟨⟨h7, h8⟩, h9⟩ := hcon
    have hp := pastAverage_nonneg a (β / 2)
      (frozenSum Γ (1 / 2 + β / 2) fun k => V k ω + perturbation T T₀ k ω) n
    rw [Set.mem_ofPred_eq] at h7 h8 h9
    rw [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
    have hS (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :=
      norm_sum_le_of_lt (t := fun k => perturbation T T₀ k ω) h8 hm hmn
    have h10 := not_le.1 h9
    rw [sub_zero, Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)),
      div_lt_iff₀ (by linarith)] at h10
    refine absurd hω (not_le.2 ?_)
    exact norm_state_sub_lt (v := fun k => V k ω) (t := fun k => perturbation T T₀ k ω) hn h0
      (by linarith [hκ.2]) hΛ hαθ hθ1.le haθ ha1 hM0.le hM1 hS (not_le.1 h7) h10 hM2 hε₁.le hKε hε
  · refine ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      le_rfl)).trans_lt ?_
    simp only [Measure.real] at h4 h5 h6 hcη ⊢
    linarith

section Limit

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {W : ℝ → Ω' → H} [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]









theorem tendstoInDistribution_state (hU : BergerModel μ β δ γ U V T D Γ)
    (hV : NoiseArray μ ℱ V S τ) (hB : BoundedAverages μ ℱ V)
    (hT : ∀ n, StronglyMeasurable (T (n + 1))) (hT₀ : StronglyMeasurable T₀)
    (hθ : θ ∈ Set.Ioo (max 0 ((1 + β) / 2 - γ)) (1 / 2))
    (hs : SmallPartialSums μ θ (perturbation T T₀)) (hW : BrownianMoments P S W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) (b : HilbertBasis ι ℝ H)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ (β / 2) • U (n + 1) ω -
        Ring.inverse (Γ - (β / 2) • 1) (T₀ ω)) atTop
      (bergerFunctional (Γ - ((1 + β) / 2) • 1) W) (fun _ => μ) P := by
  have h1 := tendstoInMeasure_state_sub hU hV.toLocalDifferences hB hT hT₀ hθ hs
  have hγ := hU.rate
  have hΓ (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) : ‖algPow Γ s‖ ≤ s ^ γ :=
    norm_algPow_le_rpow hU.semigroup hs
  obtain ⟨κ, hκ, hκ2⟩ : ∃ κ : ℝ, κ ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ 2 * κ ≤ γ - β / 2 := by
    rcases le_total (1 / 4) ((γ - β / 2) / 2) with h1 | h1
    · exact ⟨1 / 4, ⟨by norm_num, le_rfl⟩, by linarith⟩
    · exact ⟨(γ - β / 2) / 2, ⟨by linarith, h1⟩, by linarith⟩
  have h2 := hV.tendstoInDistribution_weightedSum (Λ := Γ - ((1 + β) / 2) • 1) hB hW hG b hτ hκ
    fun s hs => (norm_algPow_shift_le hΓ _ hs).trans
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 h1 fun n => ?_
  exact (((hU.measurable_state (n + 1)).const_smul _).sub
    ((ContinuousLinearMap.continuous _).comp_stronglyMeasurable hT₀)).measurable.aemeasurable

 
theorem tendstoInDistribution_state_zero (hU : BergerModel μ β δ γ U V (fun _ _ => 0) D Γ)
    (hV : NoiseArray μ ℱ V S τ) (hB : BoundedAverages μ ℱ V) (hW : BrownianMoments P S W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) (b : HilbertBasis ι ℝ H)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ (β / 2) • U (n + 1) ω) atTop
      (bergerFunctional (Γ - ((1 + β) / 2) • 1) W) (fun _ => μ) P := by
  have h0 := hU.beta_nonneg
  have hγ := hU.rate
  obtain ⟨θ, h1, h2⟩ := exists_between
    (show max 0 ((1 + β) / 2 - γ) < 1 / 2 from max_lt (by norm_num) (by linarith))
  have hs : SmallPartialSums μ θ (perturbation (fun _ _ => 0) fun _ : Ω => (0 : H)) := by
    have h := smallPartialSums_zero (H := H) μ θ
    have e : perturbation (fun _ _ => (0 : H)) (fun _ : Ω => (0 : H)) = fun _ _ => 0 := by
      funext k ω
      rw [perturbation, sub_zero, smul_zero]
    rwa [e]
  have h := tendstoInDistribution_state hU hV hB (fun n => stronglyMeasurable_const)
    stronglyMeasurable_const ⟨h1, h2⟩ hs hW hG b hτ
  simpa only [map_zero, sub_zero] using h

end Limit

end CovarianceLoss.BergerCorollary
