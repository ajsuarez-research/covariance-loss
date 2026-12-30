import CovarianceLoss.DistributionLimit.LevelPath















namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal Topology unitInterval

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}

theorem IsPathFunctional.measurable_bridge {T : Type*} {H : (T → ℝ) → ℝ} (hH : IsPathFunctional H)
    (hβ : IsBridge β P) (c : ℝ) (F : T → I) : Measurable fun ω => H fun t => c * β (F t) ω :=
  hH.measurable.comp (Measurable.of_eval fun t => (hβ.measurable (F t)).const_mul c)



theorem exists_bridge_modulus (hβ : IsBridge β P) (ω : Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u v : I) (c : ℝ), |c - 1| ≤ δ → |(u : ℝ) - v| ≤ δ →
      |c * β u ω - β v ω| ≤ ε := by
  have hcont := hβ.continuous ω
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |β t ω| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun t => hC t (mem_univ t)⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hcont) (ε / 2) (by positivity)
  refine ⟨min (δ / 2) (ε / (2 * (C + 1))), by positivity, fun u v c hc huv => ?_⟩
  have h2 : |β u ω - β v ω| ≤ ε / 2 := by
    have h3 : dist u v < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      linarith [min_le_left (δ / 2) (ε / (2 * (C + 1)))]
    exact (Real.dist_eq _ _ ▸ (h1 h3)).le
  have h4 : |(c - 1) * β u ω| ≤ ε / 2 := by
    rw [abs_mul]
    calc |c - 1| * |β u ω| ≤ ε / (2 * (C + 1)) * C := by
          gcongr
          · exact hc.trans (min_le_right _ _)
          · exact hC _
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc |c * β u ω - β v ω| = |(c - 1) * β u ω + (β u ω - β v ω)| := by ring_nf
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add h4 h2)
    _ = ε := add_halves ε



theorem tendsto_bridge_level (hβ : IsBridge β P) {T : ℕ → Type u} {F G : ∀ n, T n → I}
    {H : ∀ n, (T n → ℝ) → ℝ} (hH : ∀ n, IsPathFunctional (H n)) {c d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hc : ∀ n, |c n - 1| ≤ d n)
    (hFG : ∀ n t, |(F n t : ℝ) - G n t| ≤ d n) (ω : Ω) :
    Tendsto (fun n => H n (fun t => c n * β (F n t) ω) - H n fun t => β (G n t) ω) atTop
      (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := exists_bridge_modulus hβ ω (half_pos hε)
  filter_upwards [hd.eventually_le_const hδ] with n hn
  rw [Real.dist_eq, sub_zero]
  exact ((hH n).lipschitz _ _ (ε / 2) fun t => h1 _ _ _ ((hc n).trans hn)
    ((hFG n t).trans hn)).trans_lt (half_lt_self hε)





theorem bridge_level_continuity (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : Type u} (F G : T → I) (H : (T → ℝ) → ℝ), IsPathFunctional H →
      ∀ c : ℝ, |c - 1| ≤ δ → (∀ t, |(F t : ℝ) - G t| ≤ δ) →
        |∫ ω, H (fun t => c * β (F t) ω) ∂P - ∫ ω, H (fun t => β (G t) ω) ∂P| ≤ ε := by
  have := hβ.isProbabilityMeasure
  by_contra hcon
  push Not at hcon
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose T F G H hH c hc hFG hlt using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (hpos n)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpt := tendsto_bridge_level hβ hH h0 hc hFG
  have hm1 (n : ℕ) : Measurable fun ω => H n fun t => c n * β (F n t) ω :=
    (hH n).measurable_bridge hβ _ _
  have hm2 (n : ℕ) : Measurable fun ω => H n fun t => β (G n t) ω := by
    simpa only [one_mul] using (hH n).measurable_bridge hβ 1 (G n)
  have hi1 (n : ℕ) : Integrable (fun ω => H n fun t => c n * β (F n t) ω) P :=
    Integrable.of_bound (hm1 n).aestronglyMeasurable 1 (ae_of_all _ fun ω => (hH n).abs_le _)
  have hi2 (n : ℕ) : Integrable (fun ω => H n fun t => β (G n t) ω) P :=
    Integrable.of_bound (hm2 n).aestronglyMeasurable 1 (ae_of_all _ fun ω => (hH n).abs_le _)
  have hlim : Tendsto (fun n => ∫ ω, (H n (fun t => c n * β (F n t) ω) -
      H n fun t => β (G n t) ω) ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (2 : ℝ))
      (fun n => ((hm1 n).sub (hm2 n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ hpt)
    · simpa using h1
    · rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add ((hH n).abs_le _) ((hH n).abs_le _)).trans_eq
        one_add_one_eq_two)
  have habs := hlim.abs
  rw [abs_zero] at habs
  obtain ⟨n, hn⟩ := (habs.eventually_lt_const hε).exists
  rw [integral_sub (hi1 n) (hi2 n)] at hn
  exact absurd hn (not_lt.2 (hlt n).le)







theorem levelPath_limit_of_close (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ δ : ℝ, 0 < s₀ ∧ 0 < δ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type u} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ),
        Measurable f → ∀ F : ℝ → I, (∀ t, |q.real {x | f x ≤ t} - F t| ≤ δ) →
        ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 1 - δ ≤ c → ∀ d : ℝ → ℝ, (∀ t, |d t| ≤ δ) →
        ∀ H : (ℝ → ℝ) → ℝ, IsPathFunctional H →
          |∫ M, H (fun t => c * levelPath s q f M t + d t) ∂(stickLaw s hs q) -
            ∫ ω, H (fun t => β (F t) ω) ∂P| ≤ ε := by
  obtain ⟨s₀, hs₀, h1⟩ := levelPath_limit.{u, v} hβ (by positivity : 0 < ε / 3)
  obtain ⟨δ, hδ, h2⟩ := bridge_level_continuity.{0, v} hβ (by positivity : 0 < ε / 3)
  refine ⟨s₀, min δ (ε / 3), hs₀, lt_min hδ (by positivity),
    fun s hs hss E _ q _ f hf F hF c hc0 hc1 hcδ d hd H hH => ?_⟩
  have hH1 := hH.comp_mul hc0 hc1
  have h3 := h1 s hs hss q f hf _ hH1
  have h4 := h2 (featureLevel q f) F H hH c
    (abs_le.2 ⟨by linarith [min_le_left δ (ε / 3)], by linarith⟩)
    fun t => (hF t).trans (min_le_left _ _)
  have hm : Measurable fun M : ProbabilityMeasure E => H fun t => c * levelPath s q f M t :=
    hH1.measurable.comp (measurable_levelPath hf s q)
  have hm' : Measurable fun M : ProbabilityMeasure E => H fun t => c * levelPath s q f M t + d t :=
    ((hH.comp_add d).comp_mul hc0 hc1).measurable.comp (measurable_levelPath hf s q)
  have h5 : |∫ M, H (fun t => c * levelPath s q f M t + d t) ∂(stickLaw s hs q) -
      ∫ M, H (fun t => c * levelPath s q f M t) ∂(stickLaw s hs q)| ≤ ε / 3 := by
    have hi {G : ProbabilityMeasure E → ℝ} (hG : Measurable G) (hb : ∀ M, |G M| ≤ 1) :
        Integrable G (stickLaw s hs q) :=
      Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ hb)
    rw [← integral_sub (hi hm' fun _ => hH.abs_le _) (hi hm fun _ => hH.abs_le _)]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ M, |H (fun t => c * levelPath s q f M t + d t) - H fun t => c * levelPath s q f M t|
          ∂(stickLaw s hs q) ≤ ∫ _, ε / 3 ∂(stickLaw s hs q) := by
          refine integral_mono ((hi hm' fun _ => hH.abs_le _).sub
            (hi hm fun _ => hH.abs_le _)).abs (integrable_const _) fun M => ?_
          refine hH.lipschitz _ _ _ fun t => ?_
          rw [add_sub_cancel_left]
          exact (hd t).trans (min_le_right _ _)
      _ = ε / 3 := by simp
  calc _ ≤ |∫ M, H (fun t => c * levelPath s q f M t + d t) ∂(stickLaw s hs q) -
          ∫ M, H (fun t => c * levelPath s q f M t) ∂(stickLaw s hs q)| +
        (|∫ M, H (fun t => c * levelPath s q f M t) ∂(stickLaw s hs q) -
          ∫ ω, H (fun t => c * β (featureLevel q f t) ω) ∂P| +
        |∫ ω, H (fun t => c * β (featureLevel q f t) ω) ∂P - ∫ ω, H (fun t => β (F t) ω) ∂P|) :=
        (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add h5 (add_le_add h3 h4)
    _ = ε := by ring

end CovarianceLoss.DistributionLimit
