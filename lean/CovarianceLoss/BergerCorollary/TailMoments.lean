import CovarianceLoss.BergerCorollary.RowTerms












namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling
open scoped Topology ENNReal RealInnerProductSpace

section Projection

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H}

 
noncomputable def proj (b : ι → H) (F : Finset ι) : H →L[ℝ] H :=
  ∑ i ∈ F, (innerSL ℝ (b i)).smulRight (b i)

theorem proj_apply (b : ι → H) (F : Finset ι) (v : H) :
    proj b F v = ∑ i ∈ F, ⟪b i, v⟫ • b i := by
  simp [proj]

theorem norm_sub_proj_sq (hb : Orthonormal ℝ b) (F : Finset ι) (v : H) :
    ‖v - proj b F v‖ ^ 2 = ‖v‖ ^ 2 - ∑ i ∈ F, ⟪v, b i⟫ ^ 2 := by
  have h1 : ⟪v, proj b F v⟫ = ∑ i ∈ F, ⟪v, b i⟫ ^ 2 := by
    rw [proj_apply, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm v (b i), sq]
  have h2 : ‖proj b F v‖ ^ 2 = ∑ i ∈ F, ⟪v, b i⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, proj_apply, hb.inner_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [conj_trivial]
    rw [real_inner_comm v (b i), sq]
  rw [norm_sub_sq_real, h1, h2]
  ring

theorem sum_inner_sq_le (hb : Orthonormal ℝ b) (F : Finset ι) (v : H) :
    ∑ i ∈ F, ⟪v, b i⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := norm_sub_proj_sq hb F v
  have h1 := sq_nonneg ‖v - proj b F v‖
  linarith

end Projection

section Tail

variable {Ω H ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H} {S : H →L[ℝ] H} {τ : ℝ}
  {b : ι → H}

 
noncomputable def tailTrace (S : H →L[ℝ] H) (τ : ℝ) (b : ι → H) (F : Finset ι) : ℝ :=
  τ - ∑ i ∈ F, ⟪S (b i), b i⟫

 
theorem integral_norm_sub_proj_cutNoise_sq [IsFiniteMeasure μ] (hb : Orthonormal ℝ b)
    (h : LocalDifferences μ ℱ V) (F : Finset ι) (g : ℕ → ℝ) (k : ℕ) :
    ∫ ω, ‖cutNoise μ ℱ V g k ω - proj b F (cutNoise μ ℱ V g k ω)‖ ^ 2 ∂μ =
      ∫ ω, (levelSet (condSq μ ℱ V) g k).indicator
        (fun ω => condSq μ ℱ V k ω - ∑ i ∈ F, condInner μ ℱ V (b i) k ω) ω ∂μ := by
  have hm (z : H) : AEStronglyMeasurable (fun ω => ⟪V (k + 1) ω, z⟫ ^ 2) μ :=
    (((h.stronglyMeasurable k).inner stronglyMeasurable_const).pow 2).aestronglyMeasurable
  have h1 (i : ι) := h.integral_cut (i := k) (sq_nonneg ‖b i‖) (hm (b i))
    (fun ω => sq_nonneg _) (fun ω => inner_sq_le _ _) g
  have i1 (i : ι) := h.integrable_cut (i := k) (sq_nonneg ‖b i‖) (hm (b i))
    (fun ω => sq_nonneg _) (fun ω => inner_sq_le _ _) g
  have i2 (i : ι) : Integrable ((levelSet (condSq μ ℱ V) g k).indicator
      (condInner μ ℱ V (b i) k)) μ :=
    (integrable_condExp (m := ℱ k)).congr (h.condExp_cut (i := k) (sq_nonneg ‖b i‖) (hm (b i))
      (fun ω => sq_nonneg _) (fun ω => inner_sq_le _ _) g)
  have i3 := (h.memLp_cutNoise g k).integrable_norm_pow two_ne_zero
  have e1 (ω : Ω) : ‖cutNoise μ ℱ V g k ω - proj b F (cutNoise μ ℱ V g k ω)‖ ^ 2 =
      ‖cutNoise μ ℱ V g k ω‖ ^ 2 - ∑ i ∈ F, (levelSet (condSq μ ℱ V) g k).indicator
        (fun ω => ⟪V (k + 1) ω, b i⟫ ^ 2) ω := by
    rw [norm_sub_proj_sq hb]
    simp only [inner_cutNoise_sq]
  have e2 (ω : Ω) : (levelSet (condSq μ ℱ V) g k).indicator
      (fun ω => condSq μ ℱ V k ω - ∑ i ∈ F, condInner μ ℱ V (b i) k ω) ω =
        (levelSet (condSq μ ℱ V) g k).indicator (condSq μ ℱ V k) ω -
          ∑ i ∈ F, (levelSet (condSq μ ℱ V) g k).indicator (condInner μ ℱ V (b i) k) ω := by
    by_cases hω : ω ∈ levelSet (condSq μ ℱ V) g k <;> simp [hω]
  simp only [e1, e2]
  rw [integral_sub i3 (integrable_finsetSum _ fun i _ => i1 i),
    integral_sub (h.integrable_indicator_condSq g k) (integrable_finsetSum _ fun i _ => i2 i),
    integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    h.integral_norm_cutNoise_sq]
  congr 1
  exact sum_congr rfl fun i _ => h1 i

 
theorem sum_condInner_le (hb : Orthonormal ℝ b) (h : LocalDifferences μ ℱ V) (F : Finset ι)
    (k : ℕ) : ∀ᵐ ω ∂μ, ∑ i ∈ F, condInner μ ℱ V (b i) k ω ≤ condSq μ ℱ V k ω := by
  have h0 (i : ι) : AEMeasurable (fun ω => ENNReal.ofReal (⟪V (k + 1) ω, b i⟫ ^ 2)) μ :=
    (((h.adapted k).mono (ℱ.le _)).inner stronglyMeasurable_const).measurable.pow_const 2
      |>.ennreal_ofReal.aemeasurable
  have h1 := condLExp_finsetSum (P := μ) (ℱ k) F h0
  have h2 : (∑ i ∈ F, fun ω => ENNReal.ofReal (⟪V (k + 1) ω, b i⟫ ^ 2)) ≤
      fun ω => ENNReal.ofReal (‖V (k + 1) ω‖ ^ 2) := fun ω => by
    rw [Finset.sum_apply, ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal (sum_inner_sq_le hb F _)
  have h3 : ∀ᵐ ω ∂μ, ∀ i ∈ F, μ⁻[fun ω => ENNReal.ofReal (⟪V (k + 1) ω, b i⟫ ^ 2) | ℱ k] ω ≠ ∞ :=
    (ae_ball_iff F.countable_toSet).2 fun i _ =>
      (h.condMean_le (sq_nonneg ‖b i‖) fun ω => inner_sq_le _ _).1
  filter_upwards [h1, condLExp_mono (P := μ) (mΩ := ℱ k) (ae_of_all μ h2), h.finite k, h3]
    with ω h4 h5 h6 h7
  rw [h4, Finset.sum_apply] at h5
  have h8 := ENNReal.toReal_mono h6 h5
  rwa [ENNReal.toReal_sum h7] at h8

 
theorem NoiseArray.eventually_sum_tail_le [IsProbabilityMeasure μ] (hb : Orthonormal ℝ b)
    (h : NoiseArray μ ℱ V S τ) (F : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    {g : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ n, ∀ j < n, g n j ≤ c * n) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ k ∈ range n,
      ∫ ω, ‖cutNoise μ ℱ V (g n) k ω - proj b F (cutNoise μ ℱ V (g n) k ω)‖ ^ 2 ∂μ ≤
        max (tailTrace S τ b F) 0 + δ := by
  set θ := max (tailTrace S τ b F) 0 with hθ
  set Y : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ k ∈ range n,
    (levelSet (condSq μ ℱ V) (g n) k).indicator
      (fun ω => condSq μ ℱ V k ω - ∑ i ∈ F, condInner μ ℱ V (b i) k ω) ω with hY
  have hpos : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ condSq μ ℱ V k ω - ∑ i ∈ F, condInner μ ℱ V (b i) k ω :=
    ae_all_iff.2 fun k => (sum_condInner_le hb h.toLocalDifferences F k).mono
      fun ω hω => sub_nonneg.2 hω
  have hYm (n : ℕ) : StronglyMeasurable (Y n) := by
    refine (Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_).const_mul _
    exact (((stronglyMeasurable_condSq k).sub (Finset.stronglyMeasurable_fun_sum _
      fun i _ => stronglyMeasurable_condMean _)).indicator
        (measurableSet_level (g n) k)).mono (ℱ.le k)
  have hY0 : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Y n ω := by
    filter_upwards [hpos] with ω hω n
    refine mul_nonneg (by positivity) (sum_nonneg fun k _ => ?_)
    by_cases h2 : ω ∈ levelSet (condSq μ ℱ V) (g n) k
    · rw [Set.indicator_of_mem h2]
      exact hω k
    · rw [Set.indicator_of_notMem h2]
  have hYc : ∀ᵐ ω ∂μ, ∀ n, Y n ω ≤ c := by
    filter_upwards with ω n
    have h1 : ∑ k ∈ range n, (levelSet (condSq μ ℱ V) (g n) k).indicator
        (fun ω => condSq μ ℱ V k ω - ∑ i ∈ F, condInner μ ℱ V (b i) k ω) ω ≤ c * n := by
      refine (sum_le_sum fun k _ => ?_).trans
        (sum_indicator_levelSet_le (s := condSq μ ℱ V) (mul_nonneg hc n.cast_nonneg) (hg n) ω)
      by_cases hω : ω ∈ levelSet (condSq μ ℱ V) (g n) k
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        exact sub_le_self _ (sum_nonneg fun i _ => condMean_nonneg _ _)
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [hY] using hc
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hY]
      simp only
      rw [inv_mul_le_iff₀ hn', mul_comm]
      exact h1
  have hYle : ∀ᵐ ω ∂μ, ∀ n, Y n ω ≤ (n : ℝ)⁻¹ * ∑ k ∈ range n, condSq μ ℱ V k ω -
      ∑ i ∈ F, (n : ℝ)⁻¹ * ∑ k ∈ range n, condInner μ ℱ V (b i) k ω := by
    filter_upwards [hpos] with ω hω n
    have h1 : (n : ℝ)⁻¹ * ∑ k ∈ range n, condSq μ ℱ V k ω -
        ∑ i ∈ F, (n : ℝ)⁻¹ * ∑ k ∈ range n, condInner μ ℱ V (b i) k ω = (n : ℝ)⁻¹ *
          ∑ k ∈ range n, (condSq μ ℱ V k ω - ∑ i ∈ F, condInner μ ℱ V (b i) k ω) := by
      rw [sum_sub_distrib, mul_sub, ← mul_sum, sum_comm (s := F)]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
    by_cases h2 : ω ∈ levelSet (condSq μ ℱ V) (g n) k
    · rw [Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h2]
      exact hω k
  have hlim : Tendsto (fun n => ∫ ω, |max (Y n ω - θ) 0| ∂μ) atTop (𝓝 0) := by
    refine GaussianInterval.tendsto_integral_abs_of_tendsto_measure (μ := fun _ : ℕ => μ) (C := c)
      (fun n => (((hYm n).sub stronglyMeasurable_const).sup
        stronglyMeasurable_const).aestronglyMeasurable) (fun n => ?_) fun ε hε => ?_
    · filter_upwards [hYc] with ω h1
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [h1 n, le_max_right (tailTrace S τ b F) 0]) hc
    · have h1 (i : ι) := h.tendsto_projection (b i) (t := 1) ⟨zero_le_one, le_rfl⟩
      simp only [mul_one, Nat.floor_natCast, one_mul] at h1
      have h2 := h.tendsto_trace
      have h3 : Tendsto (fun n : ℕ => μ {ω | ε / 2 ≤ ‖(n : ℝ)⁻¹ * ∑ k ∈ range n,
          condSq μ ℱ V k ω - τ‖} + μ {ω | ε / 2 ≤ ‖∑ i : F, (1 : ℝ) * ((n : ℝ)⁻¹ *
            ∑ k ∈ range n, condInner μ ℱ V (b i) k ω) - ∑ i : F, (1 : ℝ) * ⟪S (b i), b i⟫‖})
          atTop (𝓝 0) := by
        have h4 := (tendstoInMeasure_iff_norm.1 h2 (ε / 2) (half_pos hε)).add
          (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_sum_const_mul (fun _ : F => (1 : ℝ))
            fun i => h1 i) (ε / 2) (half_pos hε))
        rwa [add_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
        fun n => (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hYle] with ω h4 h5
      have h5' : ε ≤ |max (Y n ω - θ) 0| := h5
      rw [abs_of_nonneg (le_max_right _ _)] at h5'
      have h6 : ε ≤ Y n ω - θ := (le_max_iff.1 h5').resolve_right (not_le.2 hε)
      by_contra hcon
      have hcon' : ¬(ε / 2 ≤ ‖(n : ℝ)⁻¹ * ∑ k ∈ range n, condSq μ ℱ V k ω - τ‖ ∨
        ε / 2 ≤ ‖∑ i : F, (1 : ℝ) * ((n : ℝ)⁻¹ * ∑ k ∈ range n, condInner μ ℱ V (b i) k ω) -
          ∑ i : F, (1 : ℝ) * ⟪S (b i), b i⟫‖) := hcon
      simp only [one_mul, not_or, not_le, Real.norm_eq_abs] at hcon'
      rw [Finset.sum_coe_sort F fun i => (n : ℝ)⁻¹ * ∑ k ∈ range n, condInner μ ℱ V (b i) k ω,
        Finset.sum_coe_sort F fun i => ⟪S (b i), b i⟫] at hcon'
      have h7 := (abs_lt.1 hcon'.1).2
      have h8 := (abs_lt.1 hcon'.2).1
      have h9 : τ - ∑ i ∈ F, ⟪S (b i), b i⟫ ≤ θ := le_max_left _ _
      linarith [h4 n]
  have hYi (n : ℕ) : Integrable (Y n) μ := by
    refine Integrable.of_bound (hYm n).aestronglyMeasurable c ?_
    filter_upwards [hY0, hYc] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (h1 n)]
    exact h2 n
  filter_upwards [hlim.eventually_lt_const hδ] with n hn
  have h1 : (n : ℝ)⁻¹ * ∑ k ∈ range n,
      ∫ ω, ‖cutNoise μ ℱ V (g n) k ω - proj b F (cutNoise μ ℱ V (g n) k ω)‖ ^ 2 ∂μ =
        ∫ ω, Y n ω ∂μ := by
    simp only [integral_norm_sub_proj_cutNoise_sq hb h.toLocalDifferences]
    rw [hY]
    simp only
    rw [integral_const_mul, integral_finsetSum]
    intro k _
    have i2 (i : ι) : Integrable ((levelSet (condSq μ ℱ V) (g n) k).indicator
        (condInner μ ℱ V (b i) k)) μ :=
      (integrable_condExp (m := ℱ k)).congr (h.condExp_cut (i := k) (sq_nonneg ‖b i‖)
        (((h.stronglyMeasurable k).inner stronglyMeasurable_const).pow 2).aestronglyMeasurable
        (fun ω => sq_nonneg _) (fun ω => inner_sq_le _ _) (g n))
    refine ((h.integrable_indicator_condSq (g n) k).sub
      (integrable_finsetSum F fun i _ => i2 i)).congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ levelSet (condSq μ ℱ V) (g n) k <;> simp [hω]
  rw [h1]
  have i3 : Integrable (fun ω => |max (Y n ω - θ) 0|) μ :=
    (((hYi n).sub (integrable_const θ)).sup (integrable_zero _ _ _)).abs
  have h2 : ∫ ω, Y n ω ∂μ ≤ ∫ ω, (θ + |max (Y n ω - θ) 0|) ∂μ := by
    refine integral_mono (hYi n) ((integrable_const θ).add i3) fun ω => ?_
    simp only
    linarith [le_abs_self (max (Y n ω - θ) 0), le_max_left (Y n ω - θ) 0]
  refine h2.trans ?_
  rw [integral_add (integrable_const θ) i3]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end Tail

end CovarianceLoss.BergerCorollary
