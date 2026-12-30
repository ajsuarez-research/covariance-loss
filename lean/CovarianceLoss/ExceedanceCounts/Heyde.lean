import CovarianceLoss.ExceedanceCounts.HsuRobbins
import CovarianceLoss.ExceedanceCounts.SmallThresholds
import CovarianceLoss.GaussianInterval.TriggerVector
import CovarianceLoss.SamplingBaseline
















namespace CovarianceLoss.ExceedanceCounts

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology ENNReal

section Approximation

theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ε : ℝ => c * ε) (𝓝 0) (𝓝 (c * 0)) := tendsto_id.const_mul c
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hc hε




theorem tendsto_of_scaled_approx {M : ℝ → ℝ} {N : ℕ → ℝ → ℝ} {v : ℝ} {w r : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 v)) (hr : Tendsto r atTop (𝓝 0))
    (hN : ∀ k, Tendsto (N k) (𝓝[>] 0) (𝓝 (w k)))
    (h1 : ∀ k δ ε, 0 < δ → δ < 1 → 0 < ε →
      (1 - δ) ^ 2 * M ε ≤ N k ((1 - δ) * ε) + r k / δ ^ 2)
    (h2 : ∀ k δ ε, 0 < δ → δ < 1 → 0 < ε →
      (1 - δ) ^ 2 * N k ε ≤ M ((1 - δ) * ε) + r k / δ ^ 2) :
    Tendsto M (𝓝[>] 0) (𝓝 v) := by
  have hδ (c : ℝ) : Tendsto (fun δ : ℝ => (1 - δ) ^ 2 * c) (𝓝[>] 0) (𝓝 c) := by
    have h : Tendsto (fun δ : ℝ => (1 - δ) ^ 2 * c) (𝓝 0) (𝓝 ((1 - 0) ^ 2 * c)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [sub_zero, one_pow, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ h using h
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨δ, hbδ, hδ0, hδ1⟩ := ((hδ v).eventually_const_lt hb |>.and hIoo).exists
    have hc : 0 < 1 - δ := sub_pos.2 hδ1
    have h3 : Tendsto (fun k => (1 - δ) ^ 2 * w k - r k / δ ^ 2) atTop
        (𝓝 ((1 - δ) ^ 2 * v - 0 / δ ^ 2)) := (hw.const_mul _).sub (hr.div_const _)
    rw [zero_div, sub_zero] at h3
    obtain ⟨k, hk⟩ := (h3.eventually_const_lt hbδ).exists
    have h4 : Tendsto (fun ε => (1 - δ) ^ 2 * N k ((1 - δ)⁻¹ * ε) - r k / δ ^ 2) (𝓝[>] 0)
        (𝓝 ((1 - δ) ^ 2 * w k - r k / δ ^ 2)) :=
      (((hN k).comp (tendsto_const_mul_nhdsGT_zero (inv_pos.2 hc))).const_mul _).sub_const _
    filter_upwards [h4.eventually_const_lt hk, self_mem_nhdsWithin] with ε h5 hε
    have h6 := h2 k δ ((1 - δ)⁻¹ * ε) hδ0 hδ1 (mul_pos (inv_pos.2 hc) hε)
    rw [mul_inv_cancel_left₀ hc.ne'] at h6
    linarith
  · obtain ⟨δ, hbδ, hδ0, hδ1⟩ := ((hδ b).eventually_const_lt hb |>.and hIoo).exists
    have hc : 0 < 1 - δ := sub_pos.2 hδ1
    have h3 : Tendsto (fun k => w k + r k / δ ^ 2) atTop (𝓝 (v + 0 / δ ^ 2)) :=
      hw.add (hr.div_const _)
    rw [zero_div, add_zero] at h3
    obtain ⟨k, hk⟩ := (h3.eventually_lt_const hbδ).exists
    have h4 : Tendsto (fun ε => N k ((1 - δ) * ε) + r k / δ ^ 2) (𝓝[>] 0)
        (𝓝 (w k + r k / δ ^ 2)) :=
      ((hN k).comp (tendsto_const_mul_nhdsGT_zero hc)).add_const _
    filter_upwards [h4.eventually_lt_const hk, self_mem_nhdsWithin] with ε h5 hε
    have h6 := h1 k δ ε hδ0 hδ1 hε
    exact lt_of_mul_lt_mul_left (h6.trans_lt h5) (by positivity)

end Approximation

section Subadditivity

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ Φ' : E → H}

omit [InnerProductSpace ℝ H] in
 
theorem exceedanceSum_add_le (Φ Φ' : E → H) (ε ε' : ℝ) :
    exceedanceSum P (fun y => Φ y + Φ' y) (ε + ε') ≤
      exceedanceSum P Φ ε + exceedanceSum P Φ' ε' := by
  rw [exceedanceSum, exceedanceSum, exceedanceSum, ← tsum_add]
  refine tsum_le_tsum fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hcon
  have hω' : (ε + ε') * (n + 1 : ℕ) < ‖featureSum (fun y => Φ y + Φ' y) (n + 1) ω‖ := hω
  refine absurd hω' (not_lt.2 ?_)
  have h : featureSum (fun y => Φ y + Φ' y) (n + 1) ω =
      featureSum Φ (n + 1) ω + featureSum Φ' (n + 1) ω := sum_add_distrib
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hcon.1 hcon.2)

end Subadditivity

section Bounded

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ}



theorem tendsto_sq_mul_exceedanceSum_of_bounded (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (h0 : ∫ y, Φ y ∂P = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * exceedanceSum P Φ ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ y, ‖Φ y‖ ^ 2 ∂P))) := by
  set S := Measure.infinitePi fun _ : ℕ => P
  have hL : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  set v := ∫ y, ‖Φ y‖ ^ 2 ∂P with hv
  set κ := ∫ y, ‖Φ y‖ ^ 4 ∂P with hκ
  have hκ0 : 0 ≤ κ := integral_nonneg fun y => by positivity
  obtain ⟨G, hG, hG0, hcov, hlim⟩ := empiricalMean_gaussian_limit P hΦ.measurable hB
  set e : ℕ → (ℕ → E) → ℝ := fun n ω => (n : ℝ)⁻¹ * ‖featureSum Φ n ω‖ with he
  have hi (n : ℕ) : Integrable (fun ω => e n ω ^ 4) S := by
    simp only [he, mul_pow]
    exact (integrable_norm_featureSum_pow hΦ hB n 4).const_mul _
  have h4 (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂S ≤ κ + 3 * v ^ 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [he, mul_pow]
    rw [integral_const_mul]
    have h5 := integral_norm_featureSum_pow_four_le (P := P) hΦ hB h0 n
    have h6 : (n : ℝ) * κ + 3 * n ^ 2 * v ^ 2 ≤ n ^ 2 * (κ + 3 * v ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg hn'.le (sub_nonneg.2 hn1)) hκ0]
    have h7 : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ ^ 4 * (n ^ 2 * (κ + 3 * v ^ 2))) = κ + 3 * v ^ 2 := by
      field_simp
    rw [← h7]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity))
      (by positivity)
  have hV : TendstoInDistribution (fun (n : ℕ) ω => n * e n ω ^ 2) atTop (fun z : H => ‖z‖ ^ 2)
      (fun _ => S) (G : Measure H) := by
    have h1 := hlim.continuous_comp (g := fun z : H => ‖z‖ ^ 2) (by fun_prop)
    have h2 (n : ℕ) (ω : ℕ → E) :
        ‖√n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)‖ ^ 2 = n * e n ω ^ 2 := by
      rw [h0, sub_zero, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt n.cast_nonneg, he, empiricalMean, norm_smul, ← featureSum_eq,
        Real.norm_of_nonneg (inv_nonneg.2 n.cast_nonneg)]
    have h3 : (fun (n : ℕ) => (fun z : H => ‖z‖ ^ 2) ∘ fun ω : ℕ → E =>
        √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)) =
          fun (n : ℕ) ω => n * e n ω ^ 2 := by
      funext n ω
      exact h2 n ω
    rwa [h3] at h1
  have h1 := tendsto_sq_mul_tsum_measure_lt (μ := S) (ν := (G : Measure H)) (e := e)
    (fun n ω => by positivity) hi h4 (ae_of_all _ fun z => sq_nonneg _) hV
  have hG2 : Integrable (fun z : H => ‖z‖ ^ 2) (G : Measure H) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  have h2 : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(G : Measure H) = ENNReal.ofReal v := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG2 (ae_of_all _ fun z => sq_nonneg _),
      integral_norm_sq_of_featureCovariance hG0 hL hcov, featureVariance_eq hL, h0]
    simp only [sub_zero, hv]
  rw [h2] at h1
  refine h1.congr fun ε => ?_
  congr 1
  refine tsum_congr fun n => ?_
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, he, lt_inv_mul_iff₀ hn, mul_comm]

end Bounded

section Truncation

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Φ : E → H}

 
noncomputable def centredTruncation (P : Measure E) (Φ : E → H) (k : ℕ) (y : E) : H :=
  truncated Φ (k + 1) y - ∫ y, truncated Φ (k + 1) y ∂P

theorem stronglyMeasurable_centredTruncation (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    StronglyMeasurable (centredTruncation P Φ k) :=
  (stronglyMeasurable_truncated hΦ _).sub stronglyMeasurable_const

variable [IsProbabilityMeasure P]

theorem norm_integral_truncated_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (k : ℕ) :
    ‖∫ y, truncated Φ (k + 1) y ∂P‖ ≤ (∫ y, ‖Φ y‖ ^ 2 ∂P) / (k + 1) :=
  (le_div_iff₀' k.cast_add_one_pos).2
    (mul_norm_integral_truncated_le hΦ hi h0 k.cast_add_one_pos)

theorem tendsto_centredTruncation (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (y : E) :
    Tendsto (fun k => centredTruncation P Φ k y) atTop (𝓝 (Φ y)) := by
  have h1 : Tendsto (fun k : ℕ => truncated Φ (k + 1) y) atTop (𝓝 (Φ y)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_ge ‖Φ y‖
    filter_upwards [eventually_ge_atTop K] with k hk
    refine (truncated_of_le (hK.trans ?_)).symm
    exact_mod_cast hk.trans k.le_succ
  have h2 : Tendsto (fun k : ℕ => ∫ y, truncated Φ ((k : ℝ) + 1) y ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (norm_integral_truncated_le hΦ hi h0) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have h3 := h1.sub h2
  rwa [sub_zero] at h3

theorem norm_centredTruncation_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (k : ℕ) (y : E) :
    ‖centredTruncation P Φ k y‖ ≤ ‖Φ y‖ + ∫ y, ‖Φ y‖ ^ 2 ∂P := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_truncated_le_norm y)
    ((norm_integral_truncated_le hΦ hi h0 k).trans (div_le_self ?_ ?_)))
  · exact integral_nonneg fun y => sq_nonneg _
  · linarith [k.cast_nonneg (α := ℝ)]

theorem norm_centredTruncation_le' (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (k : ℕ) (y : E) :
    ‖centredTruncation P Φ k y‖ ≤ (k + 1) + ∫ y, ‖Φ y‖ ^ 2 ∂P := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_truncated_le k.cast_add_one_pos.le y)
    ((norm_integral_truncated_le hΦ hi h0 k).trans (div_le_self ?_ ?_)))
  · exact integral_nonneg fun y => sq_nonneg _
  · linarith [k.cast_nonneg (α := ℝ)]

variable [CompleteSpace H]

theorem integral_centredTruncation (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    ∫ y, centredTruncation P Φ k y ∂P = 0 := by
  have h : Integrable (truncated Φ (k + 1)) P :=
    Integrable.of_bound (stronglyMeasurable_truncated hΦ _).aestronglyMeasurable (k + 1)
      (ae_of_all _ (norm_truncated_le k.cast_add_one_pos.le))
  simp only [centredTruncation]
  rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem exceedanceSum_ne_top (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) {ε : ℝ} (hε : 0 < ε) : exceedanceSum P Φ ε ≠ ∞ :=
  ((exceedanceSum_le hΦ hi h0 hε).trans_lt ENNReal.ofReal_lt_top).ne



theorem sq_mul_exceedanceSum_le {Φ' : E → H} (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (hΦ' : StronglyMeasurable Φ') (hi' : MemLp Φ' 2 P)
    (h0' : ∫ y, Φ' y ∂P = 0) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    (1 - δ) ^ 2 * (ε ^ 2 * (exceedanceSum P Φ ε).toReal) ≤
      ((1 - δ) * ε) ^ 2 * (exceedanceSum P Φ' ((1 - δ) * ε)).toReal +
        275 * (∫ y, ‖Φ y - Φ' y‖ ^ 2 ∂P) / δ ^ 2 := by
  have hc : 0 < 1 - δ := sub_pos.2 hδ1
  set r := ∫ y, ‖Φ y - Φ' y‖ ^ 2 ∂P with hr
  have hr0 : 0 ≤ r := integral_nonneg fun y => sq_nonneg _
  have h1 := exceedanceSum_add_le (P := P) Φ' (fun y => Φ y - Φ' y) ((1 - δ) * ε) (δ * ε)
  have h2 : (1 - δ) * ε + δ * ε = ε := by ring
  simp only [add_sub_cancel, h2] at h1
  have hd0 : ∫ y, (Φ y - Φ' y) ∂P = 0 := by
    rw [integral_sub (hi.integrable one_le_two) (hi'.integrable one_le_two), h0, h0', sub_zero]
  have h3 := exceedanceSum_le (hΦ.sub hΦ') (hi.sub hi') hd0 (mul_pos hδ0 hε)
  have hf := exceedanceSum_ne_top hΦ' hi' h0' (mul_pos hc hε)
  have h4 : (exceedanceSum P Φ ε).toReal ≤
      (exceedanceSum P Φ' ((1 - δ) * ε)).toReal + 275 * r / (δ * ε) ^ 2 := by
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, ENNReal.ofReal_ne_top⟩)
      (h1.trans (add_le_add_right h3 _))
    rwa [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h5
  have h5 : (1 - δ) ^ 2 * (275 * r / δ ^ 2) ≤ 275 * r / δ ^ 2 :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.le (by linarith))
  calc (1 - δ) ^ 2 * (ε ^ 2 * (exceedanceSum P Φ ε).toReal)
      ≤ (1 - δ) ^ 2 * (ε ^ 2 * ((exceedanceSum P Φ' ((1 - δ) * ε)).toReal +
          275 * r / (δ * ε) ^ 2)) := by gcongr
    _ = ((1 - δ) * ε) ^ 2 * (exceedanceSum P Φ' ((1 - δ) * ε)).toReal +
          (1 - δ) ^ 2 * (275 * r / δ ^ 2) := by field_simp
    _ ≤ _ := by linarith

end Truncation

section SquareIntegrable

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}



theorem tendsto_sq_mul_exceedanceSum (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * exceedanceSum P Φ ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ y, ‖Φ y‖ ^ 2 ∂P))) := by
  set v := ∫ y, ‖Φ y‖ ^ 2 ∂P with hv
  have hv0 : 0 ≤ v := integral_nonneg fun y => sq_nonneg _
  have hTm (k : ℕ) := stronglyMeasurable_centredTruncation (P := P) hΦ k
  have hTB (k : ℕ) := norm_centredTruncation_le' hΦ hi h0 k
  have hT0 (k : ℕ) := integral_centredTruncation (P := P) hΦ k
  have hTi (k : ℕ) : MemLp (centredTruncation P Φ k) 2 P :=
    MemLp.of_bound (hTm k).aestronglyMeasurable _ (ae_of_all _ (hTB k))
  have hD : Integrable (fun y => 4 * ‖Φ y‖ ^ 2 + 4 * (2 * v) ^ 2) P :=
    (hi.norm.integrable_sq.const_mul 4).add (integrable_const _)
  have hw : Tendsto (fun k => ∫ y, ‖centredTruncation P Φ k y‖ ^ 2 ∂P) atTop (𝓝 v) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => ((hTm k).norm.pow 2).aestronglyMeasurable) hD (fun k => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ((tendsto_centredTruncation hΦ hi h0 y).norm.pow 2))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_centredTruncation_le hΦ hi h0 k y
    nlinarith [norm_nonneg (centredTruncation P Φ k y), norm_nonneg (Φ y),
      sq_nonneg (‖Φ y‖ - v)]
  have hr : Tendsto (fun k => 275 * ∫ y, ‖Φ y - centredTruncation P Φ k y‖ ^ 2 ∂P) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k => ∫ y, ‖Φ y - centredTruncation P Φ k y‖ ^ 2 ∂P) atTop
        (𝓝 (∫ y, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => 4 * (2 * ‖Φ y‖ ^ 2) + 4 * v ^ 2)
        (fun k => ((hΦ.sub (hTm k)).norm.pow 2).aestronglyMeasurable)
        (((hi.norm.integrable_sq.const_mul 2).const_mul 4).add (integrable_const _))
        (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := norm_centredTruncation_le hΦ hi h0 k y
        have h2 := norm_sub_le (Φ y) (centredTruncation P Φ k y)
        have h3 : ‖Φ y - centredTruncation P Φ k y‖ ≤ 2 * ‖Φ y‖ + v := by linarith
        nlinarith [norm_nonneg (Φ y - centredTruncation P Φ k y), norm_nonneg (Φ y),
          sq_nonneg (2 * ‖Φ y‖ - v)]
      · have h1 := (tendsto_const_nhds (x := Φ y)).sub (tendsto_centredTruncation hΦ hi h0 y)
        rw [sub_self] at h1
        have h2 := h1.norm.pow 2
        rwa [norm_zero, zero_pow two_ne_zero] at h2
    have h2 := h1.const_mul 275
    rwa [integral_zero, mul_zero] at h2
  have hN (k : ℕ) : Tendsto (fun ε : ℝ => ε ^ 2 *
      (exceedanceSum P (centredTruncation P Φ k) ε).toReal) (𝓝[>] 0)
        (𝓝 (∫ y, ‖centredTruncation P Φ k y‖ ^ 2 ∂P)) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      (tendsto_sq_mul_exceedanceSum_of_bounded (hTm k) (hTB k) (hT0 k))
    rw [ENNReal.toReal_ofReal (integral_nonneg fun y => sq_nonneg _)] at h1
    refine h1.congr fun ε => ?_
    rw [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ε)]
  have hM : Tendsto (fun ε : ℝ => ε ^ 2 * (exceedanceSum P Φ ε).toReal) (𝓝[>] 0) (𝓝 v) := by
    refine tendsto_of_scaled_approx hw hr hN (fun k δ ε hδ0 hδ1 hε => ?_)
      fun k δ ε hδ0 hδ1 hε => ?_
    · exact sq_mul_exceedanceSum_le hΦ hi h0 (hTm k) (hTi k) (hT0 k) hδ0 hδ1 hε
    · simp only [norm_sub_rev (Φ _)]
      exact sq_mul_exceedanceSum_le (hTm k) (hTi k) (hT0 k) hΦ hi h0 hδ0 hδ1 hε
  refine (ENNReal.tendsto_ofReal hM).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [ENNReal.ofReal_mul (sq_nonneg ε), ENNReal.ofReal_toReal (exceedanceSum_ne_top hΦ hi h0 hε)]



theorem tendsto_sq_mul_lintegral_exceedances_sampleError (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 P) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖sampleError P Φ n ω‖) ε ω
        ∂(Measure.infinitePi fun _ : ℕ => P)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (featureVariance P Φ))) := by
  refine tendsto_sq_mul_lintegral_exceedances_of_tsum
    (fun n => (stronglyMeasurable_sampleError hΦ n).norm.measurable) ?_
  simp only [tsum_measure_lt_norm_sampleError]
  rw [featureVariance_eq hi]
  exact tendsto_sq_mul_exceedanceSum (hΦ.sub stronglyMeasurable_const) (hi.sub (memLp_const _))
    (integral_sub_mean_eq_zero hi)

end SquareIntegrable

section RandomVariables

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]




theorem tendsto_sq_mul_tsum_sampleMean {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {X : ℕ → Ω → H} (hX : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (h2 : MemLp (X 0) 2 μ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∑' n : ℕ, μ {ω | ε < ‖sampleMean X (n + 1) ω - ∫ ω, X 0 ω ∂μ‖}) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ ω, ‖X 0 ω - ∫ ω, X 0 ω ∂μ‖ ^ 2 ∂μ))) := by
  have hi : MemLp id 2 (μ.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hd 0).aemeasurable_fst).2 h2
  simp only [measure_lt_norm_sampleMean_sub hX hd, tsum_measure_lt_norm_sampleError]
  have h := tendsto_sq_mul_exceedanceSum (P := μ.map (X 0))
    (stronglyMeasurable_id.sub stronglyMeasurable_const) (hi.sub (memLp_const _))
    (integral_sub_mean_eq_zero hi)
  have h1 : ∫ x, id x ∂(μ.map (X 0)) = ∫ ω, X 0 ω ∂μ :=
    integral_map (hd 0).aemeasurable_fst aestronglyMeasurable_id
  have h3 : ∫ y, ‖id y - ∫ x, id x ∂(μ.map (X 0))‖ ^ 2 ∂(μ.map (X 0)) =
      ∫ ω, ‖X 0 ω - ∫ ω, X 0 ω ∂μ‖ ^ 2 ∂μ := by
    rw [h1]
    exact integral_map (hd 0).aemeasurable_fst (by fun_prop)
  rw [← h3]
  exact h





theorem tendsto_sq_mul_sampleMean {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h2 : MemLp (X 0) 2 μ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => |sampleMean X n ω - ∫ ω, X 0 ω ∂μ|) ε ω ∂μ) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal Var[X 0; μ])) := by
  have h := tendsto_sq_mul_tsum_sampleMean hX hd h2
  rw [variance_eq_integral (hm 0).aemeasurable]
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine tendsto_sq_mul_lintegral_exceedances_of_tsum (fun n => ?_) h
  have h1 : Measurable fun ω => (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω := by
    simp only [smul_eq_mul]
    exact (Finset.measurable_fun_sum _ fun i _ => hm i).const_mul _
  exact measurable_norm.comp (h1.sub_const _)

end RandomVariables

end CovarianceLoss.ExceedanceCounts
