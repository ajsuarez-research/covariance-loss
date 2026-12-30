import CovarianceLoss.ExceedanceCounts.IndependentSums
import CovarianceLoss.Intervention.HilbertCLT

















namespace CovarianceLoss.ExceedanceCounts

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology ENNReal

section Sums

 
theorem sum_inv_cube_le {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∑ n ∈ range N, (if b ≤ (n : ℝ) + 1 then 1 / ((n : ℝ) + 1) ^ 3 else 0) ≤ 2 / b ^ 2 := by
  have h : ((N : ℝ) < b → ∑ n ∈ range N,
        (if b ≤ (n : ℝ) + 1 then 1 / ((n : ℝ) + 1) ^ 3 else 0) = 0) ∧
      (b ≤ (N : ℝ) → ∑ n ∈ range N,
        (if b ≤ (n : ℝ) + 1 then 1 / ((n : ℝ) + 1) ^ 3 else 0) ≤ 2 / b ^ 2 - 1 / (N : ℝ) ^ 2) := by
    induction N with
    | zero =>
      refine ⟨fun _ => by simp, fun h => ?_⟩
      rw [Nat.cast_zero] at h
      exact absurd hb (not_lt.2 h)
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      rw [sum_range_succ]
      push_cast
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ih.1 (by linarith), ite_eq_right (not_le.2 h), add_zero]
      · rw [ite_eq_left h]
        have h0 : 1 / ((N : ℝ) + 1) ^ 3 ≤ 1 / ((N : ℝ) + 1) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
        rcases lt_or_ge (N : ℝ) b with h2 | h2
        · have h3 : 1 / ((N : ℝ) + 1) ^ 2 ≤ 1 / b ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hb.le h 2)
          have h4 : 2 / b ^ 2 = 1 / b ^ 2 + 1 / b ^ 2 := by ring
          rw [ih.1 h2, h4]
          linarith
        · have hN' : (0 : ℝ) < N := hb.trans_le h2
          have h3 : 1 / ((N : ℝ) + 1) ^ 3 ≤ 1 / (N : ℝ) ^ 2 - 1 / ((N : ℝ) + 1) ^ 2 := by
            rw [← sub_nonneg]
            have h5 : 1 / (N : ℝ) ^ 2 - 1 / ((N : ℝ) + 1) ^ 2 - 1 / ((N : ℝ) + 1) ^ 3 =
                (N ^ 2 + 3 * N + 1) / (N ^ 2 * (N + 1) ^ 3) := by
              field_simp
              ring
            rw [h5]
            positivity
          linarith [ih.2 h2]
  rcases lt_or_ge (N : ℝ) b with h1 | h1
  · rw [h.1 h1]
    positivity
  · have h2 : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
    linarith [h.2 h1]

 
theorem sum_lt_le_sq {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∑ n ∈ range N, (if a ≤ (n : ℝ) + 1 then 0 else (n : ℝ) + 1) ≤ a ^ 2 := by
  have h : ∑ n ∈ range N, (if a ≤ (n : ℝ) + 1 then 0 else (n : ℝ) + 1) ≤ (min (N : ℝ) a) ^ 2 := by
    induction N with
    | zero => simp [min_eq_left ha]
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      rw [sum_range_succ]
      push_cast
      by_cases h1 : a ≤ (N : ℝ) + 1
      · rw [ite_eq_left h1, add_zero, min_eq_right h1]
        exact ih.trans (pow_le_pow_left₀ (le_min hN ha) (min_le_right _ _) 2)
      · rw [ite_eq_right h1, min_eq_left (not_le.1 h1).le]
        have h2 := ih.trans (pow_le_pow_left₀ (le_min hN ha) (min_le_left _ _) 2)
        nlinarith
  exact h.trans (pow_le_pow_left₀ (le_min N.cast_nonneg ha) (min_le_right _ _) 2)

 
noncomputable def excess (a : ℝ) (n : ℕ) : ℝ := if a ≤ n then 128 * a ^ 4 / (n : ℝ) ^ 3 else n

theorem excess_nonneg (a : ℝ) (n : ℕ) : 0 ≤ excess a n := by
  rw [excess]
  split_ifs <;> positivity

 
theorem sum_excess_le {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∑ n ∈ range N, excess a (n + 1) ≤ 257 * a ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha'
  · refine le_of_eq ?_
    rw [zero_pow two_ne_zero, mul_zero]
    refine sum_eq_zero fun n _ => ?_
    rw [excess, ite_eq_left (Nat.cast_nonneg _)]
    simp
  have h1 (n : ℕ) : excess a (n + 1) = (if a ≤ (n : ℝ) + 1 then 0 else (n : ℝ) + 1) +
      128 * a ^ 4 * (if a ≤ (n : ℝ) + 1 then 1 / ((n : ℝ) + 1) ^ 3 else 0) := by
    rw [excess]
    push_cast
    split_ifs
    · ring
    · ring
  simp only [h1]
  rw [sum_add_distrib, ← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_cube_le ha' N)
    (by positivity : (0 : ℝ) ≤ 128 * a ^ 4)
  have h3 : 128 * a ^ 4 * (2 / a ^ 2) = 256 * a ^ 2 := by
    field_simp
    ring
  linarith [sum_lt_le_sq ha N]

 
theorem sum_excess_tail_le {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) (N : ℕ) :
    ∑ n ∈ range N, (if b ≤ (n : ℝ) + 1 then excess a (n + 1) else 0) ≤ 256 * a ^ 4 / b ^ 2 := by
  have h1 (n : ℕ) : (if b ≤ (n : ℝ) + 1 then excess a (n + 1) else 0) =
      128 * a ^ 4 * (if b ≤ (n : ℝ) + 1 then 1 / ((n : ℝ) + 1) ^ 3 else 0) := by
    split_ifs with h2
    · rw [excess]
      push_cast
      rw [ite_eq_left (hab.trans h2)]
      ring
    · ring
  simp only [h1]
  rw [← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_cube_le hb N)
    (by positivity : (0 : ℝ) ≤ 128 * a ^ 4)
  refine h2.trans (le_of_eq ?_)
  ring

end Sums

section Tails

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {ε : ℝ}

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem measurable_excess (hΦ : StronglyMeasurable Φ) (ε : ℝ) (n : ℕ) :
    Measurable fun y => excess (‖Φ y‖ / ε) n := by
  have h1 : Measurable fun y => ‖Φ y‖ / ε := hΦ.norm.measurable.div_const ε
  exact Measurable.ite (measurableSet_le h1 measurable_const)
    (((h1.pow_const 4).const_mul 128).div_const _) measurable_const



theorem measure_lt_norm_featureSum_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    (Measure.infinitePi fun _ : ℕ => P) {ω | ε * n < ‖featureSum Φ n ω‖} ≤
      ENNReal.ofReal (min 1 (80 * (∫ y, ‖Φ y‖ ^ 2 ∂P) ^ 2 / (ε ^ 2 * n) ^ 2)) +
        ∫⁻ y, ENNReal.ofReal (excess (‖Φ y‖ / ε) n) ∂P := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < ε * n := by positivity
  have hset : MeasurableSet {y | ε * n < ‖Φ y‖} :=
    measurableSet_lt measurable_const hΦ.norm.measurable
  have hT4 : Integrable (fun y => ‖truncated Φ (ε * n) y‖ ^ 4) P :=
    Integrable.of_bound ((stronglyMeasurable_truncated hΦ _).norm.pow 4).aestronglyMeasurable
      ((ε * n) ^ 4) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncated_le hL.le y) 4)
  have i1 : Integrable ({y | ε * n < ‖Φ y‖}.indicator fun _ => (n : ℝ)) P :=
    (integrable_const _).indicator hset
  have i2 : Integrable (fun y => 128 * n / (ε * n) ^ 4 * ‖truncated Φ (ε * n) y‖ ^ 4) P :=
    hT4.const_mul _
  have he (y : E) : excess (‖Φ y‖ / ε) n = {y | ε * n < ‖Φ y‖}.indicator (fun _ => (n : ℝ)) y +
      128 * n / (ε * n) ^ 4 * ‖truncated Φ (ε * n) y‖ ^ 4 := by
    rw [excess]
    rcases le_or_gt ‖Φ y‖ (ε * n) with h | h
    · rw [ite_eq_left ((div_le_iff₀' hε).2 h), truncated_of_le h, Set.indicator_of_notMem
        (fun h' : ε * n < ‖Φ y‖ => not_lt.2 h h'), zero_add]
      field_simp
    · rw [ite_eq_right (fun h' => not_lt.2 ((div_le_iff₀' hε).1 h') h), truncated_of_lt h,
        Set.indicator_of_mem (show y ∈ {y | ε * n < ‖Φ y‖} from h), norm_zero]
      simp
  have h1 : ∫ y, excess (‖Φ y‖ / ε) n ∂P = n * P.real {y | ε * n < ‖Φ y‖} +
      128 * n * (∫ y, ‖truncated Φ (ε * n) y‖ ^ 4 ∂P) / (ε * n) ^ 4 := by
    simp only [he]
    rw [integral_add i1 i2, integral_indicator_const _ hset, integral_const_mul, smul_eq_mul]
    ring
  have h2 : Integrable (fun y => excess (‖Φ y‖ / ε) n) P := by
    simp only [he]
    exact i1.add i2
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y => excess_nonneg _ _), h1,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal
    ((measureReal_lt_norm_featureSum_le hΦ hi h0 hL n).trans (le_of_eq ?_))
  rw [add_assoc]
  congr 2
  field_simp

 
noncomputable def exceedanceSum (P : Measure E) [IsProbabilityMeasure P] (Φ : E → H) (ε : ℝ) :
    ℝ≥0∞ :=
  ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => P) {ω | ε * (n + 1 : ℕ) < ‖featureSum Φ (n + 1) ω‖}



theorem exceedanceSum_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) (h0 : ∫ y, Φ y ∂P = 0)
    (hε : 0 < ε) :
    exceedanceSum P Φ ε ≤ ENNReal.ofReal (275 * (∫ y, ‖Φ y‖ ^ 2 ∂P) / ε ^ 2) := by
  set v := ∫ y, ‖Φ y‖ ^ 2 ∂P with hv
  have hv0 : 0 ≤ v := integral_nonneg fun y => sq_nonneg _
  have h1 : ∑' n : ℕ, ENNReal.ofReal (min 1 (80 * v ^ 2 / (ε ^ 2 * (n + 1 : ℕ)) ^ 2)) ≤
      ENNReal.ofReal (18 * v / ε ^ 2) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ((sum_le_sum fun n _ => ?_).trans
      ((sum_min_one_le (by positivity : 0 ≤ 9 * v / ε ^ 2) N).trans ((min_le_right _ _).trans_eq
        (by ring))))
    refine min_le_min le_rfl ?_
    push_cast
    have h2 : (9 * v / ε ^ 2) ^ 2 / ((n : ℝ) + 1) ^ 2 = 81 * v ^ 2 / (ε ^ 2 * (n + 1)) ^ 2 := by
      field_simp
      ring
    rw [h2]
    gcongr
    norm_num
  have h2 : ∑' n : ℕ, ∫⁻ y, ENNReal.ofReal (excess (‖Φ y‖ / ε) (n + 1)) ∂P ≤
      ENNReal.ofReal (257 * v / ε ^ 2) := by
    rw [← lintegral_tsum fun n => (measurable_excess hΦ ε _).ennreal_ofReal.aemeasurable]
    have h3 (y : E) : ∑' n : ℕ, ENNReal.ofReal (excess (‖Φ y‖ / ε) (n + 1)) ≤
        ENNReal.ofReal (257 / ε ^ 2 * ‖Φ y‖ ^ 2) := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => excess_nonneg _ _]
      refine ENNReal.ofReal_le_ofReal ((sum_excess_le (by positivity) N).trans_eq ?_)
      ring
    refine (lintegral_mono h3).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.norm.integrable_sq.const_mul _)
      (ae_of_all _ fun y => by positivity), integral_const_mul, ← hv]
    congr 1
    ring
  refine (tsum_le_tsum fun n => measure_lt_norm_featureSum_le hΦ hi h0 hε n.succ_pos).trans ?_
  rw [tsum_add]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

 
noncomputable def sampleError (P : Measure E) (Φ : E → H) (n : ℕ) (ω : ℕ → E) : H :=
  empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P

omit [IsProbabilityMeasure P] [CompleteSpace H] in
theorem featureSum_sub_mean (P : Measure E) (Φ : E → H) (n : ℕ) (ω : ℕ → E) :
    featureSum (fun y => Φ y - ∫ y, Φ y ∂P) n ω = (n : ℝ) • sampleError P Φ n ω := by
  rw [sampleError, smul_sub, smul_empiricalMean_samplePrefix, featureSum, sum_sub_distrib,
    sum_const, card_range, Nat.cast_smul_eq_nsmul]

omit [IsProbabilityMeasure P] [CompleteSpace H] in
theorem stronglyMeasurable_sampleError (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable (sampleError P Φ n) :=
  ((Finset.stronglyMeasurable_fun_sum _ fun i _ => hΦ.comp_measurable
    ((measurable_pi_apply i).comp (measurable_samplePrefix n))).const_smul _).sub
      stronglyMeasurable_const

omit [CompleteSpace H] in
theorem tsum_measure_lt_norm_sampleError (Φ : E → H) (ε : ℝ) :
    ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => P) {ω | ε < ‖sampleError P Φ (n + 1) ω‖} =
      exceedanceSum P (fun y => Φ y - ∫ y, Φ y ∂P) ε := by
  refine tsum_congr fun n => ?_
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, featureSum_sub_mean, norm_smul,
    Real.norm_of_nonneg hn.le, mul_comm ε, mul_lt_mul_iff_right₀ hn]

theorem integral_sub_mean_eq_zero (hi : MemLp Φ 2 P) : ∫ y, (Φ y - ∫ y, Φ y ∂P) ∂P = 0 := by
  rw [integral_sub (hi.integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self]



theorem tsum_measure_lt_norm_sampleError_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hε : 0 < ε) :
    ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => P) {ω | ε < ‖sampleError P Φ (n + 1) ω‖} ≤
      ENNReal.ofReal (275 * featureVariance P Φ / ε ^ 2) := by
  rw [tsum_measure_lt_norm_sampleError, featureVariance_eq hi]
  exact exceedanceSum_le (hΦ.sub stronglyMeasurable_const) (hi.sub (memLp_const _))
    (integral_sub_mean_eq_zero hi) hε

 
theorem lintegral_exceedances_sampleError_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hε : 0 < ε) :
    ∫⁻ ω, exceedances (fun n ω => ‖sampleError P Φ n ω‖) ε ω ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      1 + ENNReal.ofReal (275 * featureVariance P Φ / ε ^ 2) := by
  rw [lintegral_exceedances fun n => (stronglyMeasurable_sampleError hΦ n).norm.measurable,
    tsum_eq_zero_add' CompleteLattice.summable]
  exact add_le_add prob_le_one (tsum_measure_lt_norm_sampleError_le hΦ hi hε)

end Tails

section CompleteConvergence

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]



def CompleteConvergence (μ : Measure Ω) (X : ℕ → Ω → H) (c : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∑' n, μ {ω | ε < ‖X n ω - c‖} ≠ ∞

 
theorem completeConvergence_iff_exceedances {X : ℕ → Ω → H} {c : H}
    (hX : ∀ n, Measurable fun ω => ‖X n ω - c‖) :
    CompleteConvergence μ X c ↔
      ∀ ε : ℝ, 0 < ε → ∫⁻ ω, exceedances (fun n ω => ‖X n ω - c‖) ε ω ∂μ ≠ ∞ := by
  simp only [CompleteConvergence, lintegral_exceedances hX]

omit m₀ [NormedAddCommGroup H] in
 
theorem tsum_ne_top_iff_tendsto_tail {f : ℕ → ℝ≥0∞} (hf : ∀ n, f n ≠ ∞) :
    ∑' n, f n ≠ ∞ ↔ Tendsto (fun n => ∑' k, f (k + n)) atTop (𝓝 0) := by
  refine ⟨fun h => ENNReal.tendsto_sum_nat_add f h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
  have h1 : ∑ k ∈ range n, f k + ∑' k, f (k + n) = ∑' k, f k :=
    Summable.sum_add_tsum_nat_add' CompleteLattice.summable
  rw [← h1]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => hf k, hn.ne⟩



theorem completeConvergence_iff_tail [IsProbabilityMeasure μ] {X : ℕ → Ω → H} {c : H} :
    CompleteConvergence μ X c ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∑' k, μ {ω | ε < ‖X (k + n) ω - c‖}) atTop (𝓝 0) :=
  forall₂_congr fun _ _ => tsum_ne_top_iff_tendsto_tail fun _ => measure_ne_top _ _

 
theorem CompleteConvergence.ae_tendsto {X : ℕ → Ω → H} {c : H} (h : CompleteConvergence μ X c)
    (hX : ∀ n, Measurable fun ω => ‖X n ω - c‖) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 c) := by
  filter_upwards [ae_tendsto_zero_of_exceedances hX (fun n ω => norm_nonneg _)
    ((completeConvergence_iff_exceedances hX).1 h)] with ω hω
  exact tendsto_iff_norm_sub_tendsto_zero.2 hω

variable [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] {X : ℕ → Ω → H}

 
noncomputable def sampleMean (X : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω

omit [CompleteSpace H] in


theorem measure_lt_norm_sampleMean_sub (hX : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ε : ℝ) (n : ℕ) :
    μ {ω | ε < ‖sampleMean X n ω - ∫ ω, X 0 ω ∂μ‖} =
      (Measure.infinitePi fun _ : ℕ => μ.map (X 0))
        {x | ε < ‖sampleError (μ.map (X 0)) id n x‖} := by
  have hm (i : ℕ) : AEMeasurable (X i) μ := (hd i).aemeasurable_fst
  have hj := (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm).1 hX
  simp only [fun i => (hd i).map_eq] at hj
  rw [← hj, Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hm) (measurableSet_lt
    measurable_const (stronglyMeasurable_sampleError stronglyMeasurable_id n).norm.measurable)]
  congr 1
  ext ω
  have h1 : ∫ x, id x ∂(μ.map (X 0)) = ∫ ω, X 0 ω ∂μ :=
    integral_map (hm 0) aestronglyMeasurable_id
  have h2 : ∑ i : Fin n, id (samplePrefix n (fun i => X i ω) i) = ∑ i ∈ range n, X i ω :=
    Fin.sum_univ_eq_sum_range (fun i => X i ω) n
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, sampleError, h1, empiricalMean, h2,
    sampleMean]



theorem completeConvergence_sampleMean (hX : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h2 : MemLp (X 0) 2 μ) :
    CompleteConvergence μ (sampleMean X) (∫ ω, X 0 ω ∂μ) := by
  intro ε hε
  have hi : MemLp id 2 (μ.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hd 0).aemeasurable_fst).2 h2
  simp only [measure_lt_norm_sampleMean_sub hX hd]
  rw [← lintegral_exceedances
    fun n => (stronglyMeasurable_sampleError stronglyMeasurable_id n).norm.measurable]
  exact ((lintegral_exceedances_sampleError_le stronglyMeasurable_id hi hε).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)).ne

end CompleteConvergence

section MeanSquares

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {e : ℕ → Ω → ℝ} {ε : ℝ}



theorem lintegral_exceedances_le_tsum_sq (he : ∀ n, Measurable (e n)) (hε : 0 < ε) :
    ∫⁻ ω, exceedances e ε ω ∂μ ≤
      (∑' n, ∫⁻ ω, ENNReal.ofReal (e n ω ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [lintegral_exceedances he, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hε2).ne')
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral ((he n).pow_const 2).ennreal_ofReal
    (ENNReal.ofReal (ε ^ 2)))
  refine mul_le_mul_right (measure_mono fun ω hω => ?_) _
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (le_of_lt hω) 2)

end MeanSquares

end CovarianceLoss.ExceedanceCounts
