import CovarianceLoss.CellStreams.ProcessCovariance
import CovarianceLoss.GaussianInterval.MartingaleCLT

















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Gains

variable {α : ℝ} {m : ℕ → ℕ}

theorem tendsto_div_add_self (β : ℝ) : Tendsto (fun x : ℝ => x / (β + x)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => β + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h2 := (h1.const_div_atTop β).const_sub 1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually_ne_atTop 0] with x hx
  rw [eq_div_iff hx, sub_mul, div_mul_cancel₀ _ hx]
  ring

 
theorem tendsto_mul_tsum_gain_sq (hα : 0 ≤ α) (c : ℝ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (m n : ℝ) * ∑' k : ℕ, (c / (α + m n + k + 1)) ^ 2) atTop (𝓝 (c ^ 2)) := by
  have hr : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h1 := ((tendsto_div_add_self α).comp hr).const_mul (c ^ 2)
  have h2 := ((tendsto_div_add_self (α + 1)).comp hr).const_mul (c ^ 2)
  rw [mul_one] at h1 h2
  have h3 (n : ℕ) : ∑' k : ℕ, (c / (α + m n + k + 1)) ^ 2 =
      c ^ 2 * ∑' k : ℕ, ((α + m n + k + 1) ^ 2)⁻¹ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have h0 : (0 : ℝ) < m n := Nat.cast_pos.2 hn
    have h4 := (SpectralCollapse.tsum_inv_sq_bounds (b := α + m n) (by positivity)).2.1
    rw [h3, Function.comp_apply, show α + 1 + (m n : ℝ) = α + m n + 1 by ring, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg c) h0.le)]
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have h0 : (0 : ℝ) < m n := Nat.cast_pos.2 hn
    have h4 := (SpectralCollapse.tsum_inv_sq_bounds (b := α + m n) (by positivity)).2.2
    rw [h3, Function.comp_apply, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg c) h0.le)]

 
theorem tendsto_div_truncation (hα : 0 ≤ α) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (m n : ℝ) / (α + m n + (m n ^ 2 : ℕ))) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hr.inv_tendsto_atTop
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have h0 : (0 : ℝ) < m n := Nat.cast_pos.2 hn
  rw [Pi.inv_apply, inv_eq_one_div, div_le_div_iff₀ (by positivity) h0, Nat.cast_pow]
  nlinarith

 
theorem tendsto_mul_sum_gain_sq (hα : 0 ≤ α) (c : ℝ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (m n : ℝ) * ∑ k ∈ range (m n ^ 2), (c / (α + m n + k + 1)) ^ 2) atTop
      (𝓝 (c ^ 2)) := by
  have h1 := (tendsto_mul_tsum_gain_sq hα c hm).sub ((tendsto_div_truncation hα hm).const_mul
    (c ^ 2))
  rw [mul_zero, sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 (tendsto_mul_tsum_gain_sq hα c hm) ?_ ?_
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have h0 : (0 : ℝ) < m n := Nat.cast_pos.2 hn
    have hb : 0 < α + m n := by positivity
    have hs := summable_sq_process hb c
    have h2 := hs.sum_add_tsum_nat_add (m n ^ 2)
    have h3 := tsum_sq_process_tail_le hb c (m n ^ 2)
    have h4 : ∑' i : ℕ, (c / (α + m n + (i + m n ^ 2 : ℕ) + 1)) ^ 2 =
        ∑' i : ℕ, (c / (α + m n + (m n ^ 2 + i : ℕ) + 1)) ^ 2 :=
      tsum_congr fun i => by rw [add_comm i]
    rw [h4] at h2
    have h5 := mul_le_mul_of_nonneg_left h3 h0.le
    have h6 : (m n : ℝ) * (c ^ 2 / (α + m n + (m n ^ 2 : ℕ))) =
        c ^ 2 * ((m n : ℝ) / (α + m n + (m n ^ 2 : ℕ))) := by ring
    rw [← h2]
    linarith
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have h0 : (0 : ℝ) < m n := Nat.cast_pos.2 hn
    exact mul_le_mul_of_nonneg_left ((summable_sq_process (by positivity) c).sum_le_tsum _
      fun _ _ => sq_nonneg _) h0.le

end Gains

section Row

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {b c : ℝ}
  (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (S : ProbabilityMeasure E) {f : E → ℝ} {B : ℝ}
  (hf : StronglyMeasurable f) (hB : ∀ z, ‖f z‖ ≤ B)
include hb hc0 hc1 hf hB

omit [StandardBorelSpace E] [Nonempty E] hB in
theorem stronglyMeasurable_featureVariance_process (k : ℕ) :
    StronglyMeasurable[prefixFiltration E k] fun y : ℕ → E =>
      featureVariance (localState b c S y k) f :=
  (stronglyMeasurable_process hb hc0 hc1 S (hf.norm.pow 2) k).sub
    ((stronglyMeasurable_process hb hc0 hc1 S hf k).norm.pow 2)



theorem martingaleRow_process {r : ℝ} (hr : 0 ≤ r) (K : ℕ) :
    MartingaleRow (processLaw hb hc0 hc1 S) (prefixFiltration E)
      (fun k y => r * (∫ z, f z ∂localState b c S y k - ∫ z, f z ∂(S : Measure E)))
      (fun k y => r ^ 2 * ((c / (b + k + 1)) ^ 2 * featureVariance (localState b c S y k) f))
      (r * (c * (2 * B) / (b + 1))) K where
  start := ae_of_all _ fun y => by
    change r * (∫ z, f z ∂(S : Measure E) - ∫ z, f z ∂(S : Measure E)) = 0
    rw [sub_self, mul_zero]
  adapted k _ := ((stronglyMeasurable_process hb hc0 hc1 S hf k).sub
    stronglyMeasurable_const).const_mul r
  adapted_variance k _ := ((stronglyMeasurable_featureVariance_process hb hc0 hc1 S hf k).const_mul
    _).const_mul _
  bound k _ := ae_of_all _ fun y => by
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hr, ← Real.norm_eq_abs]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary E))
    refine mul_le_mul_of_nonneg_left ((norm_process_step_le hb hc0 hc1 S hf hB y k).trans ?_) hr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  centred k _ := by
    have h1 := (boundedMartingale_process hb hc0 hc1 S hf hB).centred k
    have h2 : (fun y => r * (∫ z, f z ∂localState b c S y (k + 1) - ∫ z, f z ∂(S : Measure E)) -
        r * (∫ z, f z ∂localState b c S y k - ∫ z, f z ∂(S : Measure E))) =
          r • fun y => (∫ z, f z ∂localState b c S y (k + 1) - ∫ z, f z ∂(S : Measure E)) -
            (∫ z, f z ∂localState b c S y k - ∫ z, f z ∂(S : Measure E)) := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2]
    refine (condExp_smul r _ _).trans ?_
    filter_upwards [h1] with y hy
    rw [Pi.smul_apply, hy, Pi.zero_apply, smul_zero]
  variance k _ := by
    have h1 := condExp_increment_sq hb hc0 hc1 S hf hB k
    have h2 : (fun y => (r * (∫ z, f z ∂localState b c S y (k + 1) - ∫ z, f z ∂(S : Measure E)) -
        r * (∫ z, f z ∂localState b c S y k - ∫ z, f z ∂(S : Measure E))) ^ 2) =
          (r ^ 2) • fun y => ‖∫ z, f z ∂localState b c S y (k + 1) -
            ∫ z, f z ∂localState b c S y k‖ ^ 2 := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    rw [h2]
    refine (condExp_smul (r ^ 2) _ _).trans ?_
    filter_upwards [h1] with y hy
    rw [Pi.smul_apply, hy, smul_eq_mul]

end Row

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {E : Type u} [MeasurableSpace E]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p] (hΦ : StronglyMeasurable Φ)
  (hB : ∀ y, ‖Φ y‖ ≤ B)
include hΦ hB

 
theorem abs_featureVariance_inner_sub_le {q : Measure E} [IsProbabilityMeasure q] {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : traceNorm (featureCovariance q Φ - featureCovariance p Φ) ≤ ENNReal.ofReal ε) (u : H) :
    |featureVariance q (fun z => ⟪u, Φ z⟫) - featureVariance p (fun z => ⟪u, Φ z⟫)| ≤
      ε * ‖u‖ * ‖u‖ := by
  rw [← featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB q),
    ← featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB p), ← inner_sub_left,
    ← Real.norm_eq_abs]
  exact ((traceNorm_le_ofReal_iff hε).mp h).coeff u u

variable [StandardBorelSpace E] [Nonempty E] {α c : ℝ} (hα : 0 ≤ α) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
  (hbm : ∀ n, b n = α + m n) (S : ℕ → ProbabilityMeasure E)
  (hS : Tendsto (fun n => ∫ z, Φ z ∂(S n : Measure E)) atTop (𝓝 (∫ z, Φ z ∂p)))
  (hC : Tendsto (fun n => traceNorm (featureCovariance (S n : Measure E) Φ -
    featureCovariance p Φ)) atTop (𝓝 0))
include hα hm hbm hS hC



theorem tendsto_measure_sum_variance (u : H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => processLaw (hb n) hc0 hc1 (S n) {y | ε ≤
      |∑ k ∈ range (m n ^ 2), √(m n : ℝ) ^ 2 * ((c / (b n + k + 1)) ^ 2 *
        featureVariance (localState (b n) c (S n) y k) fun z => ⟪u, Φ z⟫) -
          c ^ 2 * featureVariance p fun z => ⟪u, Φ z⟫|}) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hbt : Tendsto b atTop atTop :=
    (tendsto_atTop_add_const_left _ α hr).congr fun n => (hbm n).symm
  set V := featureVariance p fun z => ⟪u, Φ z⟫ with hV
  set A : ℕ → ℝ := fun n => (m n : ℝ) * ∑ k ∈ range (m n ^ 2), (c / (b n + k + 1)) ^ 2 with hA
  have hA1 : Tendsto A atTop (𝓝 (c ^ 2)) := by
    simp only [hA, hbm]
    exact tendsto_mul_sum_gain_sq hα c hm
  have hA0 (n : ℕ) : 0 ≤ A n :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hAle (n : ℕ) : A n ≤ c ^ 2 := by
    have h1 := ((summable_sq_process (hb n) c).sum_le_tsum (range (m n ^ 2))
      fun _ _ => sq_nonneg _).trans (tsum_sq_process_le (hb n) c)
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (hb n), mul_comm, hbm n]
    nlinarith [mul_nonneg (sq_nonneg c) hα]
  set δ := ε / (2 * ((c ^ 2 + 1) * (‖u‖ * ‖u‖ + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have h2 : Tendsto (fun n => |A n - c ^ 2| * |V|) atTop (𝓝 0) := by
    have h3 := ((hA1.sub_const (c ^ 2)).abs).mul_const |V|
    rwa [sub_self, abs_zero, zero_mul] at h3
  have h4 := tendsto_measure_exists_traceNorm hΦ hB hc0 hc1 hb hbt S hS hC
    (ENNReal.ofReal_pos.2 hδ0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h2.eventually_lt_const (half_pos hε)] with n hn
  refine measure_mono fun y hy => ?_
  by_contra hcon
  have hcon' (k : ℕ) : traceNorm (featureCovariance (localState (b n) c (S n) y k) Φ -
      featureCovariance p Φ) < ENNReal.ofReal δ := by
    by_contra h5
    exact hcon ⟨k, not_lt.1 h5⟩
  rw [Set.mem_ofPred_eq] at hy
  refine absurd hy (not_le.2 ?_)
  have h5 : ∑ k ∈ range (m n ^ 2), √(m n : ℝ) ^ 2 * ((c / (b n + k + 1)) ^ 2 *
      featureVariance (localState (b n) c (S n) y k) fun z => ⟪u, Φ z⟫) - c ^ 2 * V =
        ∑ k ∈ range (m n ^ 2), (m n : ℝ) * (c / (b n + k + 1)) ^ 2 *
          (featureVariance (localState (b n) c (S n) y k) (fun z => ⟪u, Φ z⟫) - V) +
            (A n - c ^ 2) * V := by
    simp only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m n)), mul_sub, sum_sub_distrib, hA,
      sub_mul, ← sum_mul, ← mul_sum, mul_assoc]
    ring
  rw [h5]
  have h6 : |∑ k ∈ range (m n ^ 2), (m n : ℝ) * (c / (b n + k + 1)) ^ 2 *
      (featureVariance (localState (b n) c (S n) y k) (fun z => ⟪u, Φ z⟫) - V)| ≤
        A n * (δ * ‖u‖ * ‖u‖) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hA]
    beta_reduce
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have hq := isProbabilityMeasure_localState (z := y) (S₀ := (S n : Measure E)) (hb n) hc0 hc1 k
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (abs_featureVariance_inner_sub_le hΦ hB hδ0.le (hcon' k).le u) (by positivity)
  have h7 : A n * (δ * ‖u‖ * ‖u‖) ≤ ε / 2 := by
    have h8 : c ^ 2 * (‖u‖ * ‖u‖) ≤ (c ^ 2 + 1) * (‖u‖ * ‖u‖ + 1) := by
      nlinarith [sq_nonneg c, mul_nonneg (norm_nonneg u) (norm_nonneg u)]
    have h9 : 0 < (c ^ 2 + 1) * (‖u‖ * ‖u‖ + 1) := by positivity
    calc A n * (δ * ‖u‖ * ‖u‖) ≤ c ^ 2 * (δ * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_right (hAle n) (by positivity)
      _ = δ * (c ^ 2 * (‖u‖ * ‖u‖)) := by ring
      _ ≤ δ * ((c ^ 2 + 1) * (‖u‖ * ‖u‖ + 1)) := mul_le_mul_of_nonneg_left h8 hδ0.le
      _ = ε / 2 := by
          rw [hδ]
          field_simp
  calc _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h6.trans h7) (by rwa [abs_mul])
    _ = ε := add_halves ε



theorem tendsto_truncated_process (u : H) :
    Tendsto (fun n => ((processLaw (hb n) hc0 hc1 (S n)).map fun y =>
      √(m n : ℝ) * (∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y (m n ^ 2) -
        ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (c ^ 2 * featureVariance p fun z => ⟪u, Φ z⟫).toNNReal
        ).toProbabilityMeasure) := by
  have hr : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hf : StronglyMeasurable fun z => ⟪u, Φ z⟫ := stronglyMeasurable_const.inner hΦ
  have hfB (z : E) : ‖⟪u, Φ z⟫‖ ≤ ‖u‖ * B :=
    (norm_inner_le_norm u (Φ z)).trans (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg u))
  have hB0 : 0 ≤ ‖u‖ * B := (norm_nonneg _).trans (hfB (Classical.arbitrary E))
  have hV0 : 0 ≤ c ^ 2 * featureVariance p fun z => ⟪u, Φ z⟫ :=
    mul_nonneg (sq_nonneg _) (featureVariance_nonneg hf hfB p)
  refine tendsto_martingaleRow_gaussianReal (M := c ^ 2 * (‖u‖ * B) ^ 2)
    (fun n => martingaleRow_process (hb n) hc0 hc1 (S n) hf hfB (Real.sqrt_nonneg _) (m n ^ 2))
    (fun n => ?_) ?_ (fun n => ae_of_all _ fun y => ?_) fun ε hε => ?_
  · have h1 := hb n
    positivity
  · have h1 : Tendsto (fun n => (√(m n : ℝ))⁻¹ * (c * (2 * (‖u‖ * B)))) atTop (𝓝 0) := by
      have h2 := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)).mul_const
        (c * (2 * (‖u‖ * B))))
      rwa [zero_mul] at h2
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h1
    · have h2 := hb n
      positivity
    · filter_upwards [hm.eventually_gt_atTop 0] with n hn
      have h0 : (0 : ℝ) < m n := Nat.cast_pos.2 hn
      have h3 : 0 < √(m n : ℝ) := Real.sqrt_pos.2 h0
      have h4 : √(m n : ℝ) * √(m n : ℝ) = m n := Real.mul_self_sqrt h0.le
      have h5 : 0 < b n + 1 := by linarith [hb n]
      have h6 : (√(m n : ℝ))⁻¹ * m n = √(m n : ℝ) := by
        rw [inv_mul_eq_div, div_eq_iff h3.ne', h4]
      rw [mul_div_assoc', div_le_iff₀ h5]
      calc √(m n : ℝ) * (c * (2 * (‖u‖ * B)))
          = (√(m n : ℝ))⁻¹ * (c * (2 * (‖u‖ * B))) * m n := by rw [mul_right_comm, h6]
        _ ≤ (√(m n : ℝ))⁻¹ * (c * (2 * (‖u‖ * B))) * (b n + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hbm n]
            linarith
  · have h1 (k : ℕ) : featureVariance (localState (b n) c (S n) y k) (fun z => ⟪u, Φ z⟫) ≤
        (‖u‖ * B) ^ 2 := by
      have hq := isProbabilityMeasure_localState (z := y) (S₀ := (S n : Measure E)) (hb n) hc0 hc1 k
      exact featureVariance_le hfB _
    have h2 := ((summable_sq_process (hb n) c).sum_le_tsum (range (m n ^ 2))
      fun _ _ => sq_nonneg _).trans (tsum_sq_process_le (hb n) c)
    calc ∑ k ∈ range (m n ^ 2), √(m n : ℝ) ^ 2 * ((c / (b n + k + 1)) ^ 2 *
          featureVariance (localState (b n) c (S n) y k) fun z => ⟪u, Φ z⟫)
        ≤ ∑ k ∈ range (m n ^ 2), √(m n : ℝ) ^ 2 * ((c / (b n + k + 1)) ^ 2 * (‖u‖ * B) ^ 2) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (h1 k) (sq_nonneg _)) (sq_nonneg _)
      _ = (m n : ℝ) * (∑ k ∈ range (m n ^ 2), (c / (b n + k + 1)) ^ 2) * (‖u‖ * B) ^ 2 := by
          rw [← mul_sum, ← sum_mul, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
      _ ≤ c ^ 2 * (‖u‖ * B) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
          rw [mul_div_assoc', div_le_iff₀ (hb n), mul_comm, hbm n]
          nlinarith [mul_nonneg (sq_nonneg c) hα]
  · rw [Real.coe_toNNReal _ hV0]
    exact tendsto_measure_sum_variance hΦ hB hα hc0 hc1 hm hb hbm S hS hC u hε

end Limit

end CovarianceLoss.CellStreams
