import CovarianceLoss.SpectralCollapse.FreezeSchedule
import CovarianceLoss.SpectralCollapse.GainAsymptotics
import CovarianceLoss.SpectralCollapse.StepBenchmark












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

theorem tendsto_inv_sqrt_mul {x m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n)
    (h : Tendsto (fun n => m n ^ 2 / x n) atTop (𝓝 0)) :
    Tendsto (fun n => (√(x n))⁻¹ * m n) atTop (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun n => ?_
  rw [Function.comp_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hm n), div_eq_inv_mul]

namespace StepWeights

variable {w : StepWeights} {a g C : ℝ}

 
theorem isRegular_of_harmonic (hC : ∀ i, w i ≤ C / (i + 1)) {τ : ℝ} (hτ : 0 < τ)
    (h : Tendsto (fun n : ℕ => n * w.tailFactor n) atTop (𝓝 τ)) : w.IsRegular := by
  have hC0 : 0 ≤ C := by simpa using (w.nonneg 0).trans (hC 0)
  have hT : Tendsto (fun n : ℕ => n * w.tailSum n) atTop (𝓝 τ) := by
    have h1 : Tendsto (fun n : ℕ => n * w.tailFactor n - n * w.tailSum n) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C ^ 4))
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact abs_mul_tailFactor_sub_le hC hn
    have h2 := h.sub h1
    rw [sub_zero] at h2
    exact h2.congr fun n => by ring
  have hsum (n : ℕ) : Summable fun k => w (n + k) ^ 2 := by
    have h1 : Summable fun k => w k ^ 2 := by
      refine (summable_nat_add_iff 1).1 ((tailSum_le_of_harmonic hC one_pos).1.congr fun k => ?_)
      rw [add_comm]
    exact ((summable_nat_add_iff n).2 h1).congr fun k => by rw [add_comm]
  refine ⟨by simpa using hsum 0, fun n => ?_, fun n => C / (n + 1), fun n k => ?_, ?_⟩
  · obtain ⟨N, hN1, hN2⟩ := ((hT.eventually_const_lt hτ).and (eventually_ge_atTop n)).exists
    have h1 : 0 < w.tailSum N := by
      by_contra hc
      exact absurd hN1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg (not_lt.1 hc)))
    refine h1.trans_le ?_
    have h2 := (hsum n).sum_add_tsum_nat_add (N - n)
    rw [tailSum, tailSum, ← h2]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _) (le_of_eq ?_)
    exact tsum_congr fun k => by rw [show n + (k + (N - n)) = N + k by lia]
  · refine (hC _).trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · refine tendsto_inv_sqrt_mul (fun n => by positivity) ?_
    have h1 : Tendsto (fun n : ℕ => C ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := h1.div hT hτ.ne'
    rw [zero_div] at h2
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (sq_nonneg _) (w.tailSum_nonneg n)) ?_ h2
    filter_upwards [hT.eventually_const_lt hτ, eventually_gt_atTop 0] with n hn hn'
    have h3 : (0 : ℝ) < n := by exact_mod_cast hn'
    have h4 : 0 < w.tailSum n := pos_of_mul_pos_right hn h3.le
    simp only [Pi.div_apply]
    rw [div_div, div_pow, div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) ?_
    nlinarith [mul_nonneg h4.le h3.le]

 
theorem drawWeight_le {m : ℕ → ℝ} (h0 : ∀ n, w n ≤ m (n + 1))
    (h1 : ∀ n, (1 - w n) * m n ≤ m (n + 1)) : ∀ n, ∀ k < n, w.drawWeight n k ≤ m n
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, k, hk => by
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with h | rfl
    · rw [w.drawWeight_succ h]
      exact (mul_le_mul_of_nonneg_left (drawWeight_le h0 h1 n k h)
        (sub_nonneg.2 (w.le_one n))).trans (h1 n)
    · rw [w.drawWeight_self]
      exact h0 k

theorem isSamplingRegular_of_le {m : ℕ → ℝ} (h0 : ∀ n, 0 ≤ m n)
    (hm : ∀ n, ∀ k < n, w.drawWeight n k ≤ m n)
    (h : Tendsto (fun n => m n ^ 2 / w.sampleFactor n) atTop (𝓝 0)) : w.IsSamplingRegular :=
  ⟨m, hm, tendsto_inv_sqrt_mul h0 h⟩

section Gain

 
theorem gain_drawWeight_le (ha : 0 ≤ a) (h0 : 0 ≤ g) (hw : ∀ i, w i = g / (a + i + 1)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρg : ρ ≤ g) (n : ℕ) (k : ℕ) (hk : k < n) :
    w.drawWeight n k ≤ 2 * g * (a + n + 1) ^ (-ρ) := by
  refine drawWeight_le (m := fun n => 2 * g * (a + n + 1) ^ (-ρ)) (fun n => ?_) (fun n => ?_) n k hk
  · have h1 : (0 : ℝ) < a + n + 1 := by positivity
    rw [hw]
    push_cast
    have h2 : (a + (n + 1) + 1 : ℝ) ^ ρ ≤ 2 * (a + n + 1) := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)]) hρ1).trans ?_
      rw [Real.rpow_one]
      linarith [n.cast_nonneg (α := ℝ)]
    have h3 : (0 : ℝ) < (a + (n + 1) + 1) ^ ρ := by positivity
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ h1 h3]
    nlinarith
  · have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 : (a + n + 1 + 1 : ℝ) ^ ρ ≤ (a + n + 1) ^ ρ * Real.exp (ρ / (a + n + 1)) := by
      have h3 : (a + n + 1 + 1 : ℝ) = (a + n + 1) * (1 + 1 / (a + n + 1)) := by field_simp
      rw [h3, Real.mul_rpow h1.le (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 : 1 + 1 / (a + n + 1) ≤ Real.exp (1 / (a + n + 1)) := by
        linarith [Real.add_one_le_exp (1 / (a + n + 1))]
      refine (Real.rpow_le_rpow (by positivity) h4 hρ0).trans (le_of_eq ?_)
      rw [← Real.exp_mul]
      congr 1
      ring
    have h5 : (1 - w n) * (a + n + 1 + 1) ^ ρ ≤ (a + n + 1) ^ ρ := by
      have h6 : 1 - w n ≤ Real.exp (-(ρ / (a + n + 1))) := by
        refine (Real.one_sub_le_exp_neg _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        rw [hw]
        exact div_le_div_of_nonneg_right hρg h1.le
      calc (1 - w n) * (a + n + 1 + 1) ^ ρ
          ≤ Real.exp (-(ρ / (a + n + 1))) * ((a + n + 1) ^ ρ * Real.exp (ρ / (a + n + 1))) :=
            mul_le_mul h6 h2 (by positivity) (Real.exp_pos _).le
        _ = (a + n + 1) ^ ρ * (Real.exp (-(ρ / (a + n + 1))) * Real.exp (ρ / (a + n + 1))) := by
            ring
        _ = (a + n + 1) ^ ρ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h7 : (0 : ℝ) < (a + n + 1 + 1) ^ ρ := by positivity
    have h8 : (0 : ℝ) < (a + n + 1) ^ ρ := by positivity
    push_cast
    rw [← add_assoc a (n : ℝ) 1, Real.rpow_neg h1.le, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ h8 h7]
    nlinarith [mul_le_mul_of_nonneg_left h5 h0]

theorem gain_le_harmonic (ha : 0 ≤ a) (h0 : 0 ≤ g) (hw : ∀ i, w i = g / (a + i + 1)) (i : ℕ) :
    w i ≤ g / (i + 1) := by
  rw [hw]
  exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith)

theorem gain_isRegular (ha : 0 ≤ a) (h0 : 0 < g) (hw : ∀ i, w i = g / (a + i + 1)) :
    w.IsRegular :=
  isRegular_of_harmonic (gain_le_harmonic ha h0.le hw) (pow_pos h0 2)
    (tendsto_mul_tailFactor_gain ha hw)

theorem tendsto_mul_rpow_neg (ha : 0 ≤ a) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => (n : ℝ) * (a + n + 1) ^ (-r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => a + n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h2 := (tendsto_rpow_neg_atTop (sub_pos.2 hr)).comp h1
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
  have h3 : (0 : ℝ) < a + n + 1 := by positivity
  rw [Function.comp_apply, show -(r - 1) = 1 + -r by ring, Real.rpow_add h3, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem gain_isSamplingRegular (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1)) :
    w.IsSamplingRegular := by
  have h0 : 0 < g := by linarith
  set ρ := min g 1 with hρ
  have hρ1 : 1 / 2 < ρ := lt_min hg (by norm_num)
  refine isSamplingRegular_of_le (m := fun n => 2 * g * (a + n + 1) ^ (-ρ))
    (fun n => by positivity) (gain_drawWeight_le ha.le h0.le hw (by linarith) (min_le_right _ _)
      (min_le_left _ _)) ?_
  have h1 := ((tendsto_mul_rpow_neg ha.le (r := 2 * ρ) (by linarith)).const_mul
    (4 * g ^ 2)).div (tendsto_mul_sampleFactor_gain ha hg hw)
      (div_pos (pow_pos h0 2) (by linarith)).ne'
  rw [mul_zero, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < a + n + 1 := by positivity
  have h4 : ((a + n + 1 : ℝ) ^ (-ρ)) ^ 2 = (a + n + 1) ^ (-(2 * ρ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    congr 1
    push_cast
    ring
  simp only [Pi.div_apply]
  rw [mul_pow, h4, show 4 * g ^ 2 * ((n : ℝ) * (a + n + 1) ^ (-(2 * ρ))) =
    n * ((2 * g) ^ 2 * (a + n + 1) ^ (-(2 * ρ))) by ring, mul_div_mul_left _ _ h2.ne']

theorem critical_isSamplingRegular (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    w.IsSamplingRegular := by
  refine isSamplingRegular_of_le (m := fun n => 2 * (1 / 2) * (a + n + 1) ^ (-(1 / 2 : ℝ)))
    (fun n => by positivity) (gain_drawWeight_le ha.le (by norm_num) hw (by norm_num) (by norm_num)
      le_rfl) ?_
  have hlog : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_natCast
  have h1 := hlog.div (tendsto_critical_sampleFactor ha hw) (by norm_num)
  rw [zero_div] at h1
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sq_nonneg _) (w.sampleFactor_mem n).1) ?_ h1
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h2 : (1 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < a + n + 1 := by positivity
  have h4 : ((a + n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (a + n + 1)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    norm_num
    exact Real.rpow_neg_one _
  have h5 : 0 < Real.log n := Real.log_pos h2
  have h6 : (Real.log n)⁻¹ / (n * w.sampleFactor n / Real.log n) =
      (n : ℝ)⁻¹ / w.sampleFactor n := by
    rw [div_div_eq_mul_div, inv_mul_cancel₀ h5.ne', ← div_div, one_div]
  simp only [Pi.div_apply]
  rw [h6, show (2 * (1 / 2) : ℝ) = 1 by norm_num, one_mul, h4]
  refine div_le_div_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
    (w.sampleFactor_mem n).1

end Gain

section Sparse

variable {u : ℕ → ℝ}

 
theorem sum_div_eq (ha : 0 < a) (u : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, u j / (a + j) = (∑ i ∈ range n, u i) / (a + n) +
      ∑ j ∈ range n, (∑ i ∈ range (j + 1), u i) / ((a + j) * (a + j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (a + n : ℝ) ≠ 0 := by positivity
    have h2 : (a + n + 1 : ℝ) ≠ 0 := by positivity
    rw [sum_range_succ, ih, sum_range_succ (fun j => (∑ i ∈ range (j + 1), u i) /
      ((a + j) * (a + j + 1))), sum_range_succ u n]
    push_cast
    rw [← add_assoc a (n : ℝ) 1]
    field_simp
    ring

 
theorem exists_sum_div_le (ha : 0 < a) (h1 : ∀ i, u i ≤ 1)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ n : ℕ, ∑ j ∈ range n, u j / (a + j) ≤ η * Real.log n + K := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_le_const hη)
  have hU (n : ℕ) : ∑ i ∈ range n, u i ≤ η * n + N := by
    rcases le_total N n with hn | hn
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have h2 := hN n hn
        rw [div_le_iff₀ (by exact_mod_cast hn0)] at h2
        linarith [N.cast_nonneg (α := ℝ)]
    · calc ∑ i ∈ range n, u i ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => h1 i
        _ = n := by simp
        _ ≤ N := by exact_mod_cast hn
        _ ≤ η * n + N := le_add_of_nonneg_left (by positivity)
  have htel (n : ℕ) : ∑ j ∈ range n, 1 / ((a + j) * (a + j + 1)) = 1 / a - 1 / (a + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : (a + n : ℝ) ≠ 0 := by positivity
      have h3 : (a + n + 1 : ℝ) ≠ 0 := by positivity
      rw [sum_range_succ, ih]
      push_cast
      rw [← add_assoc a (n : ℝ) 1]
      field_simp
      ring
  refine ⟨η + N / a + η * 1 + (η + N) * (1 / a), fun n => ?_⟩
  rw [sum_div_eq ha]
  have h2 : (∑ i ∈ range n, u i) / (a + n) ≤ η + N / a := by
    have h3 : (0 : ℝ) < a + n := by positivity
    rw [div_le_iff₀ h3]
    refine (hU n).trans ?_
    have h4 : N / a * (a + n) = N + N / a * n := by field_simp
    rw [add_mul, h4]
    nlinarith [mul_nonneg hη.le ha.le, mul_nonneg (div_nonneg N.cast_nonneg ha.le)
      (n.cast_nonneg (α := ℝ))]
  have h3 : ∑ j ∈ range n, (∑ i ∈ range (j + 1), u i) / ((a + j) * (a + j + 1)) ≤
      η * (1 + Real.log n) + (η + N) * (1 / a) := by
    have h4 (j : ℕ) : (∑ i ∈ range (j + 1), u i) / ((a + j) * (a + j + 1)) ≤
        η * (a + j + 1)⁻¹ + (η + N) * (1 / ((a + j) * (a + j + 1))) := by
      have h5 : (0 : ℝ) < a + j := by positivity
      have h6 := hU (j + 1)
      push_cast at h6
      rw [div_le_iff₀ (by positivity)]
      have h7 : (η * (a + j + 1)⁻¹ + (η + N) * (1 / ((a + j) * (a + j + 1)))) *
          ((a + j) * (a + j + 1)) = η * (a + j) + (η + N) := by field_simp
      rw [h7]
      nlinarith [mul_pos hη ha]
    refine (sum_le_sum fun j _ => h4 j).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, htel]
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_one_add_log ha.le n) hη.le)
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  linarith

variable (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
  (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0))
include hu

theorem sparse_isRegular : (ofRefresh ha.le u h0 h1).IsRegular :=
  isRegular_of_harmonic (ofRefresh_le_harmonic ha.le h0 h1) one_pos
    (tendsto_mul_tailFactor_one ha.le h0 h1 hu)

theorem sparse_isSamplingRegular : (ofRefresh ha.le u h0 h1).IsSamplingRegular := by
  obtain ⟨K, hK⟩ := exists_sum_div_le ha h1 hu (η := 1 / 8) (by norm_num)
  set G : ℕ → ℝ := fun n => ∑ j ∈ range n, u j / (a + j) with hG
  have hG0 (n : ℕ) : 0 ≤ G n := sum_nonneg fun j _ => div_nonneg (h0 j) (by positivity)
  have hm := drawWeight_le (w := ofRefresh ha.le u h0 h1) (m := fun n => Real.exp (G n) / (a + n))
    (fun n => by
      rw [ofRefresh_apply]
      push_cast
      rw [← add_assoc a (n : ℝ) 1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (sub_le_self _ (h0 n)).trans (Real.one_le_exp (hG0 _)))
    (fun n => by
      have h2 : (0 : ℝ) < a + n := by positivity
      have h3 : (0 : ℝ) < a + n + 1 := by positivity
      have h4 : (1 - ofRefresh ha.le u h0 h1 n) * (Real.exp (G n) / (a + n)) =
          (1 + u n / (a + n)) * Real.exp (G n) / (a + n + 1) := by
        rw [ofRefresh_apply]
        field_simp
        ring
      rw [h4]
      push_cast
      rw [← add_assoc a (n : ℝ) 1]
      refine div_le_div_of_nonneg_right ?_ h3.le
      have h5 : G (n + 1) = u n / (a + n) + G n := by
        rw [hG]
        simp only
        rw [sum_range_succ, add_comm]
      rw [h5, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (u n / (a + n))])
  refine isSamplingRegular_of_le (fun n => by positivity) hm ?_
  have h2 : Tendsto (fun n : ℕ => Real.exp (2 * K) * (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
    have h3 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (Real.exp (2 * K))
    rwa [mul_zero] at h3
  have h3 := h2.div (tendsto_mul_sampleFactor_one ha.le h0 h1 ha hu) one_ne_zero
  rw [zero_div] at h3
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sq_nonneg _) (StepWeights.sampleFactor_mem _ n).1) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ (StepWeights.sampleFactor_mem _ n).1
  have h5 : Real.exp (G n) ≤ Real.exp K * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos h4, ← Real.exp_add]
    refine Real.exp_le_exp.2 ((hK n).trans (le_of_eq ?_))
    ring
  have h6 : (Real.exp K * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 =
      Real.exp (2 * K) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)),
      ← Real.rpow_mul h4.le]
    norm_num
  have h7 : (n : ℝ) ^ (1 / 4 : ℝ) = n * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add h4]
    norm_num
  calc (Real.exp (G n) / (a + n)) ^ 2 ≤ (Real.exp (G n) / n) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le h4 (by linarith)
    _ ≤ (Real.exp K * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / n ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h5 2) (by positivity)
    _ = Real.exp (2 * K) * (n : ℝ) ^ (-(3 / 4 : ℝ)) / n := by
        rw [h6, h7]
        field_simp

end Sparse

end StepWeights

end CovarianceLoss.SpectralCollapse
