import CovarianceLoss.FixedKernel.PartitionExample
import CovarianceLoss.GaussianInterval.PowerLaw

















namespace CovarianceLoss.GeneralGains

open Filter Finset
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval
open scoped Topology



theorem tendsto_tail_div {a x : ℕ → ℝ} {L : ℝ} (hx : ∀ n, x (n + 1) < x n)
    (hx0 : Tendsto x atTop (𝓝 0))
    (h : Tendsto (fun n => a n / (x n - x (n + 1))) atTop (𝓝 L)) :
    Summable a ∧ Tendsto (fun n => (∑' k, a (n + k)) / x n) atTop (𝓝 L) := by
  have hanti : StrictAnti x := strictAnti_nat_of_succ_lt hx
  have hpos (n : ℕ) : 0 < x n := (hanti.antitone.le_of_tendsto hx0 (n + 1)).trans_lt (hx n)
  have hs (n : ℕ) : HasSum (fun k => x (n + k) - x (n + k + 1)) (x n) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sub_nonneg.2 (hx _).le]
    have h1 (K : ℕ) : ∑ k ∈ range K, (x (n + k) - x (n + k + 1)) = x n - x (n + K) :=
      sum_range_sub' (fun k => x (n + k)) K
    simp only [h1]
    have h2 := (hx0.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K n) tendsto_id)).const_sub
      (x n)
    simpa using h2
  have key (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ k, N ≤ k →
      |a k - L * (x k - x (k + 1))| ≤ ε * (x k - x (k + 1)) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) ε hε
    refine ⟨N, fun k hk => ?_⟩
    have h1 : 0 < x k - x (k + 1) := sub_pos.2 (hx k)
    have h2 := (hN k hk).le
    rw [Real.dist_eq, ← mul_le_mul_iff_of_pos_right h1, ← abs_of_pos h1, ← abs_mul, sub_mul,
      abs_of_pos h1, div_mul_cancel₀ _ h1.ne'] at h2
    exact h2
  have hsum : Summable a := by
    obtain ⟨N, hN⟩ := key 1 one_pos
    have h0 := hs 0
    simp only [zero_add] at h0
    refine Summable.of_norm_bounded_eventually_nat (h0.summable.mul_left (|L| + 1)) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have h1 : 0 < x k - x (k + 1) := sub_pos.2 (hx k)
    have h2 := hN k hk
    have h3 : |L * (x k - x (k + 1))| = |L| * (x k - x (k + 1)) := by rw [abs_mul, abs_of_pos h1]
    have h4 := abs_sub_abs_le_abs_sub (a k) (L * (x k - x (k + 1)))
    rw [Real.norm_eq_abs, add_mul]
    linarith
  refine ⟨hsum, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : Summable fun k => a (n + k) := by
    simpa only [add_comm n] using (summable_nat_add_iff n).2 hsum
  have h2 : ∑' k, a (n + k) - L * x n =
      ∑' k, (a (n + k) - L * (x (n + k) - x (n + k + 1))) := by
    rw [h1.tsum_sub ((hs n).summable.mul_left L), tsum_mul_left, (hs n).tsum_eq]
  have h3 : |∑' k, a (n + k) - L * x n| ≤ ε / 2 * x n := by
    rw [h2]
    have h4 := tsum_of_norm_bounded ((hs n).mul_left (ε / 2))
      (f := fun k => a (n + k) - L * (x (n + k) - x (n + k + 1)))
      fun k => hN (n + k) (hn.trans (Nat.le_add_right n k))
    exact h4
  rw [Real.dist_eq, div_sub' (hpos n).ne', abs_div, abs_of_pos (hpos n), div_lt_iff₀ (hpos n),
    mul_comm (x n)]
  exact h3.trans_lt (mul_lt_mul_of_pos_right (by linarith) (hpos n))

 
theorem tendsto_ratio_rpow (s : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ s) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n + 2)) ^ s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ s) atTop (𝓝 1) := by
    simpa using h1.rpow_const (p := s) (Or.inl one_ne_zero)
  refine ⟨h2, ((tendsto_add_atTop_iff_nat 1).2 h2).congr fun n => ?_⟩
  push_cast
  ring_nf

 
noncomputable def tailSq (q : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, (1 - q (n + k)) ^ 2

 
noncomputable def norming (q : ℕ → ℝ) (n : ℕ) : ℝ := (√(tailSq q n))⁻¹

 
structure GainConditions (q : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < q n
  lt_one : ∀ n, q n < 1
  summable : Summable fun n => (1 - q n) ^ 2
  negligible : Tendsto (fun n => norming q n * ⨆ k, (1 - q (n + k - 1))) atTop (𝓝 0)

section

variable {q : ℕ → ℝ}

theorem summable_tail (h : Summable fun n => (1 - q n) ^ 2) (n : ℕ) :
    Summable fun k => (1 - q (n + k)) ^ 2 := by
  simpa only [add_comm n] using (summable_nat_add_iff n).2 h

theorem tailSq_pos (h : Summable fun n => (1 - q n) ^ 2) (h1 : ∀ n, q n < 1) (n : ℕ) :
    0 < tailSq q n :=
  (summable_tail h n).tsum_pos (fun _ => sq_nonneg _) 0 (pow_pos (sub_pos.2 (h1 _)) 2)

theorem norming_nonneg (q : ℕ → ℝ) (n : ℕ) : 0 ≤ norming q n := inv_nonneg.2 (Real.sqrt_nonneg _)

 
theorem norming_sq_mul_tailSq (h : Summable fun n => (1 - q n) ^ 2) (h1 : ∀ n, q n < 1) (n : ℕ) :
    norming q n ^ 2 * tailSq q n = 1 := by
  have h2 := tailSq_pos h h1 n
  rw [norming, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']

 
theorem GainConditions.norming_mul_le (h : GainConditions q) (n k : ℕ) :
    norming q n * (1 - q (n + k)) ≤ norming q n * ⨆ k, (1 - q (n + k - 1)) := by
  refine mul_le_mul_of_nonneg_left ?_ (norming_nonneg q n)
  have h1 : BddAbove (Set.range fun k => 1 - q (n + k - 1)) :=
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      linarith [h.pos (n + k - 1)]⟩
  exact le_ciSup h1 (k + 1)

end

section Power

variable {q : ℕ → ℝ} {b c : ℝ}

 
theorem tendsto_succ_rpow_mul (h : GainCondition q b c) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ b * (1 - q n)) atTop (𝓝 c) := by
  have h1 := h.2.2.div (tendsto_ratio_rpow b).1 one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hn' b).ne'
  have h3 : ((n : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by linarith) b).ne'
  simp only [Pi.div_apply]
  rw [Real.div_rpow hn'.le (by linarith)]
  field_simp



theorem tendsto_rpow_mul_tailSq (h : GainCondition q b c) :
    (Summable fun n => (1 - q n) ^ 2) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * b - 1) * tailSq q n) atTop
        (𝓝 (c ^ 2 / (2 * b - 1))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * b - 1 := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith [h.1]
  have hb : b * 2 = 1 + s := by linarith
  set x : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-s) with hx
  have hx1 (n : ℕ) : x (n + 1) = ((n : ℝ) + 1 + 1) ^ (-s) := by
    rw [hx]
    push_cast
    rfl
  have hp (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlow (n : ℕ) := mul_rpow_le_rpow_neg_sub hs0.le (hp n)
  have hupp (n : ℕ) := rpow_neg_sub_le hs0.le (hp n)
  have hlt (n : ℕ) : x (n + 1) < x n := by
    rw [hx1]
    have h1 : 0 < s * ((n : ℝ) + 1 + 1) ^ (-(1 + s)) :=
      mul_pos hs0 (Real.rpow_pos_of_pos (by positivity) _)
    linarith [hlow n]
  have hx0 : Tendsto x atTop (𝓝 0) := (tendsto_rpow_neg_atTop hs0).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hd : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 + s) * (x n - x (n + 1))) atTop (𝓝 s) := by
    have h1 := (tendsto_ratio_rpow (1 + s)).2.const_mul s
    rw [mul_one] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
      fun n => ?_
    · have h2 := mul_le_mul_of_nonneg_left (hlow n) (Real.rpow_pos_of_pos (hp n) (1 + s)).le
      rw [hx1]
      refine le_trans (le_of_eq ?_) h2
      rw [Real.div_rpow (hp n).le (by positivity), Real.rpow_neg (by positivity),
        show (n : ℝ) + 1 + 1 = n + 2 by ring, div_eq_mul_inv]
      ring
    · have h2 := mul_le_mul_of_nonneg_left (hupp n) (Real.rpow_pos_of_pos (hp n) (1 + s)).le
      rw [hx1]
      refine h2.trans_eq ?_
      rw [Real.rpow_neg (hp n).le, mul_left_comm,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (hp n) _).ne', mul_one]
  have hr : Tendsto (fun n => (1 - q n) ^ 2 / (x n - x (n + 1))) atTop (𝓝 (c ^ 2 / s)) := by
    refine (((tendsto_succ_rpow_mul h).pow 2).div hd hs0.ne').congr fun n => ?_
    have h1 : ((n : ℝ) + 1) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos (hp n) _).ne'
    simp only [Pi.div_apply]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hp n).le, Nat.cast_ofNat, hb,
      mul_div_mul_left _ _ h1]
  obtain ⟨h1, h2⟩ := tendsto_tail_div hlt hx0 hr
  refine ⟨h1, ?_⟩
  rw [← hs]
  have h3 := h2.mul (tendsto_ratio_rpow s).1
  rw [mul_one] at h3
  refine h3.congr fun n => ?_
  rw [Real.div_rpow (Nat.cast_nonneg n) (hp n).le, hx]
  simp only
  rw [Real.rpow_neg (hp n).le, tailSq]
  have h4 : ((n : ℝ) + 1) ^ s ≠ 0 := (Real.rpow_pos_of_pos (hp n) _).ne'
  field_simp

 
theorem tendsto_div_norming (h : GainCondition q b c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (b - 1 / 2) / norming q n) atTop
      (𝓝 (c / √(2 * b - 1))) := by
  have h1 := ((Real.continuous_sqrt.tendsto _).comp (tendsto_rpow_mul_tailSq h).2)
  rw [Real.sqrt_div (sq_nonneg c), Real.sqrt_sq h.2.1.le] at h1
  refine h1.congr fun n => ?_
  have h2 : √((n : ℝ) ^ (2 * b - 1)) = (n : ℝ) ^ (b - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  rw [Function.comp_apply, Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _), h2, norming,
    div_inv_eq_mul]

 
theorem exists_gain_le (h : GainCondition q b c) (h1 : ∀ n, q n ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ n k, 1 - q (n + k) ≤ C * ((n : ℝ) + 1) ^ (-b) := by
  obtain ⟨C, hC⟩ := (tendsto_succ_rpow_mul h).bddAbove_range
  have h2 (n : ℕ) : ((n : ℝ) + 1) ^ b * (1 - q n) ≤ C := hC ⟨n, rfl⟩
  have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (sub_nonneg.2 (h1 0))).trans (h2 0)
  refine ⟨C, hC0, fun n k => ?_⟩
  have h3 : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
  have h4 : 1 - q (n + k) ≤ C * (((n + k : ℕ) : ℝ) + 1) ^ (-b) := by
    rw [Real.rpow_neg h3.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h3 b), mul_comm]
    exact h2 (n + k)
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [h.1])
  push_cast
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

 
theorem gainConditions_of_gainCondition (h : GainCondition q b c) (h0 : ∀ n, 0 < q n)
    (h1 : ∀ n, q n < 1) : GainConditions q := by
  refine ⟨h0, h1, (tendsto_rpow_mul_tailSq h).1, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  obtain ⟨C, hC0, hC⟩ := exists_gain_le h fun n => (h1 n).le
  have hd : Tendsto (fun n : ℕ => norming q (n + 1) * (C * ((n : ℝ) + 1) ^ (-b))) atTop (𝓝 0) := by
    have h2 := (tendsto_add_atTop_iff_nat 1).2 (tendsto_div_norming h)
    have h3 : c / √(2 * b - 1) ≠ 0 :=
      (div_pos h.2.1 (Real.sqrt_pos.2 (by linarith [h.1]))).ne'
    have h4 : Tendsto (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h5 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul C
      rwa [mul_zero] at h5
    have h5 := h4.div h2 h3
    rw [zero_div] at h5
    refine h5.congr fun n => ?_
    have h6 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h7 : ((n : ℝ) + 1) ^ (b - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos h6 _).ne'
    have h8 : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
        ((n : ℝ) + 1) ^ (-b) * ((n : ℝ) + 1) ^ (b - 1 / 2) := by
      rw [← Real.rpow_add h6]
      congr 1
      ring
    simp only [Pi.div_apply]
    push_cast
    rw [h8, div_div_eq_mul_div]
    field_simp
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hd
  · exact mul_nonneg (norming_nonneg q _) (Real.iSup_nonneg fun k => sub_nonneg.2 (h1 _).le)
  · refine mul_le_mul_of_nonneg_left (ciSup_le fun k => ?_) (norming_nonneg q _)
    have h2 := hC n k
    rwa [show n + 1 + k - 1 = n + k by omega]

end Power

end CovarianceLoss.GeneralGains
