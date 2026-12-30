import CovarianceLoss.Intervention.FutureLoss
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section Tail

 
noncomputable def dyadicTail (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' r : ℕ, (1 / 2 : ℝ) ^ r * (m (2 ^ (r + 1) * n) / ((2 ^ (r + 1) * n : ℕ) : ℝ))

variable {m : ℕ → ℝ} {n : ℕ} {b : ℝ}

theorem le_two_pow_mul (r n : ℕ) : n ≤ 2 ^ (r + 1) * n :=
  Nat.le_mul_of_pos_left n (by positivity)

theorem summable_dyadicTail (hm0 : ∀ k, 0 ≤ m k) (hb : ∀ k, n ≤ k → m k / k ≤ b) :
    Summable fun r : ℕ => (1 / 2 : ℝ) ^ r * (m (2 ^ (r + 1) * n) / ((2 ^ (r + 1) * n : ℕ) : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun r => mul_nonneg (by positivity) (div_nonneg (hm0 _) (Nat.cast_nonneg _)))
    (fun r => mul_le_mul_of_nonneg_left (hb _ (le_two_pow_mul r n)) (by positivity))
    (summable_geometric_two.mul_right b)

theorem dyadicTail_nonneg (hm0 : ∀ k, 0 ≤ m k) : 0 ≤ dyadicTail m n :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (div_nonneg (hm0 _) (Nat.cast_nonneg _))

 
theorem dyadicTail_le (hm0 : ∀ k, 0 ≤ m k) (hb : ∀ k, n ≤ k → m k / k ≤ b) :
    dyadicTail m n ≤ 2 * b := by
  refine ((summable_dyadicTail hm0 hb).tsum_le_tsum
    (fun r => mul_le_mul_of_nonneg_left (hb _ (le_two_pow_mul r n)) (by positivity))
    (summable_geometric_two.mul_right b)).trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_geometric_two]

 
theorem le_dyadicTail (hm0 : ∀ k, 0 ≤ m k) (hb : ∀ k, n ≤ k → m k / k ≤ b) :
    m (2 * n) / ((2 * n : ℕ) : ℝ) ≤ dyadicTail m n := by
  have h := (summable_dyadicTail hm0 hb).le_tsum 0 fun r _ =>
    mul_nonneg (by positivity) (div_nonneg (hm0 _) (Nat.cast_nonneg _))
  simpa only [dyadicTail, pow_zero, one_mul, zero_add, pow_one] using h



theorem sum_div_sq_le_blocks {v : ℕ → ℝ} (h0 : ∀ k, 0 ≤ v k)
    (hv : ∀ K : ℕ, ∑ k ∈ range K, v k ≤ m (n + K)) (hn : 0 < n) (R : ℕ) :
    ∑ k ∈ range ((2 ^ R - 1) * n), v k / ((n : ℝ) + k) ^ 2 ≤
      ∑ r ∈ range R, m (2 ^ (r + 1) * n) / ((2 : ℝ) ^ r * n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction R with
  | zero => simp
  | succ R ih =>
    have h1 : (2 ^ R - 1) * n ≤ (2 ^ (R + 1) - 1) * n :=
      Nat.mul_le_mul_right n (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos R.le_succ) 1)
    have h2 : n + (2 ^ (R + 1) - 1) * n = 2 ^ (R + 1) * n := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (le_two_pow_mul R n)]
    rw [sum_range_succ, ← sum_range_add_sum_Ico _ h1]
    refine add_le_add ih ?_
    calc ∑ k ∈ Ico ((2 ^ R - 1) * n) ((2 ^ (R + 1) - 1) * n), v k / ((n : ℝ) + k) ^ 2
        ≤ ∑ k ∈ Ico ((2 ^ R - 1) * n) ((2 ^ (R + 1) - 1) * n), v k / ((2 : ℝ) ^ R * n) ^ 2 := by
          refine sum_le_sum fun k hk => div_le_div_of_nonneg_left (h0 k) (by positivity) ?_
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          have h3 : 2 ^ R * n ≤ n + k := by
            have h4 := (mem_Ico.1 hk).1
            have h5 : 2 ^ R * n = (2 ^ R - 1) * n + n := by
              rw [Nat.sub_mul, one_mul,
                Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (by positivity))]
            omega
          exact_mod_cast h3
      _ = (∑ k ∈ Ico ((2 ^ R - 1) * n) ((2 ^ (R + 1) - 1) * n), v k) / ((2 : ℝ) ^ R * n) ^ 2 :=
          (sum_div _ _ _).symm
      _ ≤ m (2 ^ (R + 1) * n) / ((2 : ℝ) ^ R * n) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [← h2]
          refine le_trans ?_ (hv _)
          rw [range_eq_Ico]
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le _))
            fun k _ _ => h0 k

 
theorem mul_div_two_pow_sq (hn : 0 < n) (r : ℕ) :
    n * (m (2 ^ (r + 1) * n) / ((2 : ℝ) ^ r * n) ^ 2) =
      2 * ((1 / 2 : ℝ) ^ r * (m (2 ^ (r + 1) * n) / ((2 ^ (r + 1) * n : ℕ) : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  field_simp
  ring

 
theorem mul_sum_div_sq_le_dyadicTail {v : ℕ → ℝ} (h0 : ∀ k, 0 ≤ v k)
    (hv : ∀ K : ℕ, ∑ k ∈ range K, v k ≤ m (n + K)) (hn : 0 < n) (hm0 : ∀ k, 0 ≤ m k)
    (hb : ∀ k, n ≤ k → m k / k ≤ b) (K : ℕ) :
    n * ∑ k ∈ range K, v k / ((n : ℝ) + k) ^ 2 ≤ 2 * dyadicTail m n := by
  have h1 : K ≤ (2 ^ K - 1) * n :=
    (Nat.le_sub_one_of_lt K.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hn)
  have h2 : ∑ k ∈ range K, v k / ((n : ℝ) + k) ^ 2 ≤
      ∑ k ∈ range ((2 ^ K - 1) * n), v k / ((n : ℝ) + k) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono h1) fun k _ _ => div_nonneg (h0 k) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (h2.trans (sum_div_sq_le_blocks h0 hv hn K))
    n.cast_nonneg).trans ?_
  rw [mul_sum, sum_congr rfl fun r _ => mul_div_two_pow_sq hn r, ← mul_sum]
  exact mul_le_mul_of_nonneg_left ((summable_dyadicTail hm0 hb).sum_le_tsum _ fun r _ =>
    mul_nonneg (by positivity) (div_nonneg (hm0 _) (Nat.cast_nonneg _))) (by norm_num)

end Tail

section Loss

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B b : ℝ}



theorem Mixture.featureLoss_le_dyadicTail (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} (hn : 0 < n)
    (hb : ∀ k, n ≤ k → m k / k ≤ b) (x : Fin n → E) :
    R.featureLoss Φ n x ≤ 8 * B ^ 2 * dyadicTail m n := by
  have : Nonempty E := ⟨x ⟨0, hn⟩⟩
  have hm0 := hm.nonneg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := continuation (R.future n) x with hμ
  set v : ℕ → ℝ := fun k => ∫ y, M.futureWeight n x k y ∂μ with hv
  set d : ℕ → ℝ := fun k => ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂μ with hd
  have h0 (k : ℕ) : 0 ≤ v k := integral_nonneg fun y => M.futureWeight_nonneg n x k y
  have hd0 (k : ℕ) : 0 ≤ d k := integral_nonneg fun y => stepDeficit_nonneg R hΦ hB n k _
  have hi (k : ℕ) : Integrable (M.futureWeight n x k) μ :=
    Integrable.of_bound (M.measurable_futureWeight n x k).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (M.futureWeight_nonneg n x k y)]
        exact M.futureWeight_le_one n x k y)
  have hdv (k : ℕ) : d k ≤ 4 * B ^ 2 * v k := by
    rw [hd, hv, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun y => stepDeficit_nonneg R hΦ hB n k _)
      ((hi k).const_mul _) (ae_of_all _ fun y => M.stepDeficit_le hΦ hB n k (withStart x k y))
  have h1 (K : ℕ) : ∑ k ∈ range K, v k ≤ m (n + K) := M.sum_integral_futureWeight_le hm n x K
  have h2 (k : ℕ) : d k / ((a + n + k + 1) * (a + n + k + 2)) ≤
      4 * B ^ 2 * (v k / ((n : ℝ) + k) ^ 2) := by
    rw [← mul_div_assoc]
    refine div_le_div₀ (mul_nonneg (by positivity) (h0 k)) (hdv k) (by positivity) ?_
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h3 : R.featureLoss Φ n x = n * ∑' k : ℕ, d k / ((a + n + k + 1) * (a + n + k + 2)) := rfl
  have h4 (K : ℕ) : ∑ k ∈ range K, d k / ((a + n + k + 1) * (a + n + k + 2)) ≤
      8 * B ^ 2 * dyadicTail m n / n := by
    rw [le_div_iff₀ hn', mul_comm _ (n : ℝ)]
    calc n * ∑ k ∈ range K, d k / ((a + n + k + 1) * (a + n + k + 2))
        ≤ n * ∑ k ∈ range K, 4 * B ^ 2 * (v k / ((n : ℝ) + k) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h2 k) hn'.le
      _ = 4 * B ^ 2 * (n * ∑ k ∈ range K, v k / ((n : ℝ) + k) ^ 2) := by
          rw [← mul_sum]
          ring
      _ ≤ 4 * B ^ 2 * (2 * dyadicTail m n) :=
          mul_le_mul_of_nonneg_left (mul_sum_div_sq_le_dyadicTail h0 h1 hn hm0 hb K)
            (by positivity)
      _ = 8 * B ^ 2 * dyadicTail m n := by ring
  rw [h3]
  refine (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_range_le
    (fun k => div_nonneg (hd0 k) (by positivity)) h4) hn'.le).trans (le_of_eq ?_)
  field_simp

end Loss

end CovarianceLoss.Intervention
