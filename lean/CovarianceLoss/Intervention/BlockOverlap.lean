import CovarianceLoss.Intervention.FourthMoment










namespace CovarianceLoss.Intervention

open MeasureTheory Filter Finset
open scoped Topology ENNReal

 
theorem sum_min_dyadic_le {m : ℝ} (hm : 0 ≤ m) (K : ℕ) :
    ∑ k ∈ range K, min (2 ^ k) m / √(2 ^ k) ≤ 6 * √m := by
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  have hs2 : √(2 : ℝ) ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hq : √m ^ 2 = m := Real.sq_sqrt hm
  have hq0 : 0 ≤ √m := Real.sqrt_nonneg m
  have h : ((2 : ℝ) ^ K ≤ m → ∑ k ∈ range K, min (2 ^ k) m / √(2 ^ k) ≤
      (√2 + 1) * (√(2 ^ K) - 1)) ∧ (m < (2 : ℝ) ^ K →
        ∑ k ∈ range K, min (2 ^ k) m / √(2 ^ k) ≤ 6 * √m - (√2 + 1) * √2 * (m / √(2 ^ K))) := by
    induction K with
    | zero =>
      refine ⟨fun _ => by simp, fun h => ?_⟩
      rw [pow_zero] at h
      have h1 : √m ≤ 1 := Real.sqrt_le_one.2 h.le
      have h2 : m ≤ √m := by nlinarith
      simp only [range_zero, sum_empty, pow_zero, Real.sqrt_one, div_one]
      nlinarith
    | succ K ih =>
      set r := √((2 : ℝ) ^ K) with hr
      have hr0 : 0 < r := by positivity
      have hr2 : r ^ 2 = 2 ^ K := Real.sq_sqrt (by positivity)
      have hr' : √((2 : ℝ) ^ (K + 1)) = √2 * r := by
        rw [pow_succ', Real.sqrt_mul (by norm_num)]
      have hsum : ∑ k ∈ range (K + 1), min (2 ^ k) m / √(2 ^ k) =
          ∑ k ∈ range K, min (2 ^ k) m / √(2 ^ k) + min (2 ^ K) m / r := sum_range_succ _ _
      have h1 : min ((2 : ℝ) ^ K) m / r ≤ r := by
        rw [div_le_iff₀ hr0, ← pow_two, hr2]
        exact min_le_left _ _
      have h2 : min ((2 : ℝ) ^ K) m / r ≤ m / r :=
        div_le_div_of_nonneg_right (min_le_right _ _) hr0.le
      have h3 : (√2 + 1) * √2 * (m / (√2 * r)) = (√2 + 1) * (m / r) := by
        field_simp
      rw [hsum, hr', h3]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h4 : (2 : ℝ) ^ K ≤ m :=
          (pow_le_pow_right₀ one_le_two K.le_succ).trans h
        nlinarith [ih.1 h4]
      · rcases le_or_gt ((2 : ℝ) ^ K) m with h4 | h4
        · have h5 : r ≤ √m := Real.sqrt_le_sqrt h4
          have h6 : √m ≤ √2 * r := by
            rw [← hr']
            exact Real.sqrt_le_sqrt h.le
          have h7 : m / r ≤ (1 + √2) * √m - √2 * r := by
            rw [div_le_iff₀ hr0]
            nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
          have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ √2 + 1)
          nlinarith [ih.1 h4]
        · have h5 : (√2 + 1) * √2 * (m / r) = (√2 + 1) * (m / r) + m / r := by
            linear_combination (m / r) * hs
          linarith [ih.2 h4]
  rcases le_or_gt ((2 : ℝ) ^ K) m with h1 | h1
  · have h2 := h.1 h1
    have h3 : √((2 : ℝ) ^ K) ≤ √m := Real.sqrt_le_sqrt h1
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ √2 + 1)]
  · have h2 : 0 ≤ (√2 + 1) * √2 * (m / √(2 ^ K)) := by positivity
    linarith [h.2 h1]



theorem sum_weight_mul_le_blocks {u e S : ℕ → ℝ} {m : ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (hS : ∀ k j : ℕ, j ≤ 2 ^ k → e (2 ^ k + j) ≤ S k) {n : ℕ}
    (hm : ∑ i ∈ range n, u i ≤ m) :
    ∑ i ∈ range n, u i * e i ≤ e 0 + ∑ k ∈ range n, min (2 ^ k) m * S k := by
  set w : ℕ → ℝ := fun i => if i < n then u i else 0 with hw
  have hw0 (i : ℕ) : 0 ≤ w i := by
    simp only [hw]
    split_ifs
    exacts [h0 i, le_rfl]
  have hw1 (i : ℕ) : w i ≤ 1 := by
    simp only [hw]
    split_ifs
    exacts [h1 i, zero_le_one]
  have hwm (M : ℕ) : ∑ i ∈ range M, w i ≤ m := by
    simp only [hw]
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => h0 i).trans hm
    exact mem_range.2 (mem_filter.1 hi).2
  have h2 (K : ℕ) : ∑ i ∈ range (2 ^ K), w i * e i ≤
      e 0 + ∑ k ∈ range K, min (2 ^ k) m * S k := by
    induction K with
    | zero =>
      simp only [pow_zero, sum_range_one, range_zero, sum_empty, add_zero]
      exact mul_le_of_le_one_left (he 0) (hw1 0)
    | succ K ih =>
      have h3 : 0 ≤ S K := (he _).trans (hS K 0 (Nat.zero_le _))
      have h4 : ∑ j ∈ range (2 ^ K), w (2 ^ K + j) ≤ min (2 ^ K) m := by
        refine le_min ?_ ?_
        · refine (sum_le_sum fun j _ => hw1 _).trans_eq ?_
          simp
        · refine le_trans ?_ (hwm (2 ^ K + 2 ^ K))
          rw [sum_range_add]
          exact le_add_of_nonneg_left (sum_nonneg fun i _ => hw0 i)
      rw [pow_succ, mul_two, sum_range_add, sum_range_succ (fun k => min (2 ^ k) m * S k),
        ← add_assoc]
      refine add_le_add ih ((sum_le_sum fun j hj => ?_).trans
        ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h4 h3)))
      exact mul_le_mul_of_nonneg_left (hS K j (mem_range.1 hj).le) (hw0 _)
  have h3 : ∑ i ∈ range n, u i * e i = ∑ i ∈ range n, w i * e i :=
    sum_congr rfl fun i hi => by rw [hw]; simp [mem_range.1 hi]
  rw [h3]
  refine le_trans ?_ (h2 n)
  exact sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le) fun i _ _ =>
    mul_nonneg (hw0 i) (he i)




theorem lpNorm_two_overlap_le {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] {V : ℕ → Ω → H} {u : ℕ → Ω → ℝ} {C D m : ℝ} {n : ℕ} (hm0 : 0 ≤ m)
    (hV : ∀ k, MemLp (V k) 2 μ) (hD : lpNorm (V 0) 2 μ ≤ D)
    (hC : ∀ k : ℕ, lpNorm (blockSup V (2 ^ k) (2 ^ k)) 2 μ ≤ C / √(2 ^ k))
    (h0 : ∀ i ω, 0 ≤ u i ω) (h1 : ∀ i ω, u i ω ≤ 1) (hm : ∀ ω, ∑ i ∈ range n, u i ω ≤ m) :
    lpNorm (fun ω => ∑ i ∈ range n, u i ω * ‖V i ω‖) 2 μ ≤ D + 6 * C * √m := by
  have hS (k : ℕ) : MemLp (blockSup V (2 ^ k) (2 ^ k)) 2 μ :=
    memLp_partialSups_norm (fun j => hV (2 ^ k + j)) (2 ^ k)
  have hC0 : 0 ≤ C := by
    have h2 := lpNorm_nonneg.trans (hC 0)
    rwa [pow_zero, Real.sqrt_one, div_one] at h2
  have hT : MemLp (∑ k ∈ range n, (min (2 ^ k) m) • blockSup V (2 ^ k) (2 ^ k)) 2 μ :=
    memLp_finsetSum' _ fun k _ => (hS k).const_smul _
  have h2 (ω : Ω) : ‖∑ i ∈ range n, u i ω * ‖V i ω‖‖ ≤
      ((fun ω => ‖V 0 ω‖) + ∑ k ∈ range n, (min (2 ^ k) m) • blockSup V (2 ^ k) (2 ^ k)) ω := by
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ => mul_nonneg (h0 i ω) (norm_nonneg _))]
    refine (sum_weight_mul_le_blocks (h0 · ω) (h1 · ω) (fun i => norm_nonneg (V i ω))
      (S := fun k => blockSup V (2 ^ k) (2 ^ k) ω)
      (fun k j hj => norm_le_blockSup V (2 ^ k) hj ω) (hm ω)).trans_eq ?_
    simp [Finset.sum_apply]
  refine (lpNorm_mono_real ((hV 0).norm.add hT) h2).trans ((lpNorm_add_le (hV 0).norm
    (by norm_num)).trans (add_le_add ?_ ?_))
  · rwa [lpNorm_norm (hV 0).aestronglyMeasurable]
  · refine (lpNorm_sum_le (fun k _ => (hS k).const_smul _) (by norm_num)).trans ?_
    have h3 (k : ℕ) : lpNorm ((min (2 ^ k) m) • blockSup V (2 ^ k) (2 ^ k)) 2 μ ≤
        C * (min (2 ^ k) m / √(2 ^ k)) := by
      have h4 : 0 ≤ min ((2 : ℝ) ^ k) m := le_min (by positivity) hm0
      rw [lpNorm_const_smul, Real.nnNorm_of_nonneg h4, NNReal.coe_mk]
      refine (mul_le_mul_of_nonneg_left (hC k) h4).trans_eq ?_
      ring
    refine (sum_le_sum fun k _ => h3 k).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_min_dyadic_le hm0 n) hC0).trans_eq ?_
    ring

end CovarianceLoss.Intervention
