import CovarianceLoss.UniformPredictive.StageSums


















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Finset

section Geometric

theorem sum_reflect_le {x C : ℝ} (J : ℕ) (h : ∑ j ∈ range J, x ^ j ≤ C) :
    ∑ i ∈ range J, x ^ (J - 1 - i) ≤ C := by
  rwa [sum_range_reflect (fun j => x ^ j) J]

theorem sum_geom_le_of_lt_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (J : ℕ) :
    ∑ j ∈ range J, x ^ j ≤ 1 / (1 - x) := by
  rw [geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg h0 J)) (sub_nonneg.2 h1.le)

theorem sum_geom_le_of_one_lt {x : ℝ} (h1 : 1 < x) (J : ℕ) :
    ∑ j ∈ range J, x ^ j ≤ 1 / (x - 1) * x ^ J := by
  rw [geom_sum_eq h1.ne', one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.2 h1.le)

 
theorem pow_four_le_of_le_sum {J : ℕ} {x y U V : ℕ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hx : ∀ i < J, x i ^ 4 ≤ U i) (hy : ∀ i < J, y i ^ 4 ≤ V i)
    (h : z ≤ ∑ i ∈ range J, (x i + y i)) :
    z ^ 4 ≤ 8000 * ∑ i ∈ range J, (3 / 2) ^ (J - 1 - i) * (U i + V i) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun i => (9 / 10) ^ (J - 1 - i) := ⟨_, rfl⟩
  have hc0 (i : ℕ) : 0 < c i := by
    rw [hc]
    positivity
  have h1 : ∑ i ∈ range J, (x i + y i) = ∑ i ∈ range J, c i * ((x i + y i) / c i) :=
    sum_congr rfl fun i _ => (mul_div_cancel₀ _ (hc0 i).ne').symm
  have h2 : ∑ i ∈ range J, c i ≤ 10 := by
    rw [hc]
    refine sum_reflect_le J ((sum_geom_le_of_lt_one (by norm_num) (by norm_num) J).trans ?_)
    norm_num
  have h3 : 0 ≤ ∑ i ∈ range J, c i := sum_nonneg fun i _ => (hc0 i).le
  have h4 (i : ℕ) (hi : i < J) : c i * ((x i + y i) / c i) ^ 4 ≤
      8 * ((3 / 2) ^ (J - 1 - i) * (U i + V i)) := by
    have h5 : (x i + y i) ^ 4 ≤ 8 * (U i + V i) :=
      (add_pow_four_le _ _).trans (by linarith [hx i hi, hy i hi])
    have h6 : (c i ^ 3)⁻¹ ≤ (3 / 2) ^ (J - 1 - i) := by
      rw [hc, ← pow_mul, mul_comm, pow_mul, ← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc c i * ((x i + y i) / c i) ^ 4 = (c i ^ 3)⁻¹ * (x i + y i) ^ 4 := by
          have := (hc0 i).ne'
          field_simp
      _ ≤ (3 / 2) ^ (J - 1 - i) * (8 * (U i + V i)) :=
          mul_le_mul h6 h5 (by positivity) (by positivity)
      _ = _ := by ring
  have h5 : 0 ≤ ∑ i ∈ range J, c i * ((x i + y i) / c i) ^ 4 :=
    sum_nonneg fun i _ => mul_nonneg (hc0 i).le (by positivity)
  calc z ^ 4 ≤ (∑ i ∈ range J, c i * ((x i + y i) / c i)) ^ 4 :=
        pow_le_pow_left₀ hz (h.trans h1.le) 4
    _ ≤ (∑ i ∈ range J, c i) ^ 3 * ∑ i ∈ range J, c i * ((x i + y i) / c i) ^ 4 :=
        sum_mul_pow_four_le _ (fun i _ => (hc0 i).le) _
    _ ≤ 10 ^ 3 * ∑ i ∈ range J, 8 * ((3 / 2) ^ (J - 1 - i) * (U i + V i)) :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 3) (sum_le_sum fun i hi => h4 i (mem_range.1 hi)) h5
          (by norm_num)
    _ = _ := by
        rw [← mul_sum]
        ring

theorem cellMass_reflect {K J i : ℕ} (hi : i < J) :
    cellMass (K * 2 ^ J) (i + 1) = (1 / 2) ^ (J - 1 - i) / K := by
  have h1 : (2 : ℝ) ^ J = 2 ^ (J - 1 - i) * 2 ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [cellMass]
  push_cast
  rw [h1, one_div, inv_pow]
  field_simp

theorem cellMass_top {K : ℕ} (J : ℕ) : cellMass (K * 2 ^ J) J = 1 / K := by
  rw [cellMass]
  push_cast
  field_simp

 
theorem sum_stage_bound_le {K : ℕ} (hK : 0 < K) (J : ℕ) {r : ℝ} (hr0 : 0 < r) :
    ∑ i ∈ range J, (3 / 2) ^ (J - 1 - i) * (cellMass (K * 2 ^ J) (i + 1) + r +
        r ^ 2 / cellMass (K * 2 ^ J) (i + 1) ^ 2) ≤
      4 * (1 / K + r * (3 / 2) ^ J + r ^ 2 * K ^ 2 * 6 ^ J) := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 (i : ℕ) (hi : i ∈ range J) : (3 / 2) ^ (J - 1 - i) * (cellMass (K * 2 ^ J) (i + 1) + r +
      r ^ 2 / cellMass (K * 2 ^ J) (i + 1) ^ 2) = 1 / K * (3 / 4) ^ (J - 1 - i) +
        r * (3 / 2) ^ (J - 1 - i) + r ^ 2 * K ^ 2 * 6 ^ (J - 1 - i) := by
    rw [cellMass_reflect (mem_range.1 hi)]
    have h2 : (3 / 4 : ℝ) ^ (J - 1 - i) = (3 / 2) ^ (J - 1 - i) * (1 / 2) ^ (J - 1 - i) := by
      rw [← mul_pow]
      norm_num
    have h3 : (6 : ℝ) ^ (J - 1 - i) = (3 / 2) ^ (J - 1 - i) * 4 ^ (J - 1 - i) := by
      rw [← mul_pow]
      norm_num
    have h4 : (((1 / 2 : ℝ) ^ (J - 1 - i) / K) ^ 2)⁻¹ = K ^ 2 * 4 ^ (J - 1 - i) := by
      rw [div_pow, inv_div, ← pow_mul, mul_comm (J - 1 - i) 2, pow_mul, div_eq_mul_inv, ← inv_pow]
      norm_num
    rw [h2, h3, div_eq_mul_inv (r ^ 2), h4]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h2 := sum_reflect_le J ((sum_geom_le_of_lt_one (x := 3 / 4) (by norm_num)
    (by norm_num) J))
  have h3 := sum_reflect_le J (sum_geom_le_of_one_lt (x := 3 / 2) (by norm_num) J)
  have h4 := sum_reflect_le J (sum_geom_le_of_one_lt (x := 6) (by norm_num) J)
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / K)
  have h6 := mul_le_mul_of_nonneg_left h3 hr0.le
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ r ^ 2 * K ^ 2)
  have h8 : 0 ≤ r * (3 / 2) ^ J := by positivity
  have h9 : 0 ≤ r ^ 2 * K ^ 2 * 6 ^ J := by positivity
  norm_num at h5 h6 h7
  norm_num
  linarith

end Geometric

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {K J N : ℕ} {γ β : ℕ → ℝ} {h q : ℕ → ℕ → Ω → ℝ} {S r : ℝ}

 
noncomputable def blockBound (K J N : ℕ) (β : ℕ → ℝ) (h q : ℕ → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  8000 * ∑ i ∈ range J, (3 / 2) ^ (J - 1 - i) *
    (stagePower K J N β h q i ω + entryPower K J N β h q i ω) + stagePower K J N β h q J ω

theorem blockBound_nonneg (ω : Ω) : 0 ≤ blockBound K J N β h q ω :=
  add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (by positivity)
    (add_nonneg (stagePower_nonneg i ω) (entryPower_nonneg i ω)))) (stagePower_nonneg J ω)

section Deterministic

theorem stagePower_term_le (i : ℕ) {l : ℕ} (hl : l < K * 2 ^ (J - i)) (ω : Ω) :
    (levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
        (stageWeight (K * 2 ^ J) β i) ((l + 1) * 2 ^ i) -
      levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
        (stageWeight (K * 2 ^ J) β i) (l * 2 ^ i)) ^ 4 ≤ stagePower K J N β h q i ω := by
  rw [LevelField.levelSum_sub_eq]
  exact single_le_sum (f := fun l => weightedSum (stageWeight (K * 2 ^ J) β i)
    (fun k ω => h k ((l + 1) * 2 ^ i) ω - h k (l * 2 ^ i) ω)
      (fun k ω => q k ((l + 1) * 2 ^ i) ω - q k (l * 2 ^ i) ω) N ω ^ 4)
    (fun _ _ => by positivity) (mem_range.2 hl)

theorem cell_index_lt {m i : ℕ} (hi : i ≤ J) (hm : m < K * 2 ^ J) :
    m / 2 ^ i < K * 2 ^ (J - i) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [mul_comm, levels_eq hi]
  exact hm

theorem entryPower_term_le {i m : ℕ} (hi : i + 1 ≤ J) (hm : m < K * 2 ^ J) (ω : Ω) :
    cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω)
      (fun k => stageWeight (K * 2 ^ J) β (i + 1) k - stageWeight (K * 2 ^ J) β i k) (i + 1)
        (m / 2 ^ (i + 1)) ^ 4 ≤ entryPower K J N β h q i ω :=
  single_le_sum (f := fun l => cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω)
    (fun k => stageWeight (K * 2 ^ J) β (i + 1) k - stageWeight (K * 2 ^ J) β i k) (i + 1) l ^ 4)
    (fun _ _ => by positivity) (mem_range.2 (cell_index_lt hi hm))

theorem abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [← abs_pow, abs_of_nonneg (by positivity)]

theorem levelSum_stageWeight_top (hβK : ∀ k < N, β k ^ 2 * K ≤ 1) (hK : 0 < K)
    (h q : ℕ → ℕ → ℝ) (m : ℕ) :
    levelSum (range N) h q (stageWeight (K * 2 ^ J) β J) m = levelSum (range N) h q β m :=
  sum_congr rfl fun k hk => by
    rw [stageWeight_eq]
    rw [cellMass_top, le_div_iff₀ (Nat.cast_pos.2 hK)]
    exact hβK k (mem_range.1 hk)

variable (hh : ∀ k ω, Monotone fun m => h k m ω) (hq : ∀ k ω, Monotone fun m => q k m ω)

include hh hq

 
theorem pow_four_le_blockBound (hK : 0 < K) (hJ : 0 < J) (hβ : ∀ k, 0 ≤ β k)
    (hβK : ∀ k < N, β k ^ 2 * K ≤ 1) (ω : Ω) :
    (∀ m < K * 2 ^ J, (weightedSum β (fun k => h k m) (fun k => q k m) N ω -
      weightedSum β (fun k => h k (roundDown J m)) (fun k => q k (roundDown J m)) N ω) ^ 4 ≤
        blockBound K J N β h q ω) ∧
    (∀ m < K * 2 ^ J, (weightedSum β (fun k => h k (m + 1)) (fun k => q k (m + 1)) N ω -
      weightedSum β (fun k => h k m) (fun k => q k m) N ω) ^ 4 ≤ blockBound K J N β h q ω) ∧
    ∀ l < K, (weightedSum β (fun k => h k ((l + 1) * 2 ^ J)) (fun k => q k ((l + 1) * 2 ^ J)) N ω -
      weightedSum β (fun k => h k (l * 2 ^ J)) (fun k => q k (l * 2 ^ J)) N ω) ^ 4 ≤
        blockBound K J N β h q ω := by
  have hL : 0 < K * 2 ^ J := Nat.mul_pos hK (by positivity)
  have hw (i : ℕ) (k : ℕ) (_ : k ∈ range N) : stageWeight (K * 2 ^ J) β i k ≤
      stageWeight (K * 2 ^ J) β (i + 1) k :=
    sub_nonneg.1 (stageWeight_succ_sub hL (hβ k)).1
  have hS (m : ℕ) : weightedSum β (fun k => h k m) (fun k => q k m) N ω =
      levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
        (stageWeight (K * 2 ^ J) β J) m :=
    (levelSum_stageWeight_top hβK hK (fun k m => h k m ω) (fun k m => q k m ω) m).symm
  have hy (m : ℕ) (hm : m < K * 2 ^ J) (i : ℕ) (hi : i < J) :=
    entryPower_term_le (β := β) (h := h) (q := q) (N := N) hi hm ω
  have h0 : 0 ≤ stagePower K J N β h q J ω := stagePower_nonneg J ω
  simp only [hS]
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun l hl => ?_⟩
  · have h1 := abs_levelSum_sub_roundDown_le (T := range N) (fun k => hh k ω) (fun k => hq k ω)
      hw m J
    have h2 (i : ℕ) (hi : i < J) : |levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
        (stageWeight (K * 2 ^ J) β i) (roundDown i m) -
          levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
            (stageWeight (K * 2 ^ J) β i) (roundDown (i + 1) m)| ^ 4 ≤
              stagePower K J N β h q i ω := by
      rw [abs_pow_four]
      rcases roundDown_succ_cases i m with h3 | ⟨l, hl, h3, h4⟩
      · rw [h3, sub_self]
        simpa using stagePower_nonneg (K := K) (J := J) (N := N) (β := β) (h := h) (q := q) i ω
      · rw [h3, h4]
        exact stagePower_term_le i (hl.trans (cell_index_lt hi.le hm)) ω
    have h3 := pow_four_le_of_le_sum (abs_nonneg _) h2 (hy m hm) h1
    rw [abs_pow_four] at h3
    exact h3.trans (le_add_of_nonneg_right h0)
  · have h1 := abs_levelSum_succ_sub_le (T := range N) (fun k => hh k ω) (fun k => hq k ω) hw m J
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun i => if i = 0 then
      |levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
          (stageWeight (K * 2 ^ J) β 0) (m + 1) -
        levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
          (stageWeight (K * 2 ^ J) β 0) m| else 0 := ⟨_, rfl⟩
    have h2 (i : ℕ) (hi : i < J) : x i ^ 4 ≤ stagePower K J N β h q i ω := by
      rw [hx]
      by_cases h3 : i = 0
      · subst h3
        simp only [ite_true]
        rw [abs_pow_four]
        have h4 := stagePower_term_le (K := K) (J := J) (N := N) (β := β) (h := h) (q := q) 0
          (l := m) (by simpa using hm) ω
        simpa only [pow_zero, mul_one] using h4
      · simp only [ite_eq_right h3]
        simpa using stagePower_nonneg (K := K) (J := J) (N := N) (β := β) (h := h) (q := q) i ω
    have h3 : ∑ i ∈ range J, x i = |levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
          (stageWeight (K * 2 ^ J) β 0) (m + 1) -
        levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω)
          (stageWeight (K * 2 ^ J) β 0) m| := by
      rw [hx, sum_ite_eq' (range J) 0, ite_eq_left (mem_range.2 hJ)]
    rw [← h3, ← sum_add_distrib] at h1
    have h4 := pow_four_le_of_le_sum (abs_nonneg _) h2 (hy m hm) h1
    rw [abs_pow_four] at h4
    exact h4.trans (le_add_of_nonneg_right h0)
  · refine (stagePower_term_le J (by simpa using hl) ω).trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (by positivity)
      (add_nonneg (stagePower_nonneg i ω) (entryPower_nonneg i ω)))

end Deterministic

 
theorem LevelField.integral_blockBound_le [IsProbabilityMeasure μ]
    (H : LevelField μ ℱ (K * 2 ^ J) γ h q) (hK : 0 < K) (hγ : ∀ k, 0 ≤ γ k)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hr0 : 0 < r) (hr1 : r ≤ 1) (hS : 1 ≤ S)
    (hβ : ∀ k, 0 ≤ β k) (hβS : ∑ k ∈ range N, β k ^ 2 ≤ S) :
    Integrable (blockBound K J N β h q) μ ∧ ∫ ω, blockBound K J N β h q ω ∂μ ≤
      10 ^ 9 * S ^ 4 * (1 / K + r * (3 / 2) ^ J + r ^ 2 * K ^ 2 * 6 ^ J) := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 (i : ℕ) (hi : i ∈ range J) :=
    H.integral_stagePower_le hK hr hS hβ hβS (mem_range.1 hi).le
  have h2 (i : ℕ) (hi : i ∈ range J) :=
    H.integral_entryPower_le hK hγ hr hr0 hr1 hS hβ hβS (mem_range.1 hi)
  have h3 := H.integral_stagePower_le hK hr hS hβ hβS le_rfl
  have hi2 (i : ℕ) (hi : i ∈ range J) : Integrable (fun ω => (3 / 2) ^ (J - 1 - i) *
      (stagePower K J N β h q i ω + entryPower K J N β h q i ω)) μ :=
    ((h1 i hi).1.add (h2 i hi).1).const_mul _
  have hi1 : Integrable (fun ω => ∑ i ∈ range J, (3 / 2) ^ (J - 1 - i) *
      (stagePower K J N β h q i ω + entryPower K J N β h q i ω)) μ :=
    integrable_finsetSum _ hi2
  refine ⟨(hi1.const_mul 8000).add h3.1, ?_⟩
  have h4 := integral_add (hi1.const_mul 8000) h3.1
  rw [integral_const_mul, integral_finsetSum _ hi2] at h4
  refine h4.le.trans ?_
  have hS2 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS (by norm_num)
  have hS4 : 0 ≤ S ^ 4 := by positivity
  have h5 (i : ℕ) (hi : i ∈ range J) : ∫ ω, (3 / 2) ^ (J - 1 - i) *
      (stagePower K J N β h q i ω + entryPower K J N β h q i ω) ∂μ ≤
        22016 * S ^ 4 * ((3 / 2) ^ (J - 1 - i) * (cellMass (K * 2 ^ J) (i + 1) + r +
          r ^ 2 / cellMass (K * 2 ^ J) (i + 1) ^ 2)) := by
    have h6 := integral_add (h1 i hi).1 (h2 i hi).1
    have hp0 : 0 < cellMass (K * 2 ^ J) i :=
      cellMass_pos (Nat.mul_pos hK (by positivity)) _
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h6.le.trans (add_le_add (h1 i hi).2 (h2 i hi).2))
      (by positivity)).trans ?_
    have h7 : S ^ 2 * (22 * cellMass (K * 2 ^ J) i + 64 * r) ≤
        S ^ 4 * (22 * cellMass (K * 2 ^ J) i + 64 * r) :=
      mul_le_mul_of_nonneg_right hS2 (by positivity)
    have h8 : S ^ 2 * (22 * cellMass (K * 2 ^ J) i + 64 * r) +
        S ^ 4 * (432 * cellMass (K * 2 ^ J) (i + 1) + 512 * r +
          22016 * (r ^ 2 / cellMass (K * 2 ^ J) (i + 1) ^ 2)) ≤
        22016 * S ^ 4 * (cellMass (K * 2 ^ J) (i + 1) + r +
          r ^ 2 / cellMass (K * 2 ^ J) (i + 1) ^ 2) := by
      rw [cellMass_succ]
      nlinarith [mul_nonneg hS4 hp0.le, mul_nonneg hS4 hr0.le]
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_)
    ring
  have h6 : ∫ ω, stagePower K J N β h q J ω ∂μ ≤
      64 * S ^ 4 * (1 / K + r * (3 / 2) ^ J + r ^ 2 * K ^ 2 * 6 ^ J) := by
    refine h3.2.trans ?_
    rw [cellMass_top]
    have h7 : S ^ 2 * (22 * (1 / K) + 64 * r) ≤ S ^ 4 * (22 * (1 / K) + 64 * r) :=
      mul_le_mul_of_nonneg_right hS2 (by positivity)
    have h8 : r ≤ r * (3 / 2) ^ J := le_mul_of_one_le_right hr0.le (one_le_pow₀ (by norm_num))
    have h9 : 0 ≤ r ^ 2 * K ^ 2 * 6 ^ J := by positivity
    have h10 : (0 : ℝ) ≤ 1 / K := by positivity
    refine h7.trans ?_
    calc S ^ 4 * (22 * (1 / K) + 64 * r) ≤
          S ^ 4 * (64 * (1 / K + r * (3 / 2) ^ J + r ^ 2 * K ^ 2 * 6 ^ J)) :=
          mul_le_mul_of_nonneg_left (by linarith) hS4
      _ = _ := by ring
  have h7 : ∑ i ∈ range J, ∫ ω, (3 / 2) ^ (J - 1 - i) *
      (stagePower K J N β h q i ω + entryPower K J N β h q i ω) ∂μ ≤
        22016 * S ^ 4 * (4 * (1 / K + r * (3 / 2) ^ J + r ^ 2 * K ^ 2 * 6 ^ J)) := by
    refine (sum_le_sum h5).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_stage_bound_le hK J hr0) (by positivity)
  have h8 : 0 ≤ S ^ 4 * (1 / K + r * (3 / 2) ^ J + r ^ 2 * K ^ 2 * 6 ^ J) := by positivity
  linarith

end CovarianceLoss.UniformPredictive
