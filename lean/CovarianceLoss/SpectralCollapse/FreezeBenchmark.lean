import CovarianceLoss.SpectralCollapse.BenchmarkNumbers









namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.SingleLevel
open scoped Topology

 
def blockEnd (j : ℕ) : ℕ := 2 ^ j + 2 ^ j / j

theorem blockEnd_le (j : ℕ) : blockEnd j ≤ 2 ^ (j + 1) := by
  rw [blockEnd, pow_succ]
  have := Nat.div_le_self (2 ^ j) j
  lia

theorem le_blockEnd (j : ℕ) : 2 ^ j ≤ blockEnd j := Nat.le_add_right _ _

theorem freeze_eq_one {i j : ℕ} (hj : 3 ≤ j) (hi : i ∈ Ico (2 ^ j) (blockEnd j)) :
    freeze i = 1 :=
  ite_eq_left ⟨j, hj, hi⟩

theorem freeze_eq_zero {i j : ℕ} (hi : i ∈ Ico (blockEnd j) (2 ^ (j + 1))) : freeze i = 0 := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hi
  have h3 : Nat.log 2 i = j := Nat.log_eq_of_pow_le_of_lt_pow ((le_blockEnd j).trans h1) h2
  refine ite_eq_right fun h => ?_
  rw [mem_freezeSet_iff, h3] at h
  exact absurd h.2 (not_lt.2 h1)

theorem freeze_eq_zero_of_lt {i : ℕ} (hi : i < 8) : freeze i = 0 := by
  refine ite_eq_right fun h => ?_
  have h1 := (mem_freezeSet_iff.1 h).1
  have h2 : Nat.log 2 i < 3 := Nat.log_lt_of_lt_pow' (by norm_num) (by norm_num; exact hi)
  lia

namespace StepWeights

section Blocks

variable {a : ℝ} {u : ℕ → ℝ} (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)

theorem sampleFactor_frozen {l r : ℕ} (hlr : l ≤ r) (hu : ∀ i ∈ Ico l r, u i = 1) :
    (ofRefresh ha u h0 h1).sampleFactor r = (ofRefresh ha u h0 h1).sampleFactor l := by
  induction r, hlr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have h2 : ofRefresh ha u h0 h1 r = 0 := by
      rw [ofRefresh_apply, hu r (mem_Ico.2 ⟨hr, Nat.lt_succ_self r⟩), sub_self, zero_div]
    rw [sampleFactor_succ, h2, ih fun i hi => hu i (Ico_subset_Ico_right (Nat.le_succ r) hi)]
    ring

theorem sampleFactor_plain {l r : ℕ} (hlr : l ≤ r) (hu : ∀ i ∈ Ico l r, u i = 0) :
    (a + r) ^ 2 * (ofRefresh ha u h0 h1).sampleFactor r =
      (a + l) ^ 2 * (ofRefresh ha u h0 h1).sampleFactor l + (r - l) := by
  induction r, hlr using Nat.le_induction with
  | base => ring
  | succ r hr ih =>
    rw [sq_mul_sampleFactor_succ ha h0 h1, hu r (mem_Ico.2 ⟨hr, Nat.lt_succ_self r⟩),
      ih fun i hi => hu i (Ico_subset_Ico_right (Nat.le_succ r) hi)]
    push_cast
    ring

theorem tailSum_split {w : StepWeights} (hs : Summable fun i => w i ^ 2) {l r : ℕ} (hlr : l ≤ r) :
    w.tailSum l = ∑ i ∈ Ico l r, w i ^ 2 + w.tailSum r := by
  have h2 : Summable fun k => w (l + k) ^ 2 :=
    ((summable_nat_add_iff l).2 hs).congr fun k => by rw [add_comm]
  rw [sum_Ico_eq_sum_range, tailSum, ← h2.sum_add_tsum_nat_add (r - l), tailSum]
  congr 1
  exact tsum_congr fun k => by rw [show l + (k + (r - l)) = r + k by lia]

theorem sum_sq_frozen {l r : ℕ} (hu : ∀ i ∈ Ico l r, u i = 1) :
    ∑ i ∈ Ico l r, ofRefresh ha u h0 h1 i ^ 2 = 0 :=
  sum_eq_zero fun i hi => by rw [ofRefresh_apply, hu i hi, sub_self, zero_div, zero_pow two_ne_zero]

theorem sum_sq_plain {l r : ℕ} (hlr : l ≤ r) (hl : 0 < a + l) (hu : ∀ i ∈ Ico l r, u i = 0) :
    1 / (a + 1 + l) - 1 / (a + 1 + r) ≤ ∑ i ∈ Ico l r, ofRefresh ha u h0 h1 i ^ 2 ∧
      ∑ i ∈ Ico l r, ofRefresh ha u h0 h1 i ^ 2 ≤ 1 / (a + l) - 1 / (a + r) := by
  induction r, hlr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have h2 : (0 : ℝ) < a + r := lt_of_lt_of_le hl (by gcongr)
    have h3 : (0 : ℝ) < a + r + 1 := by linarith
    have h4 : (0 : ℝ) < a + r + 2 := by linarith
    obtain ⟨h5, h6⟩ := ih fun i hi => hu i (Ico_subset_Ico_right (Nat.le_succ r) hi)
    rw [sum_Ico_succ_top hr, ofRefresh_apply, hu r (mem_Ico.2 ⟨hr, Nat.lt_succ_self r⟩), sub_zero]
    have h7 : (1 / (a + r + 1)) ^ 2 ≤ 1 / (a + r) - 1 / (a + r + 1) := by
      rw [div_sub_div _ _ h2.ne' h3.ne', div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h8 : 1 / (a + r + 1) - 1 / (a + r + 2) ≤ (1 / (a + r + 1)) ^ 2 := by
      rw [div_sub_div _ _ h3.ne' h4.ne', div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    rw [show a + 1 + (r + 1 : ℝ) = a + r + 2 by ring, ← add_assoc a (r : ℝ) 1]
    rw [show a + 1 + (r : ℝ) = a + r + 1 by ring] at h5
    constructor <;> linarith

end Blocks

 
noncomputable def longFreeze : StepWeights :=
  ofRefresh (a := 2) (by norm_num) freeze freeze_nonneg freeze_le_one

theorem summable_longFreeze : Summable fun i => longFreeze i ^ 2 :=
  (sparse_isRegular (a := 2) (by norm_num) freeze_nonneg freeze_le_one
    tendsto_freezeCount_div).summable

 
theorem longFreeze_step (i : ℕ) :
    (((2 + 2 ^ (i + 4)) ^ 2 : ℕ) : ℝ) * longFreeze.sampleFactor (2 ^ (i + 1 + 3)) =
      ((2 + blockEnd (i + 3)) ^ 2 : ℕ) * longFreeze.sampleFactor (2 ^ (i + 3)) +
        (2 ^ (i + 4) - blockEnd (i + 3) : ℕ) := by
  have h1 := sampleFactor_plain (a := 2) (by norm_num) freeze_nonneg freeze_le_one
    (blockEnd_le (i + 3)) (fun k hk => freeze_eq_zero hk)
  have h2 := sampleFactor_frozen (a := 2) (by norm_num) freeze_nonneg freeze_le_one
    (le_blockEnd (i + 3)) (fun k hk => freeze_eq_one (by lia) hk)
  rw [h2] at h1
  rw [Nat.cast_sub (blockEnd_le (i + 3)), show i + 1 + 3 = i + 3 + 1 by ring]
  push_cast at h1 ⊢
  exact h1

 
theorem longFreeze_sampleFactor (i : ℕ) :
    let F := fixedPoint (fun i => (2 + blockEnd (i + 3)) ^ 2)
      (fun i => 2 ^ (i + 4) - blockEnd (i + 3)) (fun i => (2 + 2 ^ (i + 4)) ^ 2)
      (8 * 10 ^ 28) (10 ^ 30) i
    (F : ℝ) ≤ (10 ^ 30 : ℕ) * longFreeze.sampleFactor (2 ^ (i + 3)) ∧
      (10 ^ 30 : ℕ) * longFreeze.sampleFactor (2 ^ (i + 3)) ≤ F + (i + 1) := by
  refine fixedPoint_bounds (s := fun i => longFreeze.sampleFactor (2 ^ (i + 3)))
    (fun i => by positivity)
    (fun i => Nat.pow_le_pow_left (Nat.add_le_add_left (blockEnd_le (i + 3)) 2) 2) ?_
    longFreeze_step i
  have h1 := sampleFactor_plain (a := 2) (by norm_num) freeze_nonneg freeze_le_one
    (Nat.zero_le 8) (fun k hk => freeze_eq_zero_of_lt (mem_Ico.1 hk).2)
  have h2 : longFreeze.sampleFactor 8 = 8 / 100 := by
    rw [sampleFactor_zero] at h1
    norm_num at h1
    rw [longFreeze]
    linarith
  norm_num [h2]

 
theorem longFreeze_tailSum (J M : ℕ) (hJ : 3 ≤ J) :
    ∑ m ∈ range M, (1 / (3 + (blockEnd (J + m) : ℝ)) - 1 / (3 + ((2 ^ (J + m + 1) : ℕ) : ℝ))) ≤
        longFreeze.tailSum (2 ^ J) ∧
      longFreeze.tailSum (2 ^ J) ≤
        ∑ m ∈ range M, (1 / (2 + (blockEnd (J + m) : ℝ)) - 1 / (2 + ((2 ^ (J + m + 1) : ℕ) : ℝ))) +
          1 / (2 + ((2 ^ (J + M) : ℕ) : ℝ)) := by
  have hblock (j : ℕ) (hj : 3 ≤ j) : longFreeze.tailSum (2 ^ j) =
      ∑ i ∈ Ico (blockEnd j) (2 ^ (j + 1)), longFreeze i ^ 2 + longFreeze.tailSum (2 ^ (j + 1)) := by
    rw [tailSum_split summable_longFreeze (le_blockEnd j),
      tailSum_split summable_longFreeze (blockEnd_le j), longFreeze,
      sum_sq_frozen _ _ _ fun i hi => freeze_eq_one hj hi, zero_add]
  have hsum : longFreeze.tailSum (2 ^ J) =
      ∑ m ∈ range M, ∑ i ∈ Ico (blockEnd (J + m)) (2 ^ (J + m + 1)), longFreeze i ^ 2 +
        longFreeze.tailSum (2 ^ (J + M)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [ih, hblock (J + M) (by lia), sum_range_succ, ← add_assoc]
      rfl
  have hterm (m : ℕ) := sum_sq_plain (a := 2) (by norm_num) freeze_nonneg freeze_le_one
    (blockEnd_le (J + m)) (by positivity) (fun i hi => freeze_eq_zero hi)
  have hlast : longFreeze.tailSum (2 ^ (J + M)) ≤ 1 / (2 + ((2 ^ (J + M) : ℕ) : ℝ)) := by
    have hb : (0 : ℝ) < 2 + ((2 ^ (J + M) : ℕ) : ℝ) := by positivity
    obtain ⟨h1, -, h2⟩ := tsum_inv_sq_bounds hb
    rw [one_div]
    refine le_trans ?_ h2
    rw [tailSum]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ h1
    · rw [longFreeze, ofRefresh_apply, div_pow, div_eq_mul_inv]
      push_cast
      rw [← add_assoc (2 : ℝ)]
      refine mul_le_of_le_one_left (by positivity) ?_
      have h3 := freeze_nonneg (2 ^ (J + M) + k)
      have h4 := freeze_le_one (2 ^ (J + M) + k)
      exact pow_le_one₀ (by linarith) (by linarith)
    · exact ((summable_nat_add_iff (2 ^ (J + M))).2 summable_longFreeze).congr fun k => by
        rw [add_comm]
  rw [hsum]
  constructor
  · refine le_add_of_le_of_nonneg (sum_le_sum fun m _ => ?_) (longFreeze.tailSum_nonneg _)
    have h3 := (hterm m).1
    norm_num at h3 ⊢
    exact h3
  · exact add_le_add (sum_le_sum fun m _ => (hterm m).2) hlast

 
theorem longFreeze_benchmark {i : ℕ} {t₁ t₂ s₁ s₂ q₁ q₂ : ℝ} (hs : 0 < s₁)
    (hs' : s₁ ≤ longFreeze.sampleFactor (2 ^ (i + 3)) ∧
      longFreeze.sampleFactor (2 ^ (i + 3)) ≤ s₂) (ht0 : 0 ≤ t₁)
    (ht : t₁ ≤ longFreeze.tailSum (2 ^ (i + 3)) ∧ longFreeze.tailSum (2 ^ (i + 3)) ≤ t₂)
    (h1 : q₁ ^ 2 * s₂ ≤ t₁ - t₂ ^ 2 / 2) (h2 : t₂ ≤ q₂ ^ 2 * s₁) (h0 : 0 ≤ q₁) (h0' : 0 ≤ q₂) :
    2 * stdCDF (1.9599 * q₁) - 1 ≤ longFreeze.benchmark (1 / 20) (2 ^ (i + 3)) ∧
      longFreeze.benchmark (1 / 20) (2 ^ (i + 3)) ≤ 2 * stdCDF (1.959967 * q₂) - 1 := by
  have hs2 : Summable fun k => longFreeze (2 ^ (i + 3) + k) ^ 2 :=
    ((summable_nat_add_iff (2 ^ (i + 3))).2 summable_longFreeze).congr fun k => by rw [add_comm]
  have h3 := sub_half_sq_le_tailFactor hs2
  have h4 := (longFreeze.tailFactor_bounds hs2).2
  have h5 := pow_le_pow_left₀ (ht0.trans ht.1) ht.2 2
  exact benchmark_mem hs hs' ⟨by linarith [ht.1], h4.trans ht.2⟩ h1 h2 h0 h0'

theorem longFreeze_fixedPoint_16 : fixedPoint (fun i => (2 + blockEnd (i + 3)) ^ 2)
    (fun i => 2 ^ (i + 4) - blockEnd (i + 3)) (fun i => (2 + 2 ^ (i + 4)) ^ 2)
    (8 * 10 ^ 28) (10 ^ 30) 13 = 16724784377524027241120587 := by
  decide +kernel

 
theorem longFreeze_benchmark_16 :
    |longFreeze.benchmark (1 / 20) (2 ^ 16) - 0.9223| < 0.00005 := by
  have hs := longFreeze_sampleFactor 13
  simp only [longFreeze_fixedPoint_16] at hs
  norm_num at hs
  have ht := longFreeze_tailSum 16 17 (by norm_num)
  norm_num [Finset.sum_range_succ, blockEnd] at ht
  obtain ⟨h1, h2⟩ := longFreeze_benchmark (i := 13) (s₁ := 16724784377524e-18) (s₂ := 16724784377525e-18)
    (t₁ := 135535099e-13) (t₂ := 135538244e-13) (q₁ := 0.9002106) (q₂ := 0.9002242) (by norm_num)
    (by norm_num; constructor <;> linarith [hs.1, hs.2]) (by norm_num)
    (by norm_num; constructor <;> linarith [ht.1, ht.2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 : (0.92232 : ℝ) < 2 * stdCDF (1.9599 * 0.9002106) - 1 := by
    refine lt_two_mul_stdCDF (p := 1.1559596) 6 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h4 : 2 * stdCDF (1.959967 * 0.9002242) - 1 < (0.922337 : ℝ) := by
    refine two_mul_stdCDF_lt (p := 1.155978) 6 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  norm_num at h1 h2 h3 h4 ⊢
  rw [abs_lt]
  constructor <;> linarith

theorem longFreeze_fixedPoint_24 : fixedPoint (fun i => (2 + blockEnd (i + 3)) ^ 2)
    (fun i => 2 ^ (i + 4) - blockEnd (i + 3)) (fun i => (2 + 2 ^ (i + 4)) ^ 2)
    (8 * 10 ^ 28) (10 ^ 30) 21 = 62793989946251637141750 := by
  decide +kernel

 
theorem longFreeze_benchmark_24 :
    |longFreeze.benchmark (1 / 20) (2 ^ 24) - 0.9334| < 0.00005 := by
  have hs := longFreeze_sampleFactor 21
  simp only [longFreeze_fixedPoint_24] at hs
  norm_num at hs
  have ht := longFreeze_tailSum 24 17 (by norm_num)
  norm_num [Finset.sum_range_succ, blockEnd] at ht
  obtain ⟨h1, h2⟩ := longFreeze_benchmark (i := 21) (s₁ := 62793989946251e-21) (s₂ := 62793989946252e-21)
    (t₁ := 550069292e-16) (t₂ := 550073873e-16) (q₁ := 0.9359435) (q₂ := 0.9359475) (by norm_num)
    (by norm_num; constructor <;> linarith [hs.1, hs.2]) (by norm_num)
    (by norm_num; constructor <;> linarith [ht.1, ht.2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 : (0.93339 : ℝ) < 2 * stdCDF (1.9599 * 0.9359435) - 1 := by
    refine lt_two_mul_stdCDF (p := 1.1698418) 6 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h4 : 2 * stdCDF (1.959967 * 0.9359475) - 1 < (0.93341 : ℝ) := by
    refine two_mul_stdCDF_lt (p := 1.1698551) 6 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  norm_num at h1 h2 h3 h4 ⊢
  rw [abs_lt]
  constructor <;> linarith

theorem longFreeze_fixedPoint_40 : fixedPoint (fun i => (2 + blockEnd (i + 3)) ^ 2)
    (fun i => 2 ^ (i + 4) - blockEnd (i + 3)) (fun i => (2 + 2 ^ (i + 4)) ^ 2)
    (8 * 10 ^ 28) (10 ^ 30) 37 = 935582520497844334 := by
  decide +kernel

 
theorem longFreeze_benchmark_40 :
    |longFreeze.benchmark (1 / 20) (2 ^ 40) - 0.9407| < 0.00005 := by
  have hs := longFreeze_sampleFactor 37
  simp only [longFreeze_fixedPoint_40] at hs
  norm_num at hs
  have ht := longFreeze_tailSum 40 17 (by norm_num)
  norm_num [Finset.sum_range_succ, blockEnd] at ht
  obtain ⟨h1, h2⟩ := longFreeze_benchmark (i := 37) (s₁ := 93558252049784e-26) (s₂ := 93558252049785e-26)
    (t₁ := 866132676e-21) (t₂ := 866139616e-21) (q₁ := 0.9621685) (q₂ := 0.9621725) (by norm_num)
    (by norm_num; constructor <;> linarith [hs.1, hs.2]) (by norm_num)
    (by norm_num; constructor <;> linarith [ht.1, ht.2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 : (0.94067 : ℝ) < 2 * stdCDF (1.9599 * 0.9621685) - 1 := by
    refine lt_two_mul_stdCDF (p := 1.1789572) 6 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h4 : 2 * stdCDF (1.959967 * 0.9621725) - 1 < (0.940682 : ℝ) := by
    refine two_mul_stdCDF_lt (p := 1.1789697) 6 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  norm_num at h1 h2 h3 h4 ⊢
  rw [abs_lt]
  constructor <;> linarith

end StepWeights

end CovarianceLoss.SpectralCollapse
