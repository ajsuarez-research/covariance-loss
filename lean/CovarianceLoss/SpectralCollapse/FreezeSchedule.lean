import CovarianceLoss.SpectralCollapse.SampleAsymptotics
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log










namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open scoped Topology

 
def freezeBlock (j : ℕ) : Finset ℕ := Ico (2 ^ j) (2 ^ j + 2 ^ j / j)

 
def freezeSet : Set ℕ := {i | ∃ j, 3 ≤ j ∧ i ∈ freezeBlock j}

theorem card_freezeBlock (j : ℕ) : #(freezeBlock j) = 2 ^ j / j := by
  rw [freezeBlock, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem log_eq_of_mem_freezeBlock {i j : ℕ} (h : i ∈ freezeBlock j) : Nat.log 2 i = j := by
  rw [freezeBlock, mem_Ico] at h
  refine Nat.log_eq_of_pow_le_of_lt_pow h.1 (h.2.trans_le ?_)
  rw [pow_succ, mul_two]
  exact Nat.add_le_add_left (Nat.div_le_self _ _) _

theorem mem_freezeSet_iff {i : ℕ} : i ∈ freezeSet ↔
    3 ≤ Nat.log 2 i ∧ i < 2 ^ Nat.log 2 i + 2 ^ Nat.log 2 i / Nat.log 2 i := by
  constructor
  · rintro ⟨j, hj, h⟩
    rw [log_eq_of_mem_freezeBlock h]
    exact ⟨hj, (mem_Ico.1 h).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, mem_Ico.2 ⟨Nat.pow_log_le_self 2 ?_, h2⟩⟩
    rintro rfl
    simp at h1

instance : DecidablePred (· ∈ freezeSet) := fun _ => decidable_of_iff' _ mem_freezeSet_iff

 
def freeze (i : ℕ) : ℝ := if i ∈ freezeSet then 1 else 0

theorem freeze_nonneg (i : ℕ) : 0 ≤ freeze i := by
  rw [freeze]
  split_ifs <;> norm_num

theorem freeze_le_one (i : ℕ) : freeze i ≤ 1 := by
  rw [freeze]
  split_ifs <;> norm_num

 
def freezeCount (n : ℕ) : ℕ := #{i ∈ range n | i ∈ freezeSet}

theorem sum_freeze (n : ℕ) : ∑ i ∈ range n, freeze i = freezeCount n := by
  simp only [freeze]
  rw [sum_boole, freezeCount]

theorem freezeCount_le_sum (n : ℕ) :
    freezeCount n ≤ ∑ j ∈ Icc 3 (Nat.log 2 n), 2 ^ j / j := by
  have h : {i ∈ range n | i ∈ freezeSet} ⊆ (Icc 3 (Nat.log 2 n)).biUnion freezeBlock := by
    intro i hi
    obtain ⟨h1, j, hj, h2⟩ := mem_filter.1 hi
    refine mem_biUnion.2 ⟨j, mem_Icc.2 ⟨hj, ?_⟩, h2⟩
    rw [← log_eq_of_mem_freezeBlock h2]
    exact Nat.log_mono_right (mem_range.1 h1).le
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  simp [card_freezeBlock]

theorem sum_two_pow_div_le {J : ℕ} (hJ : 3 ≤ J) :
    ∑ j ∈ Icc 3 J, (2 : ℝ) ^ j / j ≤ 3 * 2 ^ J / J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    have h1 : (3 : ℝ) ≤ J := by exact_mod_cast hJ
    rw [sum_Icc_succ_top (by omega)]
    refine (add_le_add ih le_rfl).trans ?_
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h2 : (0 : ℝ) < 2 ^ J := by positivity
    rw [pow_succ]
    nlinarith [mul_nonneg h2.le (mul_nonneg (by linarith : (0 : ℝ) ≤ J + 1)
      (by linarith : (0 : ℝ) ≤ J - 3))]

 
theorem log_bounds_of_nat_log {n : ℕ} (hn : 8 ≤ n) :
    (Nat.log 2 n : ℝ) / 2 ≤ Real.log n ∧ Real.log n ≤ Nat.log 2 n := by
  have h0 : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hJ : (3 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h0
  have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  have h3 := Real.log_le_log (by positivity) h1
  have h4 := Real.log_le_log (by positivity : (0 : ℝ) < n) h2
  rw [Real.log_pow] at h3 h4
  push_cast at h4
  have h5 := Real.log_two_gt_d9
  have h6 := Real.log_two_lt_d9
  constructor <;> nlinarith

 
theorem freezeCount_le {n : ℕ} (hn : 8 ≤ n) : (freezeCount n : ℝ) ≤ 3 * (n / Real.log n) := by
  have h0 : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hJ : (3 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h0
  have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  obtain ⟨h2, h3⟩ := log_bounds_of_nat_log hn
  have h4 : (freezeCount n : ℝ) ≤ ∑ j ∈ Icc 3 (Nat.log 2 n), (2 : ℝ) ^ j / j := by
    refine (Nat.cast_le.2 (freezeCount_le_sum n)).trans ?_
    push_cast
    exact sum_le_sum fun j _ => Nat.cast_div_le.trans_eq (by push_cast; rfl)
  refine h4.trans ((sum_two_pow_div_le h0).trans ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (Nat.cast_nonneg _) h1 (by linarith) h3) (by norm_num)

 
theorem le_freezeCount {n : ℕ} (hn : 16 ≤ n) : 1 / 16 * (n / Real.log n) ≤ freezeCount n := by
  obtain ⟨J, hJ⟩ : ∃ J, Nat.log 2 n = J + 1 := ⟨Nat.log 2 n - 1, by
    have : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
    omega⟩
  have h0 : 3 ≤ J := by
    have : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
    omega
  have hJ3 : (3 : ℝ) ≤ J := by exact_mod_cast h0
  have h1 : 2 ^ (J + 1) ≤ n := hJ ▸ Nat.pow_log_le_self 2 (by omega)
  have h2 : (n : ℝ) ≤ 2 ^ (J + 2) := by
    have := (Nat.lt_pow_succ_log_self one_lt_two n).le
    rw [hJ] at this
    exact_mod_cast this
  have h3 : 2 ^ J / J ≤ freezeCount n := by
    rw [← card_freezeBlock]
    refine card_le_card fun i hi => mem_filter.2 ⟨mem_range.2 ?_, J, h0, hi⟩
    refine lt_of_lt_of_le ((mem_Ico.1 hi).2.trans_le ?_) h1
    rw [pow_succ, mul_two]
    exact Nat.add_le_add_left (Nat.div_le_self _ _) _
  have h4 : J ≤ 2 ^ J := Nat.lt_two_pow_self.le
  have h5 : (2 : ℝ) ^ J / (2 * J) ≤ (2 ^ J / J : ℕ) := by
    have h6 : 2 ^ J < J * (2 ^ J / J) + J := Nat.lt_mul_div_succ (2 ^ J) (by omega)
    have h7 : 1 ≤ 2 ^ J / J := Nat.div_pos h4 (by omega)
    have h8 : (2 : ℝ) ^ J < J * (2 ^ J / J : ℕ) + J := by exact_mod_cast h6
    have h9 : (1 : ℝ) ≤ (2 ^ J / J : ℕ) := by exact_mod_cast h7
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h6 := (log_bounds_of_nat_log (by omega : 8 ≤ n)).1
  rw [hJ] at h6
  push_cast at h6
  have h7 : (0 : ℝ) < Real.log n := by linarith
  refine le_trans ?_ (h5.trans (Nat.cast_le.2 h3))
  rw [← mul_div_assoc, div_le_div_iff₀ h7 (by positivity)]
  have h8 : (0 : ℝ) < 2 ^ J := by positivity
  rw [pow_add] at h2
  calc 1 / 16 * (n : ℝ) * (2 * J) ≤ 1 / 16 * (2 ^ J * 2 ^ 2) * (2 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    _ = 2 ^ J * (J / 2) := by ring
    _ ≤ 2 ^ J * Real.log n := mul_le_mul_of_nonneg_left (by linarith) h8.le

 
theorem freezeCount_isTheta :
    (fun n => (freezeCount n : ℝ)) =Θ[atTop] fun n : ℕ => n / Real.log n := by
  constructor
  · refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [eventually_ge_atTop 8] with n hn
    have h1 : 0 ≤ (n : ℝ) / Real.log n :=
      div_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h1]
    exact freezeCount_le hn
  · refine Asymptotics.IsBigO.of_bound 16 ?_
    filter_upwards [eventually_ge_atTop 16] with n hn
    have h1 : 0 ≤ (n : ℝ) / Real.log n :=
      div_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h1]
    linarith [le_freezeCount hn]

theorem tendsto_log_natCast : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

 
theorem tendsto_freezeCount_div :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, freeze i) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 3 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun i _ => freeze_nonneg i) (Nat.cast_nonneg n)) ?_ h1
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [sum_freeze, div_le_iff₀ hn']
  exact (freezeCount_le hn).trans_eq (by ring)

 
theorem tendsto_freezeCount_div_sqrt :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, freeze i) / √n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => √x / Real.log x) atTop atTop := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)
    refine h3.inv_tendsto_nhdsGT_zero.congr fun x => ?_
    rw [Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have h4 : Tendsto (fun n : ℕ => 1 / 16 * (√(n : ℝ) / Real.log n)) atTop atTop :=
    (h1.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h4
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [sum_freeze, le_div_iff₀ (Real.sqrt_pos.2 hn')]
  refine le_trans (le_of_eq ?_) (le_freezeCount hn)
  calc 1 / 16 * (√(n : ℝ) / Real.log n) * √n = 1 / 16 * (√(n : ℝ) * √n / Real.log n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hn'.le]

 
theorem tendsto_freeze_factors {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * (StepWeights.ofRefresh ha.le freeze freeze_nonneg freeze_le_one).sampleFactor n,
        (n : ℝ) * (StepWeights.ofRefresh ha.le freeze freeze_nonneg freeze_le_one).tailFactor n))
      atTop (𝓝 (1, 1)) :=
  (tendsto_mul_sampleFactor_one ha.le freeze_nonneg freeze_le_one ha tendsto_freezeCount_div).prodMk_nhds
    (tendsto_mul_tailFactor_one ha.le freeze_nonneg freeze_le_one tendsto_freezeCount_div)

end CovarianceLoss.SpectralCollapse
