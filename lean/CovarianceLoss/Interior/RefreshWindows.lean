import CovarianceLoss.Interior.CoinWindow
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Int.CardIntervalMod












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Intervention
open scoped ENNReal Topology

section Schedule

 
def horizon (k : ℕ) : ℕ :=
  2 ^ (16 * k * 4 ^ k)

 
def windowStart (k j : ℕ) : ℕ :=
  2 ^ (16 * k * 4 ^ k - 3 * (k * 4 ^ j))

 
def windowStop (k j : ℕ) : ℕ :=
  2 ^ (16 * k * 4 ^ k - k * 4 ^ j)

theorem horizon_zero : horizon 0 = 1 := by
  simp [horizon]

theorem horizon_pos (k : ℕ) : 0 < horizon k :=
  Nat.two_pow_pos _

theorem windowStart_pos (k j : ℕ) : 0 < windowStart k j :=
  Nat.two_pow_pos _

theorem windowStop_pos (k j : ℕ) : 0 < windowStop k j :=
  Nat.two_pow_pos _

theorem gap_le {k j : ℕ} (hj : j ≤ k) : k * 4 ^ j ≤ k * 4 ^ k :=
  Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by norm_num) hj)

 
theorem windowStart_mul {k j : ℕ} (hj : j ≤ k) :
    windowStart k j * 2 ^ (3 * (k * 4 ^ j)) = horizon k := by
  have h := gap_le hj
  rw [windowStart, horizon, ← pow_add, Nat.sub_add_cancel (by rw [mul_assoc]; omega)]

 
theorem windowStop_mul {k j : ℕ} (hj : j ≤ k) : windowStop k j * 2 ^ (k * 4 ^ j) = horizon k := by
  have h := gap_le hj
  rw [windowStop, horizon, ← pow_add, Nat.sub_add_cancel (by rw [mul_assoc]; omega)]

theorem horizon_strictMono : StrictMono horizon := by
  refine strictMono_nat_of_lt_succ fun k => Nat.pow_lt_pow_right (by norm_num) ?_
  have h : k * 4 ^ k ≤ k * 4 ^ (k + 1) :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by norm_num) k.le_succ)
  have h1 : 0 < 4 ^ (k + 1) := by positivity
  rw [mul_assoc, mul_assoc]
  nlinarith

theorem windowStart_le_windowStop (k j : ℕ) : windowStart k j ≤ windowStop k j :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

theorem windowStop_le_horizon (k j : ℕ) : windowStop k j ≤ horizon k :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

 
theorem lt_windowStart {k j : ℕ} (hj : j ≤ k) : k < windowStart k j := by
  refine Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  have h := gap_le hj
  have h1 : k * 1 ≤ k * 4 ^ k := Nat.mul_le_mul_left k (Nat.one_le_pow _ _ (by norm_num))
  rw [mul_assoc]
  omega

 
theorem succ_le_horizon (k : ℕ) : k + 1 ≤ horizon k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [horizon_zero]
  · have h1 := lt_windowStart le_rfl (k := k)
    have h2 := (windowStart_le_windowStop k k).trans (windowStop_le_horizon k k)
    omega

 
theorem horizon_lt_windowStart {k j : ℕ} (hj : j ≤ k + 1) :
    horizon k < windowStart (k + 1) j := by
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have h := gap_le hj
  have h1 : (k + 1) * 4 ^ (k + 1) = 4 * (k * 4 ^ k) + 4 * 4 ^ k := by ring
  have h2 : 0 < 4 ^ k := by positivity
  rw [mul_assoc, mul_assoc]
  omega

 
theorem windowStop_le_windowStart {k j j' : ℕ} (h : j < j') :
    windowStop k j' ≤ windowStart k j := by
  refine Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left ?_ _)
  have h1 : 4 ^ (j + 1) ≤ 4 ^ j' := Nat.pow_le_pow_right (by norm_num) h
  have h2 := Nat.mul_le_mul_left k h1
  rw [pow_succ] at h2
  have h3 : k * (4 ^ j * 4) = 4 * (k * 4 ^ j) := by ring
  omega

 
theorem horizon_mul_le_windowStart {k j : ℕ} (hj : j ≤ k + 1) :
    horizon k * 2 ^ (k + 1) ≤ windowStart (k + 1) j := by
  rw [horizon, windowStart, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h := gap_le hj
  have h1 : (k + 1) * 4 ^ (k + 1) = 4 * (k * 4 ^ k) + 4 * 4 ^ k := by ring
  have h2 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
  rw [mul_assoc, mul_assoc]
  omega

theorem four_pow_le_windowStart {k j : ℕ} (hj : j ≤ k) : 4 ^ k ≤ windowStart k j := by
  have h := gap_le hj
  have h1 : k * 1 ≤ k * 4 ^ k := Nat.mul_le_mul_left k (Nat.one_le_pow _ _ (by norm_num))
  calc 4 ^ k = 2 ^ (2 * k) := by
        rw [pow_mul]
        norm_num
    _ ≤ windowStart k j := Nat.pow_le_pow_right (by norm_num) (by
        rw [mul_assoc]
        omega)

 
theorem horizon_mul_windowStart_le {k j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ k) :
    horizon k * windowStart k j * 4 ^ (2 * k) ≤ windowStop k j ^ 2 := by
  rw [horizon, windowStart, windowStop, show 4 ^ (2 * k) = 2 ^ (4 * k) by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf, ← pow_add, ← pow_add, ← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h := gap_le hj
  have h2 : k * 4 ≤ k * 4 ^ j := Nat.mul_le_mul_left k (by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h1)
  rw [mul_assoc]
  omega

end Schedule

section Index

 
def codeValue (k : ℕ) (ω : ℕ → Bool) : ℕ :=
  ∑ m ∈ range k, if ω m = true then 2 ^ m else 0

 
def windowIndex (k : ℕ) (ω : ℕ → Bool) : ℕ :=
  1 + codeValue k ω % k

theorem dependsOn_codeValue (k : ℕ) : DependsOn (codeValue k) (range k : Set ℕ) :=
  fun _ _ h => sum_congr rfl fun m hm => by rw [h m hm]

theorem dependsOn_windowIndex (k : ℕ) : DependsOn (windowIndex k) (range k : Set ℕ) :=
  fun _ _ h => by rw [windowIndex, windowIndex, dependsOn_codeValue k h]

theorem one_le_windowIndex (k : ℕ) (ω : ℕ → Bool) : 1 ≤ windowIndex k ω :=
  Nat.le_add_right _ _

theorem windowIndex_le {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → Bool) : windowIndex k ω ≤ k := by
  have h := Nat.mod_lt (codeValue k ω) hk
  rw [windowIndex]
  omega

theorem codeValue_eq_sum_filter (k : ℕ) (ω : ℕ → Bool) :
    codeValue k ω = ∑ m ∈ range k with ω m = true, 2 ^ m :=
  (sum_filter _ _).symm

theorem codeValue_lt (k : ℕ) (ω : ℕ → Bool) : codeValue k ω < 2 ^ k := by
  rw [codeValue_eq_sum_filter]
  exact Nat.geomSum_lt le_rfl fun m hm => mem_range.1 (mem_of_mem_filter m hm)

theorem measurable_codeValue (k : ℕ) : Measurable (codeValue k) :=
  Finset.measurable_fun_sum _ fun m _ =>
    (measurable_of_countable fun b : Bool => if b = true then 2 ^ m else 0).comp
      (measurable_pi_apply m)

theorem measurable_windowIndex (k : ℕ) : Measurable (windowIndex k) :=
  (measurable_of_countable fun v : ℕ => 1 + v % k).comp (measurable_codeValue k)

 
theorem eq_of_codeValue_eq {k : ℕ} {ω ω' : ℕ → Bool} (h : codeValue k ω = codeValue k ω') :
    ∀ m ∈ range k, ω m = ω' m := by
  rw [codeValue_eq_sum_filter, codeValue_eq_sum_filter] at h
  have h1 := geomSum_injective le_rfl h
  intro m hm
  have h2 := Finset.ext_iff.1 h1 m
  simp only [mem_filter, hm, true_and] at h2
  exact Bool.eq_iff_iff.2 h2

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  cases b <;> simp [fairCoin]

theorem measureReal_codeValue_le (k v : ℕ) :
    coinLaw.real {ω | codeValue k ω = v} ≤ (2 ^ k)⁻¹ := by
  rcases Set.eq_empty_or_nonempty {ω | codeValue k ω = v} with h | ⟨ω₀, h0⟩
  · rw [h, measureReal_empty]
    positivity
  · have h1 : {ω | codeValue k ω = v} ⊆ Set.pi (range k) fun m => {ω₀ m} := fun ω hω m hm =>
      eq_of_codeValue_eq ((show codeValue k ω = v from hω).trans
        (show codeValue k ω₀ = v from h0).symm) m hm
    refine (measureReal_mono h1 (measure_ne_top _ _)).trans_eq ?_
    rw [measureReal_def, Measure.infinitePi_pi _ fun m _ => measurableSet_singleton _]
    simp [fairCoin_singleton]

 
theorem measureReal_windowIndex_le {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    coinLaw.real {ω | windowIndex k ω = j} ≤ 2 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set s : Finset ℕ := {v ∈ range (2 ^ k) | v ≡ j - 1 [MOD k]} with hs
  have h1 : {ω | windowIndex k ω = j} ⊆ ⋃ v ∈ s, {ω | codeValue k ω = v} := fun ω hω => by
    refine Set.mem_biUnion (x := codeValue k ω) ?_ rfl
    rw [Set.mem_ofPred_eq, windowIndex] at hω
    have h2 : j - 1 = codeValue k ω % k := by omega
    simp only [hs, coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨codeValue_lt k ω, by rw [h2]; exact (Nat.mod_modEq _ _).symm⟩
  have h2 : (#s : ℝ) ≤ 2 * (2 ^ k / k) := by
    have h3 : #s ≤ 2 ^ k / k + 1 := by
      rw [hs, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hk]
      split_ifs <;> omega
    have h4 : ((2 ^ k / k : ℕ) : ℝ) ≤ 2 ^ k / k := by
      have h := Nat.cast_div_le (α := ℝ) (m := 2 ^ k) (n := k)
      push_cast at h
      exact h
    have h5 : (1 : ℝ) ≤ 2 ^ k / k := by
      rw [one_le_div hk0]
      exact_mod_cast Nat.lt_two_pow_self.le
    have h6 : (#s : ℝ) ≤ ((2 ^ k / k : ℕ) : ℝ) + 1 := by exact_mod_cast h3
    linarith
  calc _ ≤ coinLaw.real (⋃ v ∈ s, {ω | codeValue k ω = v}) :=
        measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ v ∈ s, coinLaw.real {ω | codeValue k ω = v} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ s, (2 ^ k : ℝ)⁻¹ := sum_le_sum fun v _ => measureReal_codeValue_le k v
    _ = #s * (2 ^ k : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 ^ k / k) * (2 ^ k : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 / k := by field_simp

end Index

section Refreshes

 
def Refreshes (i : ℕ) (ω : ℕ → Bool) : Prop :=
  ∃ k, 1 ≤ k ∧ windowStart k (windowIndex k ω) ≤ i ∧ i < windowStop k (windowIndex k ω)



theorem dependsOn_refreshes (i : ℕ) : DependsOn (Refreshes i) (range i : Set ℕ) := by
  have h (ω ω' : ℕ → Bool) (h : ∀ m ∈ (range i : Set ℕ), ω m = ω' m) (hω : Refreshes i ω) :
      Refreshes i ω' := by
    obtain ⟨k, hk, h1, h2⟩ := hω
    have h3 : k < i := (lt_windowStart (windowIndex_le hk ω)).trans_le h1
    have h4 : windowIndex k ω = windowIndex k ω' := dependsOn_windowIndex k fun m hm =>
      h m (mem_coe.2 (mem_range.2 ((mem_range.1 (mem_coe.1 hm)).trans h3)))
    rw [h4] at h1 h2
    exact ⟨k, hk, h1, h2⟩
  exact fun ω ω' hω => propext ⟨h ω ω' hω, h ω' ω fun m hm => (hω m hm).symm⟩

 
theorem between_horizons {i k j : ℕ} (hj : j ≤ k + 1) (h1 : windowStart (k + 1) j ≤ i)
    (h2 : i < windowStop (k + 1) j) : horizon k < i ∧ i < horizon (k + 1) :=
  ⟨(horizon_lt_windowStart hj).trans_le h1, h2.trans_le (windowStop_le_horizon _ _)⟩

 
theorem refreshes_iff {i k : ℕ} (h1 : horizon k ≤ i) (h2 : i < horizon (k + 1)) (ω : ℕ → Bool) :
    Refreshes i ω ↔ windowStart (k + 1) (windowIndex (k + 1) ω) ≤ i ∧
      i < windowStop (k + 1) (windowIndex (k + 1) ω) := by
  constructor
  · rintro ⟨l, hl, h3, h4⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨h5, h6⟩ := between_horizons (windowIndex_le hl ω) h3 h4
    have h7 : m < k + 1 := horizon_strictMono.lt_iff_lt.1 (h5.trans h2)
    have h8 : k < m + 1 := horizon_strictMono.lt_iff_lt.1 (h1.trans_lt h6)
    obtain rfl : m = k := by omega
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨k + 1, Nat.le_add_left 1 k, h3, h4⟩



theorem measureReal_refreshes_le {i K : ℕ} (hK : 1 ≤ K) (hi : horizon K ≤ i) :
    coinLaw.real {ω | Refreshes i ω} ≤ 2 / K := by
  rcases Set.eq_empty_or_nonempty {ω | Refreshes i ω} with h | ⟨ω₀, h0⟩
  · rw [h, measureReal_empty]
    positivity
  · obtain ⟨l, hl, h1, h2⟩ := h0
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨h3, h4⟩ := between_horizons (windowIndex_le hl ω₀) h1 h2
    have hKm : K < m + 1 := horizon_strictMono.lt_iff_lt.1 (hi.trans_lt h4)
    have h5 : {ω | Refreshes i ω} ⊆ {ω | windowIndex (m + 1) ω = windowIndex (m + 1) ω₀} := by
      intro ω hω
      obtain ⟨h6, h7⟩ := (refreshes_iff h3.le h4 ω).1 hω
      rw [Set.mem_ofPred_eq]
      rcases lt_trichotomy (windowIndex (m + 1) ω) (windowIndex (m + 1) ω₀) with h8 | h8 | h8
      · have h9 := windowStop_le_windowStart (k := m + 1) h8
        omega
      · exact h8
      · have h9 := windowStop_le_windowStart (k := m + 1) h8
        omega
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    refine (measureReal_mono h5 (measure_ne_top _ _)).trans
      ((measureReal_windowIndex_le hl _).trans ?_)
    refine div_le_div_of_nonneg_left zero_le_two hK0 ?_
    exact_mod_cast hKm.le

 
theorem tendsto_measureReal_refreshes :
    Tendsto (fun i => coinLaw.real {ω | Refreshes i ω}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n =>
    hu.trans_le measureReal_nonneg, fun u hu => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / u)
  have hK0 : (0 : ℝ) < K := (div_pos two_pos hu).trans hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  filter_upwards [eventually_ge_atTop (horizon K)] with i hi
  refine (measureReal_refreshes_le hK1 hi).trans_lt ?_
  rw [div_lt_iff₀ hu] at hK
  rw [div_lt_iff₀ hK0]
  linarith

end Refreshes

end CovarianceLoss.Interior
