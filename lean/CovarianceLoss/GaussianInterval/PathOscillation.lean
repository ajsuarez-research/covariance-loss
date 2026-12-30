import CovarianceLoss.GaussianInterval.BlockMaximal
import CovarianceLoss.GaussianInterval.SkorokhodPath












namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset unitInterval

open scoped Topology ENNReal

section Clock

variable {s : ℝ}

 
theorem clock_block_le (hs : 0 < s) {r u : I} {a K : ℕ} (ha : clockIndex s r = a)
    (hK : ((a + K : ℕ) : ℕ∞) ≤ clockIndex s u) :
    s * ((s + a)⁻¹ - (s + a + K)⁻¹) ≤ u - r + 1 / s := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 := (natCast_le_clockIndex_iff hs).1 hK
  have h2 : ¬((a + 1 : ℕ) : ℕ∞) ≤ clockIndex s r := by
    rw [ha, Nat.cast_le]
    exact Nat.not_succ_le_self a
  rw [natCast_le_clockIndex_iff hs, not_le] at h2
  push_cast at h1 h2
  have h3 : s * (s + a)⁻¹ ≤ s * (s + a + 1)⁻¹ + 1 / s := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← sub_le_iff_le_add', div_sub_div _ _ (by positivity)
      (by positivity), div_le_div_iff₀ (by positivity) hs]
    nlinarith
  have h4 : s * (s + a + 1)⁻¹ = 1 - (a + 1) / (s + (a + 1)) := by
    rw [← add_assoc, eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div,
      div_eq_one_iff_eq (by positivity)]
    ring
  have h5 : s * (s + a + K)⁻¹ = 1 - (a + K) / (s + (a + K)) := by
    rw [← add_assoc, eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div,
      div_eq_one_iff_eq (by positivity)]
    ring
  rw [mul_sub, h5]
  linarith

 
theorem exists_clockIndex_gridPoint {k j : ℕ} (hj : j < k) :
    ∃ a : ℕ, clockIndex s (gridPoint k j) = a := by
  have h : (gridPoint k j : ℝ) < 1 := by
    rw [coe_gridPoint hj.le, div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt hj)]
    exact_mod_cast hj
  exact ⟨_, clockIndex_of_lt h⟩

end Clock

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



noncomputable def urnPath (s : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) (c : ℝ) (Θ : Ω → ℝ) (ω : Ω) :
    SkorokhodSpace :=
  embedPath s (fun k => √n * (X k ω - c)) (√n * (Θ ω - c))

theorem tendsto_scaled {X : ℕ → Ω → ℝ} {Θ : Ω → ℝ} {ω : Ω}
    (h : Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (n : ℕ) (c : ℝ) :
    Tendsto (fun k => √n * (X k ω - c)) atTop (𝓝 (√n * (Θ ω - c))) :=
  (h.sub_const c).const_mul _

namespace HarmonicPath

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}
  {Θ : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
 
theorem scaledMartingale (h : HarmonicPath μ ℱ X Y D s B c w) (n : ℕ) :
    BoundedMartingale μ ℱ (fun k ω => √n * (X k ω - c)) fun k => √n * (2 * B / (s + k + 1)) where
  start := h.mean_start.mono fun ω hω => by rw [hω, sub_self, mul_zero]
  adapted k := ((h.mean_adapted k).sub stronglyMeasurable_const).const_mul _
  bound k := (h.mean_step k).mono fun ω hω => by
    rw [← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _)
  centred k := by
    have h1 : (fun ω => √n * (X (k + 1) ω - c) - √n * (X k ω - c)) =
        √(n : ℝ) • fun ω => X (k + 1) ω - X k ω := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right]
    rw [h1]
    filter_upwards [condExp_smul (μ := μ) √(n : ℝ) (fun ω => X (k + 1) ω - X k ω) (ℱ k),
      h.mean_centred k] with ω h2 h3
    rw [h2, Pi.smul_apply, h3]
    simp

 
theorem sum_scaled_bound_le (hs : 0 < s) (B : ℝ) {n : ℕ} (hn : (n : ℝ) ≤ s) {r u : I} {a K : ℕ}
    (ha : clockIndex s r = a) (hK : ((a + K : ℕ) : ℕ∞) ≤ clockIndex s u) :
    ∑ j ∈ range K, (√n * (2 * B / (s + (a + j : ℕ) + 1))) ^ 2 ≤ 4 * B ^ 2 * (u - r + 1 / s) := by
  have h1 : ∑ j ∈ range K, (√n * (2 * B / (s + (a + j : ℕ) + 1))) ^ 2 =
      4 * B ^ 2 * (n * ∑ j ∈ range K, ((s + a + j + 1) ^ 2)⁻¹) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_pow, div_eq_mul_inv, Nat.cast_add,
      ← add_assoc]
    ring
  have h2 := sum_inv_sq_le (by positivity : 0 < s + a) K
  have h3 : 0 ≤ ∑ j ∈ range K, ((s + a + j + 1) ^ 2)⁻¹ := sum_nonneg fun _ _ => by positivity
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (n : ℝ) * ∑ j ∈ range K, ((s + a + j + 1) ^ 2)⁻¹
      ≤ s * ∑ j ∈ range K, ((s + a + j + 1) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hn h3
    _ ≤ s * ((s + a)⁻¹ - (s + a + K)⁻¹) := mul_le_mul_of_nonneg_left h2 hs.le
    _ ≤ u - r + 1 / s := clock_block_le hs ha hK

 
theorem measure_oscillation_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {k : ℕ}
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ∃ t, ε < |urnPath s n X c Θ ω t -
        urnPath s n X c Θ ω (gridPoint k (blockIndex k t))|} ≤
      ENNReal.ofReal (k * (3 * (4 * B ^ 2 * (1 / k + 1 / s)) ^ 2 / ε ^ 4)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  choose! a ha using fun j (hj : j < k) => exists_clockIndex_gridPoint (s := s) hj
  set E : ℕ → Set Ω := fun j => {ω | ∃ i : ℕ,
    ((a j + i : ℕ) : ℕ∞) ≤ clockIndex s (gridPoint k (j + 1)) ∧
      ε < |√n * (X (a j + i) ω - c) - √n * (X (a j) ω - c)|} with hE
  have h1 (j : ℕ) (hj : j ∈ range k) :
      μ (E j) ≤ ENNReal.ofReal (3 * (4 * B ^ 2 * (1 / k + 1 / s)) ^ 2 / ε ^ 4) := by
    refine (h.scaledMartingale n).measure_exists_lt_abs_sub_le (a j) _ hε fun K hK => ?_
    refine (sum_scaled_bound_le hs B hn (ha j (mem_range.1 hj)) hK).trans (le_of_eq ?_)
    rw [coe_gridPoint (mem_range.1 hj).le, coe_gridPoint (mem_range.1 hj)]
    push_cast
    ring
  have h2 : μ {ω | ∃ t, ε < |urnPath s n X c Θ ω t -
      urnPath s n X c Θ ω (gridPoint k (blockIndex k t))|} ≤ μ (⋃ j ∈ range k, E j) := by
    refine measure_mono_ae ?_
    filter_upwards [hΘ] with ω hω hosc
    obtain ⟨t, ht⟩ := hosc
    have hω' := tendsto_scaled hω n c
    have hj : blockIndex k t < k := (blockIndex_le k t).trans_lt (Nat.sub_lt hk Nat.one_pos)
    have hmem := gridPoint_blockIndex_mem hk t
    refine Set.mem_iUnion₂.2 ⟨blockIndex k t, mem_range.2 hj, ?_⟩
    have h3 : clockIndex s (gridPoint k (blockIndex k t)) ≤ clockIndex s t :=
      monotone_clockIndex hs hmem.1
    have h4 : clockIndex s t ≤ clockIndex s (gridPoint k (blockIndex k t + 1)) := by
      refine monotone_clockIndex hs (Subtype.coe_le_coe.1 ?_)
      rw [coe_gridPoint hj]
      refine hmem.2.trans (le_of_eq ?_)
      rw [coe_gridPoint hj.le]
      push_cast
      ring
    rw [ha _ hj] at h3
    rw [urnPath, embedPath_apply hs hω', embedPath_apply hs hω', ha _ hj, extendSeq_natCast] at ht
    rw [hE, Set.mem_ofPred_eq]
    induction hi : clockIndex s t using ENat.recTopCoe with
    | top =>
      rw [hi, extendSeq_top] at ht
      rw [hi, top_le_iff] at h4
      have h5 := ((hω'.sub_const (√n * (X (a (blockIndex k t)) ω - c))).abs).eventually_const_lt ht
      obtain ⟨N, hN⟩ := eventually_atTop.1 h5
      refine ⟨N, ?_, hN _ (Nat.le_add_left _ _)⟩
      rw [h4]
      exact le_top
    | coe i =>
      rw [hi, extendSeq_natCast] at ht
      rw [hi] at h3 h4
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 h3)
      rw [hd] at ht h4
      exact ⟨d, h4, ht⟩
  calc _ ≤ μ (⋃ j ∈ range k, E j) := h2
    _ ≤ ∑ j ∈ range k, μ (E j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range k, ENNReal.ofReal (3 * (4 * B ^ 2 * (1 / k + 1 / s)) ^ 2 / ε ^ 4) :=
        sum_le_sum h1
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul hk'.le, ENNReal.ofReal_natCast]

end HarmonicPath

end CovarianceLoss.GaussianInterval
