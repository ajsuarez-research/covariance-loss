import CovarianceLoss.SpectralCollapse.GainAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv










namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open scoped Topology

section Telescoping

 
theorem rpow_step_bounds {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    (x + 1) ^ (-(p + 1)) ≤ (x ^ (-p) - (x + 1) ^ (-p)) / p ∧
      (x ^ (-p) - (x + 1) ^ (-p)) / p ≤ x ^ (-(p + 1)) := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y : ℝ => -(y ^ (-p) / p)) (y ^ (-(p + 1))) y := by
    refine (((Real.hasDerivAt_rpow_const (p := -p) (Or.inl hy.ne')).div_const p).neg).congr_deriv ?_
    rw [show -p - 1 = -(p + 1) by ring]
    field_simp
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-p) / p))
    (fun y => y ^ (-(p + 1))) (lt_add_one x)
    (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    fun y hy => hd y (hx.trans hy.1)
  have hc0 : 0 < c := hx.trans hc1
  have he : (x ^ (-p) - (x + 1) ^ (-p)) / p = c ^ (-(p + 1)) := by
    rw [hc, add_sub_cancel_left, div_one]
    ring
  rw [he]
  exact ⟨Real.rpow_le_rpow_of_nonpos hc0 hc2.le (by linarith),
    Real.rpow_le_rpow_of_nonpos hx hc1.le (by linarith)⟩

theorem hasSum_rpow_telescope {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    HasSum (fun k : ℕ => ((b + k) ^ (-p) - (b + k + 1) ^ (-p)) / p) (b ^ (-p) / p) := by
  have h0 (k : ℕ) : 0 ≤ ((b + k) ^ (-p) - (b + k + 1) ^ (-p)) / p :=
    le_trans (by positivity) (rpow_step_bounds hp (by positivity : 0 < b + k)).1
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  have h1 (n : ℕ) : ∑ k ∈ range n, ((b + k) ^ (-p) - (b + k + 1) ^ (-p)) / p =
      (b ^ (-p) - (b + n) ^ (-p)) / p := by
    rw [← sum_div]
    congr 1
    have h2 := sum_range_sub' (fun k : ℕ => (b + (k : ℝ)) ^ (-p)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h2
    exact h2
  simp only [h1]
  have h2 : Tendsto (fun n : ℕ => (b + (n : ℝ)) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  simpa using (h2.const_sub (b ^ (-p))).div_const p

 
theorem tsum_rpow_bounds {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    Summable (fun k : ℕ => (b + k + 1) ^ (-(p + 1))) ∧
      (b + 1) ^ (-p) / p ≤ ∑' k : ℕ, (b + k + 1) ^ (-(p + 1)) ∧
      ∑' k : ℕ, (b + k + 1) ^ (-(p + 1)) ≤ b ^ (-p) / p := by
  have h1 := hasSum_rpow_telescope hp hb
  have h2 := hasSum_rpow_telescope (b := b + 1) hp (by linarith)
  have hle (k : ℕ) := (rpow_step_bounds hp (by positivity : 0 < b + k)).1
  have hs : Summable fun k : ℕ => (b + k + 1) ^ (-(p + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle h1.summable
  refine ⟨hs, ?_, ?_⟩
  · rw [← h2.tsum_eq]
    refine h2.summable.tsum_le_tsum (fun k => ?_) hs
    have h3 := (rpow_step_bounds hp (by positivity : 0 < b + k + 1)).2
    rwa [show b + 1 + (k : ℝ) = b + k + 1 by ring]
  · rw [← h1.tsum_eq]
    exact hs.tsum_le_tsum hle h1.summable

end Telescoping

namespace StepWeights

variable {w : StepWeights} {a ζ : ℝ}

 
noncomputable def power (ha : 0 ≤ a) (hζ : 0 ≤ ζ) : StepWeights where
  toFun i := (a + i + 1) ^ (-ζ)
  nonneg i := by positivity
  le_one i := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])
    (neg_nonpos.2 hζ)

theorem power_apply (ha : 0 ≤ a) (hζ : 0 ≤ ζ) (i : ℕ) :
    power ha hζ i = (a + i + 1) ^ (-ζ) := rfl

variable (ha : 0 ≤ a) (h1 : 1 / 2 < ζ) (h2 : ζ < 1) (hw : ∀ i, w i = (a + i + 1) ^ (-ζ))
include ha h1 hw

 
theorem power_tailSum_bounds {n : ℕ} (hn : 0 < n) :
    Summable (fun k => w (n + k) ^ 2) ∧
      (a + n + 1) ^ (-(2 * ζ - 1)) / (2 * ζ - 1) ≤ w.tailSum n ∧
      w.tailSum n ≤ (a + n) ^ (-(2 * ζ - 1)) / (2 * ζ - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 := tsum_rpow_bounds (p := 2 * ζ - 1) (b := a + n) (by linarith) (by positivity)
  have h4 (k : ℕ) : w (n + k) ^ 2 = (a + n + k + 1) ^ (-(2 * ζ - 1 + 1)) := by
    rw [hw, ← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [← add_assoc a]
    congr 1
    ring
  simp_rw [tailSum, h4]
  exact h3

 
theorem tendsto_power_tailSum :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * ζ - 1) * w.tailSum n) atTop (𝓝 (1 / (2 * ζ - 1))) := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  have h3 (b : ℝ) (hb : 0 ≤ b) : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * ζ - 1) *
      ((b + n) ^ (-(2 * ζ - 1)) / (2 * ζ - 1))) atTop (𝓝 (1 / (2 * ζ - 1))) := by
    have h4 := (((tendsto_natCast_div_add b).rpow_const (p := 2 * ζ - 1)
      (Or.inl one_ne_zero))).div_const (2 * ζ - 1)
    rw [Real.one_rpow] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.div_rpow hn'.le (by positivity), Real.rpow_neg (by positivity)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h3 (a + 1) (by linarith)) (h3 a ha) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show a + 1 + (n : ℝ) = a + n + 1 by ring]
    exact (power_tailSum_bounds ha h1 hw hn).2.1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_le_mul_of_nonneg_left (power_tailSum_bounds ha h1 hw hn).2.2 (by positivity)

theorem power_tailSum_pos {n : ℕ} (hn : 0 < n) : 0 < w.tailSum n := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  exact lt_of_lt_of_le (by positivity) (power_tailSum_bounds ha h1 hw hn).2.1

theorem tendsto_power_tailSum_zero : Tendsto w.tailSum atTop (𝓝 0) := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  have h3 : Tendsto (fun n : ℕ => (a + n) ^ (-(2 * ζ - 1)) / (2 * ζ - 1)) atTop (𝓝 0) := by
    have h4 := ((tendsto_rpow_neg_atTop hp).comp (tendsto_atTop_add_const_left _ a
      tendsto_natCast_atTop_atTop)).div_const (2 * ζ - 1)
    rwa [zero_div] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => w.tailSum_nonneg n) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (power_tailSum_bounds ha h1 hw hn).2.2

 
theorem tendsto_power_tailFactor :
    Tendsto (fun n : ℕ => w.tailFactor n / w.tailSum n) atTop (𝓝 1) := by
  have h3 := (tendsto_power_tailSum_zero ha h1 hw).const_sub 1
  rw [sub_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h4 := power_tailSum_pos ha h1 hw hn
    rw [le_div_iff₀ h4]
    nlinarith [(w.tailFactor_bounds (power_tailSum_bounds ha h1 hw hn).1).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h4 := power_tailSum_pos ha h1 hw hn
    exact (div_le_one h4).2 (w.tailFactor_bounds (power_tailSum_bounds ha h1 hw hn).1).2

 
theorem power_sq_div_tailSum_le {n : ℕ} (hn : 0 < n) :
    w n ^ 2 / w.tailSum n ≤ (2 * ζ - 1) / (a + n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 2 * ζ - 1 := by linarith
  have h3 : (0 : ℝ) < a + n + 1 := by positivity
  have h4 := power_tailSum_pos ha h1 hw hn
  rw [div_le_div_iff₀ h4 h3]
  have h5 : w n ^ 2 * (a + n + 1) = (a + n + 1) ^ (-(2 * ζ - 1)) := by
    rw [hw, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_add_one h3.ne']
    push_cast
    congr 1
    ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left (power_tailSum_bounds ha h1 hw hn).2.1 hp.le
  rwa [mul_div_cancel₀ _ hp.ne'] at h6

 
theorem tendsto_power_tailSum_sq :
    Tendsto (fun n : ℕ => w.tailSum (n ^ 2) / w.tailSum n) atTop (𝓝 0) := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  have h3 := tendsto_power_tailSum ha h1 hw
  have h4 := h3.comp (tendsto_pow_atTop (α := ℕ) two_ne_zero)
  have h5 := h4.div h3 (one_div_pos.2 hp).ne'
  have h6 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 * ζ - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have h7 := h5.mul h6
  rw [mul_zero] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h8 := (power_tailSum_pos ha h1 hw hn).ne'
  have h9 : (0 : ℝ) < (n : ℝ) ^ (2 * ζ - 1) := by positivity
  simp only [Function.comp_apply, Pi.div_apply]
  push_cast
  rw [← Real.rpow_natCast_mul hn'.le, mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast hn'.le,
    Real.rpow_neg hn'.le]
  field_simp



theorem power_biasFactor_le {n : ℕ} (hn : 0 < n) :
    w.biasFactor n ≤ Real.exp (-((1 + a) ^ (-ζ) * (n : ℝ) ^ (1 - ζ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : w.biasFactor n ≤ Real.exp (-∑ i ∈ range n, w i) := by
    rw [biasFactor, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => sub_nonneg.2 (w.le_one i)) fun i _ => Real.one_sub_le_exp_neg _
  refine h3.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have h4 (i : ℕ) (hi : i ∈ range n) : (1 + a) ^ (-ζ) * (n : ℝ) ^ (-ζ) ≤ w i := by
    rw [hw, ← Real.mul_rpow (by positivity) hn'.le]
    have h5 : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  calc (1 + a) ^ (-ζ) * (n : ℝ) ^ (1 - ζ) = ∑ _i ∈ range n, (1 + a) ^ (-ζ) * (n : ℝ) ^ (-ζ) := by
        rw [sum_const, card_range, nsmul_eq_mul, sub_eq_add_neg, Real.rpow_add hn', Real.rpow_one]
        ring
    _ ≤ _ := sum_le_sum h4

include h2

 
theorem tendsto_power_sampleFactor :
    Tendsto (fun n : ℕ => w.sampleFactor n / w n) atTop (𝓝 (1 / 2)) := by
  have hN (i : ℕ) : (0 : ℝ) < a + i + 1 := by positivity
  have hpos (i : ℕ) : 0 < w i := by rw [hw]; exact Real.rpow_pos_of_pos (hN i) _
  have hN1 : Tendsto (fun i : ℕ => a + (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hω : Tendsto (fun i => w i) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by linarith : 0 < ζ)).comp hN1).congr fun i => ?_
    rw [Function.comp_apply, hw]
  have hinv (i : ℕ) : (a + i + 1)⁻¹ = (a + i + 1) ^ (-(1 - ζ)) * w i := by
    rw [hw, ← Real.rpow_add (hN i), ← Real.rpow_neg_one]
    congr 1
    ring
  have hle (i : ℕ) : (a + i + 1)⁻¹ ≤ w i := by
    rw [hinv]
    exact mul_le_of_le_one_left (hpos i).le (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith))
  have hratio (i : ℕ) : 1 ≤ w i / w (i + 1) ∧ w i / w (i + 1) ≤ 1 + (a + i + 1)⁻¹ := by
    have h3 : w i / w (i + 1) = (1 + (a + i + 1)⁻¹) ^ ζ := by
      rw [hw, hw, Real.rpow_neg (hN i).le, Real.rpow_neg (hN (i + 1)).le, div_eq_mul_inv, inv_inv,
        mul_comm, ← div_eq_mul_inv, ← Real.div_rpow (hN (i + 1)).le (hN i).le]
      congr 1
      have := (hN i).ne'
      push_cast
      field_simp
      ring
    rw [h3]
    have h4 : (0 : ℝ) ≤ (a + i + 1)⁻¹ := by positivity
    refine ⟨Real.one_le_rpow (by linarith) (by linarith), ?_⟩
    refine (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) h2.le).trans ?_
    nlinarith
  have hcon : Tendsto (fun i : ℕ => |w.sampleFactor i / w i - 1 / 2|) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction (p := fun i => w i)
      (e := fun i : ℕ => ((a + i + 1) ^ (-(1 - ζ)) + 2 * w i) / 2) (fun i => abs_nonneg _)
      (Eventually.of_forall fun i => ⟨w.nonneg i, w.le_one i⟩) ?_ ?_ (Eventually.of_forall fun i => ?_)
    · exact tendsto_atTop_mono (fun n => sum_le_sum fun i _ => hle i) (tendsto_sum_inv_atTop ha)
    · have h3 := (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ζ)).comp hN1).add
        (hω.const_mul 2)).div_const 2
      simpa using h3
    · obtain ⟨h3, h4⟩ := hratio i
      have h5 := (hpos i).ne'
      have h6 := (hpos (i + 1)).ne'
      have h7 := w.le_one i
      have h8 := hle i
      have h9 : 0 < (a + i + 1)⁻¹ := inv_pos.2 (hN i)
      set ρ := w i / w (i + 1) with hρ
      set δ := w.sampleFactor i / w i - 1 / 2 with hδ
      have h10 : w.sampleFactor (i + 1) / w (i + 1) - 1 / 2 =
          (1 - w i) ^ 2 * ρ * δ + (ρ - 1 + w i ^ 2 * ρ) / 2 := by
        rw [sampleFactor_succ, hρ, hδ]
        field_simp
        ring
      have h11 : (1 - w i) ^ 2 * ρ ≤ 1 - w i := by
        have h12 : (1 - w i) * ρ ≤ 1 := by
          refine (mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h7)).trans ?_
          nlinarith [mul_pos (hpos i) h9]
        nlinarith [mul_le_mul_of_nonneg_left h12 (sub_nonneg.2 h7)]
      have h13 : 0 ≤ (1 - w i) ^ 2 * ρ := mul_nonneg (sq_nonneg _) (by linarith)
      have h14 : (ρ - 1 + w i ^ 2 * ρ) / 2 ≤ w i * (((a + i + 1) ^ (-(1 - ζ)) + 2 * w i) / 2) := by
        have h15 : ρ ≤ 2 := by linarith
        have h16 : ρ - 1 ≤ (a + i + 1) ^ (-(1 - ζ)) * w i := by
          rw [← hinv]
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h15 (sq_nonneg (w i))]
      rw [h10]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h13]
        exact mul_le_mul_of_nonneg_right h11 (abs_nonneg _)
      · rw [abs_of_nonneg (by nlinarith [mul_nonneg (sq_nonneg (w i)) (by linarith : 0 ≤ ρ)])]
        exact h14
  exact tendsto_iff_norm_sub_tendsto_zero.2 hcon

 
theorem tendsto_power_ratio :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ζ) * (w.sampleFactor n / w.tailSum n)) atTop
      (𝓝 ((2 * ζ - 1) / 2)) := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ ζ * w n) atTop (𝓝 1) := by
    have h4 := (tendsto_natCast_div_add (a + 1)).rpow_const (p := ζ) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h4
    refine h4.congr fun n => ?_
    rw [hw, show a + (n : ℝ) + 1 = a + 1 + n by ring, Real.rpow_neg (by positivity),
      Real.div_rpow n.cast_nonneg (by positivity), div_eq_mul_inv]
  have h4 := ((tendsto_power_sampleFactor ha h1 h2 hw).mul h3).div
    (tendsto_power_tailSum ha h1 hw) (one_div_pos.2 hp).ne'
  have h5 : 1 / 2 * 1 / (1 / (2 * ζ - 1)) = (2 * ζ - 1) / 2 := by field_simp
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : w n ≠ 0 := by rw [hw]; positivity
  have h7 := (power_tailSum_pos ha h1 hw hn).ne'
  have h8 : (n : ℝ) ^ (2 * ζ - 1) ≠ 0 := by positivity
  have h9 : (n : ℝ) ^ ζ = (n : ℝ) ^ (1 - ζ) * (n : ℝ) ^ (2 * ζ - 1) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  simp only [Pi.div_apply]
  rw [h9]
  field_simp

 
theorem tendsto_power_ratio_zero :
    Tendsto (fun n : ℕ => w.sampleFactor n / w.tailSum n) atTop (𝓝 0) := by
  have h3 := (tendsto_power_ratio ha h1 h2 hw).mul ((tendsto_rpow_neg_atTop
    (by linarith : 0 < 1 - ζ)).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, mul_right_comm, ← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero,
    one_mul]

 
theorem tendsto_power_bias_zero :
    Tendsto (fun n : ℕ => w.biasFactor n ^ 2 / w.tailSum n) atTop (𝓝 0) := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  have hq : 0 < 1 - ζ := by linarith
  set c := (1 + a) ^ (-ζ) with hc
  have hc0 : 0 < c := by positivity
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 - ζ)) ^ ((2 * ζ - 1) / (1 - ζ)) *
      Real.exp (-(2 * c) * (n : ℝ) ^ (1 - ζ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * ζ - 1) / (1 - ζ)) (2 * c)
      (by positivity)).comp ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  have h4 := h3.div (tendsto_power_tailSum ha h1 hw) (one_div_pos.2 hp).ne'
  rw [zero_div] at h4
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sq_nonneg _) (w.tailSum_nonneg n)) ?_ h4
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 := power_tailSum_pos ha h1 hw hn
  have h6 : (0 : ℝ) < (n : ℝ) ^ (2 * ζ - 1) := by positivity
  simp only [Pi.div_apply]
  rw [← Real.rpow_mul hn'.le, mul_div_cancel₀ _ hq.ne', mul_div_mul_left _ _ h6.ne']
  refine div_le_div_of_nonneg_right ?_ h5.le
  refine (pow_le_pow_left₀ (w.biasFactor_mem n).1 (power_biasFactor_le ha h1 hw hn) 2).trans ?_
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  push_cast
  ring

end StepWeights

end CovarianceLoss.SpectralCollapse
