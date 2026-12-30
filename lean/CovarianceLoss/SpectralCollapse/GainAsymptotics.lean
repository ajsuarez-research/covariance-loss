import CovarianceLoss.SpectralCollapse.StepAsymptotics
import CovarianceLoss.SpectralCollapse.StepSampling
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.NumberTheory.Harmonic.Bounds
















namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open scoped Topology

 
theorem tendsto_zero_of_contraction {x p e : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hp : ∀ᶠ i in atTop, 0 ≤ p i ∧ p i ≤ 1)
    (hsum : Tendsto (fun n => ∑ i ∈ range n, p i) atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, x (i + 1) ≤ (1 - p i) * x i + p i * e i) : Tendsto x atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hx n),
    fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and (h.and (he.eventually_le_const (half_pos hε))))
  have hu (n : ℕ) (hn : n ≥ N) : x (n + 1) - ε / 2 ≤ (1 - p n) * (x n - ε / 2) + 0 := by
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hN n hn
    nlinarith [mul_le_mul_of_nonneg_left h3 h1]
  have hbd (n : ℕ) (hn : N ≤ n) :
      x n ≤ ε / 2 + x N * Real.exp (∑ i ∈ range N, p i - ∑ i ∈ range n, p i) := by
    have h1 := discrete_gronwall_prod_general (u := fun n => x n - ε / 2) (c := fun n => 1 - p n)
      (b := fun _ => 0) hu (fun n hn => sub_nonneg.2 (hN n hn).1.2) hn
    simp only [zero_mul, sum_const_zero, add_zero] at h1
    have h2 : 0 ≤ ∏ i ∈ Ico N n, (1 - p i) :=
      prod_nonneg fun i hi => sub_nonneg.2 (hN i (mem_Ico.1 hi).1).1.2
    have h3 : ∏ i ∈ Ico N n, (1 - p i) ≤
        Real.exp (∑ i ∈ range N, p i - ∑ i ∈ range n, p i) := by
      rw [← neg_sub, ← sum_Ico_eq_sub _ hn, ← sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod₀ (fun i hi => sub_nonneg.2 (hN i (mem_Ico.1 hi).1).1.2)
        fun i _ => Real.one_sub_le_exp_neg _
    nlinarith [mul_le_mul_of_nonneg_left h3 (hx N), mul_nonneg hε.le h2]
  have hlim : Tendsto (fun n => ε / 2 + x N *
      Real.exp (∑ i ∈ range N, p i - ∑ i ∈ range n, p i)) atTop (𝓝 (ε / 2 + x N * 0)) :=
    ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (∑ i ∈ range N, p i)
      (tendsto_neg_atTop_atBot.comp hsum))).const_mul (x N)).const_add (ε / 2)
  rw [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (half_lt_self hε), eventually_ge_atTop N] with n h1 h2
  exact (hbd n h2).trans_lt h1

section HarmonicSum

variable {a : ℝ}

 
theorem log_sub_log_le_sum (ha : 0 ≤ a) (n : ℕ) :
    Real.log (a + n + 1) - Real.log (a + 1) ≤ ∑ i ∈ range n, (a + i + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 : (0 : ℝ) < a + (n + 1 : ℕ) + 1 := by positivity
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at h3
    have h4 : (a + (n + 1 : ℕ) + 1) / (a + n + 1) - 1 = (a + n + 1)⁻¹ := by
      push_cast
      field_simp
      ring
    linarith

 
theorem sum_le_one_add_log (ha : 0 ≤ a) (n : ℕ) :
    ∑ i ∈ range n, (a + i + 1)⁻¹ ≤ 1 + Real.log n := by
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic]
  push_cast
  exact sum_le_sum fun i _ => inv_anti₀ (by positivity) (by linarith)

theorem tendsto_sum_inv_atTop (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, (a + i + 1)⁻¹) atTop atTop := by
  refine tendsto_atTop_mono (log_sub_log_le_sum ha) (tendsto_atTop_add_const_right _ _ ?_)
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))

theorem tendsto_natCast_div_add (a : ℝ) : Tendsto (fun n : ℕ => (n / (a + n) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1
  have h5 := h4.const_sub 1
  rw [sub_zero] at h5
  refine h5.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with n hn
  rw [eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne']
  ring

end HarmonicSum

namespace StepWeights

variable {w : StepWeights} {a g : ℝ}

 
noncomputable def gain (h0 : 0 ≤ g) (h1 : g ≤ a + 1) : StepWeights where
  toFun i := g / (a + i + 1)
  nonneg i := div_nonneg h0 (by linarith [Nat.cast_nonneg (α := ℝ) i])
  le_one i := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
    (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem gain_apply (h0 : 0 ≤ g) (h1 : g ≤ a + 1) (i : ℕ) : gain h0 h1 i = g / (a + i + 1) := rfl

 
theorem ofRefresh_const {c : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ 1 - c) (h1 : 1 - c ≤ 1) (i : ℕ) :
    ofRefresh ha (fun _ => 1 - c) (fun _ => h0) (fun _ => h1) i = c / (a + i + 1) := by
  rw [ofRefresh_apply, sub_sub_cancel]

 
theorem abs_mul_tailFactor_sub_sq_le (ha : 0 ≤ a) (hw : ∀ i, w i = g / (a + i + 1)) {n : ℕ}
    (hn : 0 < n) : |n * w.tailFactor n - g ^ 2| ≤ (g ^ 2 * (a + 1) + g ^ 4) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < a + n := by positivity
  obtain ⟨h1, h2, h3⟩ := tsum_inv_sq_bounds hb
  have h4 (k : ℕ) : w (n + k) ^ 2 = g ^ 2 * ((a + n + k + 1) ^ 2)⁻¹ := by
    rw [hw, div_pow, div_eq_mul_inv]
    push_cast
    rw [← add_assoc a]
  have hs : Summable fun k => w (n + k) ^ 2 := by
    simp_rw [h4]
    exact h1.mul_left _
  have h5 : w.tailSum n = g ^ 2 * ∑' k : ℕ, ((a + n + k + 1) ^ 2)⁻¹ := by
    rw [tailSum, ← tsum_mul_left]
    exact tsum_congr h4
  obtain ⟨h6, h7⟩ := w.tailFactor_bounds hs
  set T := ∑' k : ℕ, ((a + n + k + 1) ^ 2)⁻¹ with hT
  have hT0 : 0 ≤ T := le_trans (by positivity) h2
  have hT1 : T ≤ (n : ℝ)⁻¹ := h3.trans (inv_anti₀ hn' (by linarith))
  have h8 : (n : ℝ) * T ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hT1 hn'.le
    rwa [mul_inv_cancel₀ hn'.ne'] at this
  have h9 : 1 - (a + 1) / n ≤ n * T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hn'.le)
    have h10 : (0 : ℝ) < a + n + 1 := by positivity
    rw [sub_le_iff_le_add, ← div_eq_mul_inv, div_add_div _ _ h10.ne' hn'.ne',
      le_div_iff₀ (by positivity)]
    nlinarith
  have h10 : (n : ℝ) * w.tailSum n ^ 2 ≤ g ^ 4 / n := by
    rw [h5, le_div_iff₀ hn']
    calc (n : ℝ) * (g ^ 2 * T) ^ 2 * n = g ^ 4 * (n * T) ^ 2 := by ring
      _ ≤ g ^ 4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h8) (by positivity)
      _ = g ^ 4 := mul_one _
  rw [abs_le, add_div]
  have hg : 0 ≤ g ^ 2 := sq_nonneg g
  have h11 : g ^ 2 * (1 - (a + 1) / n) ≤ n * w.tailSum n := by
    rw [h5]
    calc g ^ 2 * (1 - (a + 1) / n) ≤ g ^ 2 * (n * T) := mul_le_mul_of_nonneg_left h9 hg
      _ = _ := by ring
  have h12 : (n : ℝ) * w.tailSum n ≤ g ^ 2 := by
    rw [h5]
    calc (n : ℝ) * (g ^ 2 * T) = g ^ 2 * (n * T) := by ring
      _ ≤ _ := mul_le_of_le_one_right hg h8
  have h13 : g ^ 2 * (a + 1) / n = g ^ 2 * ((a + 1) / n) := mul_div_assoc _ _ _
  have h14 : 0 ≤ g ^ 2 * (a + 1) / n := by positivity
  have h15 : 0 ≤ g ^ 4 / n := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h6 hn'.le]
  · nlinarith [mul_le_mul_of_nonneg_left h7 hn'.le]

 
theorem tendsto_mul_tailFactor_gain (ha : 0 ≤ a) (hw : ∀ i, w i = g / (a + i + 1)) :
    Tendsto (fun n : ℕ => n * w.tailFactor n) atTop (𝓝 (g ^ 2)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n =>
    norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat (g ^ 2 * (a + 1) + g ^ 4)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact abs_mul_tailFactor_sub_sq_le ha hw hn

 
theorem biasFactor_le_rpow (ha : 0 ≤ a) (h0 : 0 ≤ g) (hw : ∀ i, w i = g / (a + i + 1)) (n : ℕ) :
    w.biasFactor n ≤ ((a + 1) / (a + n + 1)) ^ g := by
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (0 : ℝ) < a + 1 := by positivity
  have h3 : w.biasFactor n ≤ Real.exp (-(g * ∑ i ∈ range n, (a + i + 1)⁻¹)) := by
    rw [biasFactor, mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => sub_nonneg.2 (w.le_one i)) fun i _ => ?_
    rw [hw, div_eq_mul_inv]
    exact Real.one_sub_le_exp_neg _
  refine h3.trans ?_
  rw [Real.rpow_def_of_pos (div_pos h2 h1), Real.log_div h2.ne' h1.ne']
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left (log_sub_log_le_sum ha n) h0]

 
theorem biasFactor_isBigO (ha : 0 ≤ a) (h0 : 0 ≤ g) (hw : ∀ i, w i = g / (a + i + 1)) :
    w.biasFactor =O[atTop] fun n : ℕ => (n : ℝ) ^ (-g) := by
  refine Asymptotics.IsBigO.of_bound ((a + 1) ^ g) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (w.biasFactor_mem n).1, Real.norm_of_nonneg (by positivity)]
  refine (biasFactor_le_rpow ha h0 hw n).trans ?_
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hn'.le]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hn' (by linarith)) h0

 
theorem tendsto_sqrt_mul_biasFactor (ha : 0 ≤ a) (hg : 1 / 2 < g)
    (hw : ∀ i, w i = g / (a + i + 1)) :
    Tendsto (fun n : ℕ => √n * w.biasFactor n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (a + 1) ^ g * (n : ℝ) ^ (-(g - 1 / 2))) atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop (by linarith : 0 < g - 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul ((a + 1) ^ g)
    rwa [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Real.sqrt_nonneg _) (w.biasFactor_mem n).1) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : w.biasFactor n ≤ (a + 1) ^ g * (n : ℝ) ^ (-g) := by
    refine (biasFactor_le_rpow ha (by linarith) hw n).trans ?_
    rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hn'.le]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hn' (by linarith)) (by linarith)
  calc √(n : ℝ) * w.biasFactor n ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ((a + 1) ^ g * (n : ℝ) ^ (-g)) := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (a + 1) ^ g * (n : ℝ) ^ (-(g - 1 / 2)) := by
        rw [mul_left_comm, ← Real.rpow_add hn']
        congr 2
        ring

 
theorem mul_sampleFactor_sub_succ (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1))
    (i : ℕ) :
    (a + (i + 1 : ℕ)) * w.sampleFactor (i + 1) - g ^ 2 / (2 * g - 1) =
      (a + i + 1 - g) ^ 2 / ((a + i + 1) * (a + i)) *
          ((a + i) * w.sampleFactor i - g ^ 2 / (2 * g - 1)) +
        g ^ 2 * (g ^ 2 / (2 * g - 1) - 1) / ((a + i + 1) * (a + i)) := by
  have h1 : (0 : ℝ) < a + i := by positivity
  have h2 : (0 : ℝ) < a + i + 1 := by positivity
  have h3 : 0 < 2 * g - 1 := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = g ^ 2 / (2 * g - 1) := ⟨_, rfl⟩
  have h4 : g ^ 2 = L * (2 * g - 1) := by rw [hL, div_mul_cancel₀ _ h3.ne']
  rw [← hL, sampleFactor_succ, hw]
  push_cast
  rw [← add_assoc a]
  field_simp
  linear_combination (a + i + 1) * h4

 
theorem tendsto_mul_sampleFactor_gain (ha : 0 < a) (hg : 1 / 2 < g)
    (hw : ∀ i, w i = g / (a + i + 1)) :
    Tendsto (fun n : ℕ => n * w.sampleFactor n) atTop (𝓝 (g ^ 2 / (2 * g - 1))) := by
  set L := g ^ 2 / (2 * g - 1) with hL
  set b := g - 1 / 2 with hb
  have hb0 : 0 < b := by linarith
  have h1 : Tendsto (fun i : ℕ => a + (i : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hcon : Tendsto (fun i : ℕ => |(a + i) * w.sampleFactor i - L|) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction (p := fun i : ℕ => b / (a + i + 1))
      (e := fun i : ℕ => g ^ 2 * |L - 1| / b / (a + i)) (fun i => abs_nonneg _) ?_ ?_
      (tendsto_const_nhds.div_atTop h1) ?_
    · filter_upwards [h1.eventually_ge_atTop b] with i hi
      have h2 : (0 : ℝ) < a + i + 1 := by positivity
      exact ⟨by positivity, (div_le_one h2).2 (by linarith)⟩
    · refine ((tendsto_sum_inv_atTop ha.le).const_mul_atTop hb0).congr fun n => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm
    · filter_upwards [h1.eventually_ge_atTop ((g ^ 2 - g + 1 / 2) / b)] with i hi
      have h2 : (0 : ℝ) < a + i := by positivity
      have h3 : (0 : ℝ) < a + i + 1 := by positivity
      have h4 := mul_sampleFactor_sub_succ ha hg hw i
      rw [← hL] at h4
      rw [h4]
      refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [div_le_iff₀ (by positivity), one_sub_mul, ← mul_assoc, div_mul_cancel₀ _ h3.ne']
        rw [div_le_iff₀ hb0] at hi
        nlinarith
      · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg g), abs_of_pos (mul_pos h3 h2)]
        field_simp
  have h2 : Tendsto (fun i : ℕ => (a + i) * w.sampleFactor i) atTop (𝓝 L) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hcon
  have h3 := (tendsto_natCast_div_add a).mul h2
  rw [one_mul] at h3
  refine h3.congr fun n => ?_
  have h4 : (a + n : ℝ) ≠ 0 := by positivity
  field_simp

 
theorem tendsto_refresh_factors {c : ℝ} (ha : 0 < a) (hc : 1 / 2 < c) (h0 : 0 ≤ 1 - c)
    (h1 : 1 - c ≤ 1) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * (ofRefresh ha.le (fun _ => 1 - c) (fun _ => h0) (fun _ => h1)).sampleFactor n,
        (n : ℝ) * (ofRefresh ha.le (fun _ => 1 - c) (fun _ => h0) (fun _ => h1)).tailFactor n))
      atTop (𝓝 (c ^ 2 / (2 * c - 1), c ^ 2)) :=
  (tendsto_mul_sampleFactor_gain ha hc (ofRefresh_const ha.le h0 h1)).prodMk_nhds
    (tendsto_mul_tailFactor_gain ha.le (ofRefresh_const ha.le h0 h1))

 
theorem tendsto_refresh_factors_three_quarters (ha : 0 < a) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * (ofRefresh ha.le (fun _ => 1 - 3 / 4) (fun _ => by norm_num)
          (fun _ => by norm_num)).sampleFactor n,
        (n : ℝ) * (ofRefresh ha.le (fun _ => 1 - 3 / 4) (fun _ => by norm_num)
          (fun _ => by norm_num)).tailFactor n)) atTop (𝓝 (9 / 8, 9 / 16)) := by
  have h := tendsto_refresh_factors (c := 3 / 4) ha (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h



theorem gain_limits_agree_iff (hg : 1 / 2 < g) :
    (g ^ 2 / (2 * g - 1) = g ^ 2 ↔ g = 1) ∧ (g ^ 2 / (2 * g - 1) = 1 ↔ g = 1) := by
  have h1 : 0 < 2 * g - 1 := by linarith
  have h2 : 0 < g ^ 2 := by positivity
  constructor
  · rw [div_eq_iff h1.ne']
    refine ⟨fun h => ?_, fun h => by subst h; norm_num⟩
    have h3 : g ^ 2 * (2 * g - 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
  · rw [div_eq_iff h1.ne', one_mul]
    refine ⟨fun h => ?_, fun h => by subst h; norm_num⟩
    have h3 : (g - 1) ^ 2 = 0 := by linarith [sub_sq g 1]
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]

section Critical



theorem critical_difference (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) (i : ℕ) :
    (a + (i + 1 : ℕ)) * w.sampleFactor (i + 1) - (a + i) * w.sampleFactor i =
      (1 + w.sampleFactor i) / (4 * (a + i + 1)) := by
  have h2 : (0 : ℝ) < a + i + 1 := by positivity
  rw [sampleFactor_succ, hw]
  push_cast
  field_simp
  ring

 
theorem critical_sum (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) (n : ℕ) :
    (a + n) * w.sampleFactor n =
      1 / 4 * ∑ i ∈ range n, (a + i + 1)⁻¹ +
        1 / 4 * ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ := by
  induction n with
  | zero => simp [sampleFactor_zero]
  | succ n ih =>
    have h1 := critical_difference ha hw n
    have h2 : (0 : ℝ) < a + n + 1 := by positivity
    have h3 : (1 + w.sampleFactor n) / (4 * (a + n + 1)) =
        1 / 4 * (a + n + 1)⁻¹ + 1 / 4 * (w.sampleFactor n * (a + n + 1)⁻¹) := by
      field_simp
    rw [sum_range_succ, sum_range_succ]
    linarith

 
theorem critical_correction_le (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) (n : ℕ) :
    ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ ≤ 1 / 2 * a⁻¹ := by
  have h (n : ℕ) : ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ + w.sampleFactor n ≤
      1 / 2 * ∑ i ∈ range n, ((a + i + 1) ^ 2)⁻¹ := by
    induction n with
    | zero => simp [sampleFactor_zero]
    | succ n ih =>
      have h1 := critical_difference ha.le hw n
      have h2 : (0 : ℝ) < a + n + 1 := by positivity
      have h3 := (w.sampleFactor_mem n).2
      have h4 : w.sampleFactor n * (a + n + 1)⁻¹ + w.sampleFactor (n + 1) =
          w.sampleFactor n + (1 + w.sampleFactor n) / 4 * ((a + n + 1) ^ 2)⁻¹ := by
        push_cast at h1
        rw [← add_assoc a] at h1
        have h5 : w.sampleFactor (n + 1) = ((a + n) * w.sampleFactor n +
            (1 + w.sampleFactor n) / (4 * (a + n + 1))) / (a + n + 1) := by
          rw [eq_div_iff h2.ne']
          linarith
        rw [h5]
        field_simp
        ring
      have h6 : (1 + w.sampleFactor n) / 4 * ((a + n + 1) ^ 2)⁻¹ ≤
          1 / 2 * ((a + n + 1) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [sum_range_succ, sum_range_succ, mul_add]
      linarith
  obtain ⟨h1, -, h2⟩ := tsum_inv_sq_bounds ha
  have h3 := h1.sum_le_tsum (range n) fun i _ => by positivity
  linarith [h n, (w.sampleFactor_mem n).1]

 
theorem critical_bounds (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) {n : ℕ} (hn : 0 < n) :
    1 / 4 * Real.log n - 1 / 4 * Real.log (a + 1) ≤ (a + n) * w.sampleFactor n ∧
      (a + n) * w.sampleFactor n ≤ 1 / 4 * Real.log n + (1 / 4 + 1 / 8 * a⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := critical_sum ha.le hw n
  have h2 := critical_correction_le ha hw n
  have h3 : 0 ≤ ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ :=
    sum_nonneg fun i _ => mul_nonneg (w.sampleFactor_mem i).1 (by positivity)
  have h4 := log_sub_log_le_sum ha.le n
  have h5 := sum_le_one_add_log ha.le n
  have h6 : Real.log n ≤ Real.log (a + n + 1) := Real.log_le_log hn' (by linarith)
  constructor <;> linarith

 
theorem tendsto_critical_sampleFactor (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    Tendsto (fun n : ℕ => n * w.sampleFactor n / Real.log n) atTop (𝓝 (1 / 4)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (a + n) * w.sampleFactor n / Real.log n) atTop (𝓝 (1 / 4)) := by
    have hlo : Tendsto (fun n : ℕ => 1 / 4 - 1 / 4 * Real.log (a + 1) / Real.log n) atTop
        (𝓝 (1 / 4)) := by
      have h2 := (tendsto_const_nhds (x := 1 / 4 * Real.log (a + 1))).div_atTop hlog
      simpa only [sub_zero] using h2.const_sub (1 / 4)
    have hhi : Tendsto (fun n : ℕ => 1 / 4 + (1 / 4 + 1 / 8 * a⁻¹) / Real.log n) atTop
        (𝓝 (1 / 4)) := by
      have h2 := (tendsto_const_nhds (x := 1 / 4 + 1 / 8 * a⁻¹)).div_atTop hlog
      simpa only [add_zero] using h2.const_add (1 / 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h2 h3
      rw [le_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
      exact (critical_bounds ha hw h3).1
    · filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h2 h3
      have h4 : (1 / 4 + (1 / 4 + 1 / 8 * a⁻¹) / Real.log n) * Real.log n =
          1 / 4 * Real.log n + (1 / 4 + 1 / 8 * a⁻¹) := by rw [add_mul, div_mul_cancel₀ _ h2.ne']
      rw [div_le_iff₀ h2, h4]
      exact (critical_bounds ha hw h3).2
  have h3 := (tendsto_natCast_div_add a).mul h1
  rw [one_mul] at h3
  refine h3.congr fun n => ?_
  have h4 : (a + n : ℝ) ≠ 0 := by positivity
  field_simp

 
theorem tendsto_critical_ratio (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    Tendsto (fun n : ℕ => w.tailFactor n / w.sampleFactor n * Real.log n) atTop (𝓝 1) := by
  have h1 := (tendsto_mul_tailFactor_gain ha.le hw).div (tendsto_critical_sampleFactor ha hw)
    (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ 2 / (1 / 4) = 1 := by norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ hn', mul_div_right_comm]

end Critical

end StepWeights

end CovarianceLoss.SpectralCollapse
