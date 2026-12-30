import CovarianceLoss.SmallGain.Recursions
import Mathlib.Analysis.PSeries




















namespace CovarianceLoss.SmallGain

open Filter Finset Asymptotics
open scoped Topology




structure RegressionFunction (M : ℝ → ℝ) (θ β : ℝ) : Prop extends Restoring M θ where
  root : M θ = 0
  slope : HasDerivAt M β θ
  slope_pos : 0 < β

 
def HasHolderSlope (M : ℝ → ℝ) (θ β η : ℝ) : Prop :=
  (fun x => M x - β * (x - θ)) =O[𝓝 θ] fun x => |x - θ| ^ (1 + η)

 
structure SchemePath (M : ℝ → ℝ) (B : ℝ) (x b e : ℕ → ℝ) : Prop where
  step : ∀ i : ℕ, x (i + 1) = x i - (M (x i) + e i) / ((i + 1) * b i)
  gain_pos : ∀ i, 0 < b i
  gain_lim : Tendsto b atTop (𝓝 B)

 
noncomputable def stepWeight (ζ : ℝ) (b : ℕ → ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 2) ^ ζ / ((i + 1) * b i)

variable {M : ℝ → ℝ} {θ β B ζ : ℝ} {x b e : ℕ → ℝ}

section Ratio

 
noncomputable def ratio (M : ℝ → ℝ) (θ β x : ℝ) : ℝ := if x = θ then β else M x / (x - θ)

theorem ratio_mul (h0 : M θ = 0) (x : ℝ) : ratio M θ β x * (x - θ) = M x := by
  by_cases hx : x = θ
  · rw [ratio, ite_eq_left hx, hx, sub_self, mul_zero, h0]
  · rw [ratio, ite_eq_right hx, div_mul_cancel₀ _ (sub_ne_zero.2 hx)]

theorem abs_ratio_sub_le {x ε : ℝ} (hε : 0 ≤ ε) (h : |M x - β * (x - θ)| ≤ ε * |x - θ|) :
    |ratio M θ β x - β| ≤ ε := by
  by_cases hx : x = θ
  · rwa [ratio, ite_eq_left hx, sub_self, abs_zero]
  · have h1 : x - θ ≠ 0 := sub_ne_zero.2 hx
    have h2 : ratio M θ β x - β = (M x - β * (x - θ)) / (x - θ) := by
      rw [ratio, ite_eq_right hx]
      field_simp
    rw [h2, abs_div, div_le_iff₀ (abs_pos.2 h1)]
    exact h

theorem tendsto_ratio (h0 : M θ = 0) (hs : HasDerivAt M β θ) :
    Tendsto (ratio M θ β) (𝓝 θ) (𝓝 β) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hasDerivAt_iff_isLittleO.1 hs).def (half_pos hε)] with x hx
  rw [h0, sub_zero, smul_eq_mul, mul_comm (x - θ), Real.norm_eq_abs, Real.norm_eq_abs] at hx
  rw [Real.dist_eq]
  exact (abs_ratio_sub_le (half_pos hε).le hx).trans_lt (half_lt_self hε)

 
theorem HasHolderSlope.exists_abs_ratio_sub_le {η : ℝ} (hη : 0 < η)
    (h : HasHolderSlope M θ β η) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝 θ, |ratio M θ β x - β| ≤ C * |x - θ| ^ η := by
  obtain ⟨C, hC, h1⟩ := h.exists_nonneg
  refine ⟨C, hC, h1.bound.mono fun x hx => abs_ratio_sub_le (by positivity) ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := |x - θ| ^ (1 + η)) (by positivity),
    Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one] at hx
  linarith

end Ratio

section Weights

theorem tendsto_one_div_succ : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem summable_succ_rpow {q : ℝ} (hq : q < -1) : Summable fun i : ℕ => ((i : ℝ) + 1) ^ q := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hq)
  simpa only [Nat.cast_add, Nat.cast_one] using h

 
theorem tendsto_sum_atTop {t : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun i : ℕ => (i + 1 : ℝ) * t i) atTop (𝓝 L)) :
    Tendsto (fun n => ∑ i ∈ range n, t i) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((SpectralCollapse.tendsto_sum_div_log h).pos_mul_atTop hL hlog).congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ hn.ne']

end Weights

section Factor

 
noncomputable def factor (ζ : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 + 1 / ((i : ℝ) + 1)) ^ ζ * (1 - d i * (1 / ((i : ℝ) + 1))) - 1

variable {d : ℕ → ℝ} {γ : ℝ}

theorem abs_factor_le (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (i : ℕ) :
    |factor ζ d i - (ζ - d i) * (1 / ((i : ℝ) + 1))| ≤
      (1 + 2 * |d i|) * (1 / ((i : ℝ) + 1)) ^ 2 := by
  refine abs_factor_sub_le h0 h1 (by positivity) ?_
  rw [div_le_one (by positivity)]
  linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]

theorem tendsto_mul_factor (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (hd : Tendsto d atTop (𝓝 γ)) :
    Tendsto (fun i : ℕ => (i + 1 : ℝ) * factor ζ d i) atTop (𝓝 (ζ - γ)) := by
  have h2 : Tendsto (fun i : ℕ => (i + 1 : ℝ) * factor ζ d i - (ζ - d i)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun i : ℕ => (1 + 2 * |d i|) * (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
      have := ((hd.abs.const_mul 2).const_add 1).mul tendsto_one_div_succ
      rwa [mul_zero] at this
    refine squeeze_zero_norm (fun i => ?_) h3
    have h4 : (0 : ℝ) < i + 1 := by positivity
    have h5 : (i + 1 : ℝ) * factor ζ d i - (ζ - d i) =
        (i + 1) * (factor ζ d i - (ζ - d i) * (1 / ((i : ℝ) + 1))) := by
      field_simp
    rw [h5, Real.norm_eq_abs, abs_mul, abs_of_pos h4]
    refine (mul_le_mul_of_nonneg_left (abs_factor_le h0 h1 i) h4.le).trans (le_of_eq ?_)
    field_simp
  have h3 := h2.add (hd.const_sub ζ)
  rw [zero_add] at h3
  exact h3.congr fun i => sub_add_cancel _ _

 
theorem factor_isBigO (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hd : (fun i => d i - γ) =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-p)) :
    factor γ d =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 + p)) := by
  have hpos (i : ℕ) : (0 : ℝ) < i + 1 := by positivity
  have hone (i : ℕ) : 1 / ((i : ℝ) + 1) = ((i : ℝ) + 1) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  have h2 : (fun i : ℕ => (γ - d i) * (1 / ((i : ℝ) + 1))) =O[atTop]
      fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 + p)) := by
    have h3 := (hd.neg_left).mul (isBigO_refl (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop)
    refine h3.congr (fun i => by ring) fun i => ?_
    rw [hone, ← Real.rpow_add (hpos i)]
    congr 1
    ring
  have hd1 : d =O[atTop] fun _ : ℕ => (1 : ℝ) := by
    have h3 : (fun i : ℕ => ((i : ℝ) + 1) ^ (-p)) =O[atTop] fun _ : ℕ => (1 : ℝ) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun i => by
        rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos i) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
          (by linarith))
    have h4 := (hd.trans h3).add (isBigO_refl (fun _ : ℕ => (1 : ℝ)) atTop |>.const_mul_left γ)
    exact h4.congr_left fun i => by ring
  have h3 : (fun i => factor γ d i - (γ - d i) * (1 / ((i : ℝ) + 1))) =O[atTop]
      fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 + p)) := by
    have h4 : (fun i => factor γ d i - (γ - d i) * (1 / ((i : ℝ) + 1))) =O[atTop]
        fun i => (1 + 2 * |d i|) * (1 / ((i : ℝ) + 1)) ^ 2 :=
      IsBigO.of_bound 1 (Eventually.of_forall fun i => by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ * _) (by positivity)]
        exact abs_factor_le h0 h1 i)
    have h5 : (fun i => (1 + 2 * |d i|)) =O[atTop] fun _ : ℕ => (1 : ℝ) :=
      (isBigO_refl _ _).add (hd1.abs_left.const_mul_left 2)
    have h6 : (fun i : ℕ => (1 / ((i : ℝ) + 1)) ^ 2) =O[atTop]
        fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 + p)) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun i => by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          abs_of_pos (Real.rpow_pos_of_pos (hpos i) _), hone, ← Real.rpow_natCast,
          ← Real.rpow_mul (hpos i).le]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]) ?_
        push_cast
        linarith)
    exact h4.trans ((h5.mul h6).congr_right fun i => one_mul _)
  exact (h3.add h2).congr_left fun i => sub_add_cancel _ _

end Factor

namespace SchemePath

theorem scaled_succ (h : SchemePath M B x b e) (h0 : M θ = 0) (β ζ : ℝ) (i : ℕ) :
    (((i + 1 : ℕ) : ℝ) + 1) ^ ζ * (x (i + 1) - θ) =
      (1 + factor ζ (fun i => ratio M θ β (x i) / b i) i) * (((i : ℝ) + 1) ^ ζ * (x i - θ)) -
        stepWeight ζ b i * e i := by
  have h1 : (0 : ℝ) < i + 1 := by positivity
  have h2 : (((i + 1 : ℕ) : ℝ) + 1) ^ ζ = ((i : ℝ) + 1) ^ ζ * (1 + 1 / ((i : ℝ) + 1)) ^ ζ := by
    rw [← Real.mul_rpow h1.le (by positivity)]
    congr 1
    push_cast
    field_simp
  have h3 : ((i : ℝ) + 2) ^ ζ = ((i : ℝ) + 1) ^ ζ * (1 + 1 / ((i : ℝ) + 1)) ^ ζ := by
    rw [← h2]
    congr 1
    push_cast
    ring
  have h4 := (h.gain_pos i).ne'
  rw [h2, h.step, ← ratio_mul (β := β) h0 (x i), factor, stepWeight, h3]
  field_simp
  ring

theorem tendsto_state (h : SchemePath M B x b e) (hB : 0 < B) (hM : Restoring M θ) {l : ℝ}
    (hz : Tendsto (fun n => ∑ i ∈ range n, stepWeight 0 b i * e i) atTop (𝓝 l)) :
    Tendsto x atTop (𝓝 θ) := by
  have h1 : Tendsto (fun i : ℕ => (i + 1 : ℝ) * (1 / ((i + 1) * b i))) atTop (𝓝 (1 / B)) := by
    refine (tendsto_const_nhds.div h.gain_lim hB.ne').congr fun i => ?_
    have := (h.gain_pos i).ne'
    simp only [Pi.div_apply]
    field_simp
  refine tendsto_of_restoring hM (a := fun i => 1 / ((i + 1) * b i)) (fun i => ?_)
    (Eventually.of_forall fun i => ?_) ?_ (tendsto_sum_atTop (by positivity) h1) hz
  · have := (h.gain_pos i).ne'
    rw [h.step, stepWeight, Real.rpow_zero]
    ring
  · have := h.gain_pos i
    positivity
  · have h2 := h1.mul tendsto_one_div_succ
    rw [mul_zero] at h2
    refine h2.congr fun i => ?_
    have := (h.gain_pos i).ne'
    field_simp

theorem tendsto_ratio_div (h : SchemePath M B x b e) (hB : 0 < B) (h0 : M θ = 0)
    (hs : HasDerivAt M β θ) (hx : Tendsto x atTop (𝓝 θ)) :
    Tendsto (fun i => ratio M θ β (x i) / b i) atTop (𝓝 (β / B)) :=
  ((tendsto_ratio h0 hs).comp hx).div h.gain_lim hB.ne'

 
theorem tendsto_rpow_mul (h : SchemePath M B x b e) (hB : 0 < B) (h0 : M θ = 0)
    (hs : HasDerivAt M β θ) (hx : Tendsto x atTop (𝓝 θ)) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hζγ : ζ < β / B) {l : ℝ}
    (hz : Tendsto (fun n => ∑ i ∈ range n, stepWeight ζ b i * e i) atTop (𝓝 l)) :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ ζ * (x i - θ)) atTop (𝓝 0) := by
  have h1 := tendsto_mul_factor hζ hζ1 (h.tendsto_ratio_div hB h0 hs hx)
  refine tendsto_zero_of_stable (h.scaled_succ h0 β ζ) ?_ ?_ ?_ hz
  · filter_upwards [h1.eventually_lt_const (sub_neg.2 hζγ)] with i hi
    exact (neg_of_mul_neg_right hi (by positivity)).le
  · have h2 := h1.mul tendsto_one_div_succ
    rw [mul_zero] at h2
    refine h2.congr fun i => ?_
    field_simp
  · refine tendsto_sum_atTop (L := β / B - ζ) (sub_pos.2 hζγ) ?_
    have h2 := h1.neg
    rw [neg_sub] at h2
    exact h2.congr fun i => by ring

 
theorem ratio_div_sub_isBigO (h : SchemePath M B x b e) (hB : 0 < B) {η κ p : ℝ} (hη : 0 < η)
    (hH : HasHolderSlope M θ β η) (hx : Tendsto x atTop (𝓝 θ))
    (hrate : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ ζ * (x i - θ)) atTop (𝓝 0))
    (hb : (fun i => b i - B) =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-κ))
    (hpη : p ≤ ζ * η) (hpκ : p ≤ κ) :
    (fun i => ratio M θ β (x i) / b i - β / B) =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-p) := by
  have hone (i : ℕ) : (1 : ℝ) ≤ i + 1 := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  have hpos (i : ℕ) : (0 : ℝ) < i + 1 := by positivity
  have hinv : (fun i => (b i)⁻¹) =O[atTop] fun _ : ℕ => (1 : ℝ) :=
    (h.gain_lim.inv₀ hB.ne').isBigO_one ℝ
  have h1 : (fun i => ratio M θ β (x i) - β) =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-p) := by
    obtain ⟨C, hC, hC1⟩ := hH.exists_abs_ratio_sub_le hη
    refine IsBigO.of_bound C ?_
    have h2 : ∀ᶠ i : ℕ in atTop, |((i : ℝ) + 1) ^ ζ * (x i - θ)| ≤ 1 :=
      ((tendsto_zero_iff_abs_tendsto_zero _).1 hrate).eventually_le_const one_pos
    filter_upwards [hx.eventually hC1, h2] with i h3 h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos i) _)]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h5 : |x i - θ| ≤ ((i : ℝ) + 1) ^ (-ζ) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos i) _), mul_comm] at h4
      rw [Real.rpow_neg (hpos i).le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos (hpos i) _)]
      exact h4
    calc |x i - θ| ^ η ≤ (((i : ℝ) + 1) ^ (-ζ)) ^ η :=
          Real.rpow_le_rpow (abs_nonneg _) h5 hη.le
      _ = ((i : ℝ) + 1) ^ (-(ζ * η)) := by
          rw [← Real.rpow_mul (hpos i).le, neg_mul]
      _ ≤ ((i : ℝ) + 1) ^ (-p) := Real.rpow_le_rpow_of_exponent_le (hone i) (by linarith)
  have h2 : (fun i => b i - B) =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-p) :=
    hb.trans (IsBigO.of_bound 1 (Eventually.of_forall fun i => by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos i) _),
        abs_of_pos (Real.rpow_pos_of_pos (hpos i) _)]
      exact Real.rpow_le_rpow_of_exponent_le (hone i) (by linarith)))
  have h3 := (h1.mul hinv).sub ((h2.mul hinv).const_mul_left (β / B))
  simp only [mul_one] at h3
  refine h3.congr_left fun i => ?_
  have := (h.gain_pos i).ne'
  field_simp
  ring




theorem exists_tendsto_add_noise (h : SchemePath M B x b e) (hB : 0 < B)
    (hM : RegressionFunction M θ β) (hγ : β / B ≤ 1) {η κ p : ℝ} (hη : 0 < η)
    (hH : HasHolderSlope M θ β η)
    (hb : (fun i => b i - B) =O[atTop] fun i : ℕ => ((i : ℝ) + 1) ^ (-κ))
    (hζ : 0 ≤ ζ) (hζγ : ζ < β / B) (hp : 0 < p) (hp1 : p ≤ 1) (hpκ : p ≤ κ) (hpη : p ≤ ζ * η)
    (hgap : β / B - ζ < p)
    (h0 : ∃ l, Tendsto (fun n => ∑ i ∈ range n, stepWeight 0 b i * e i) atTop (𝓝 l))
    (h1 : ∃ l, Tendsto (fun n => ∑ i ∈ range n, stepWeight ζ b i * e i) atTop (𝓝 l)) :
    ∃ L, Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (β / B) * (x n - θ) +
      ∑ i ∈ range n, stepWeight (β / B) b i * e i) atTop (𝓝 L) := by
  obtain ⟨l₀, h0⟩ := h0
  obtain ⟨l₁, h1⟩ := h1
  have hpos (i : ℕ) : (0 : ℝ) < i + 1 := by positivity
  have hx := h.tendsto_state hB hM.toRestoring h0
  have hrate := h.tendsto_rpow_mul hB hM.root hM.slope hx hζ (hζγ.le.trans hγ) hζγ h1
  have hd := h.ratio_div_sub_isBigO hB hη hH hx hrate hb hpη hpκ
  have hγ0 : 0 ≤ β / B := div_nonneg hM.slope_pos.le hB.le
  have hf := factor_isBigO hγ0 hγ hp hp1 hd
  refine exists_tendsto_add_sum (h.scaled_succ hM.root β (β / B)) ?_
  refine summable_of_isBigO_nat (summable_succ_rpow (q := -(1 + p) + (β / B - ζ)) (by linarith)) ?_
  have h2 : (fun i : ℕ => ((i : ℝ) + 1) ^ (β / B) * (x i - θ)) =O[atTop]
      fun i : ℕ => ((i : ℝ) + 1) ^ (β / B - ζ) := by
    have h3 := (isBigO_refl (fun i : ℕ => ((i : ℝ) + 1) ^ (β / B - ζ)) atTop).mul
      (hrate.isBigO_one ℝ)
    refine h3.congr (fun i => ?_) fun i => mul_one _
    rw [← mul_assoc, ← Real.rpow_add (hpos i), sub_add_cancel]
  exact (hf.mul h2).congr_right fun i => (Real.rpow_add (hpos i) _ _).symm

end SchemePath

 
theorem exists_exponents {γ η κ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ ζ p : ℝ, 0 < ζ ∧ ζ < γ ∧ 0 < p ∧ p ≤ 1 ∧ p ≤ κ ∧ p ≤ ζ * η ∧ γ - ζ < p := by
  set s : ℝ := min (κ / 2) (η * γ / (2 * (1 + η))) with hs
  have h0 : 0 < s := lt_min (by positivity) (by positivity)
  have h1 : s ≤ κ / 2 := min_le_left _ _
  have h2 : s * (2 * (1 + η)) ≤ η * γ := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have h3 : 0 < η * γ := by positivity
  have h4 : s < γ / 2 := by nlinarith
  have h5 : s < (γ - s) * η := by nlinarith
  refine ⟨γ - s, min 1 (min κ ((γ - s) * η)), by linarith, by linarith,
    lt_min one_pos (lt_min hκ (h0.trans h5)), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  rw [sub_sub_cancel]
  exact lt_min (by linarith) (lt_min (by linarith) h5)

end CovarianceLoss.SmallGain
