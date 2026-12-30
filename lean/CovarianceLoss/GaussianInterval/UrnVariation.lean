import CovarianceLoss.GaussianInterval.ExitFunctional












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

section ClockSum

variable {s : ℝ} {n : ℕ}

open Classical in


noncomputable def clockSum (s : ℝ) (n : ℕ) (u : ℕ → ℝ) (t : I) : ℝ :=
  ∑' k : ℕ, if ((k + 1 : ℕ) : ℕ∞) ≤ clockIndex s t then (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * u k else 0

theorem sum_gain_le (hs : 0 < s) (n K : ℕ) :
    ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ ≤ n / s := by
  rw [← mul_sum, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((sum_inv_sq_le hs K).trans ?_) (Nat.cast_nonneg n)
  have h : 0 < (s + K)⁻¹ := by positivity
  linarith

theorem summable_gain (hs : 0 < s) (n : ℕ) :
    Summable fun k : ℕ => (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ :=
  summable_of_sum_range_le (fun k => by positivity) (sum_gain_le hs n)

theorem tsum_gain_mem (hs : 0 < s) (n : ℕ) :
    n / (s + 1) ≤ ∑' k : ℕ, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ ∧
      ∑' k : ℕ, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ ≤ n / s := by
  refine ⟨?_, (summable_gain hs n).tsum_le_of_sum_range_le (sum_gain_le hs n)⟩
  have h1 : Tendsto (fun K : ℕ => (n : ℝ) * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) atTop
      (𝓝 (n * ((s + 1)⁻¹ - 0))) := by
    refine (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ?_)).const_mul _
    exact tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  rw [sub_zero, ← div_eq_mul_inv] at h1
  refine le_of_tendsto_of_tendsto' h1 (summable_gain hs n).hasSum.tendsto_sum_nat fun K => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (le_sum_inv_sq hs K) (Nat.cast_nonneg n)

 
theorem clockSum_eq_sum {t : I} {i : ℕ} (ht : clockIndex s t = i) (u : ℕ → ℝ) :
    clockSum s n u t = ∑ k ∈ range i, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * u k := by
  rw [clockSum, tsum_eq_sum (s := range i) fun k hk => ?_]
  · refine sum_congr rfl fun k hk => ite_eq_left ?_
    rw [ht, Nat.cast_le]
    exact mem_range.1 hk
  · refine ite_eq_right ?_
    rw [ht, Nat.cast_le]
    exact fun h => hk (mem_range.2 h)

theorem clockSum_one (u : ℕ → ℝ) :
    clockSum s n u 1 = ∑' k : ℕ, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * u k := by
  rw [clockSum, clockIndex_one]
  exact tsum_congr fun k => ite_eq_left le_top

theorem summable_clockSum (hs : 0 < s) (n : ℕ) {u : ℕ → ℝ} {M : ℝ} (hu : ∀ k, |u k| ≤ M) (t : I) :
    Summable fun k : ℕ => if ((k + 1 : ℕ) : ℕ∞) ≤ clockIndex s t then
      (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * u k else 0 := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu 0)
  refine Summable.of_norm_bounded ((summable_gain hs n).mul_right M) fun k => ?_
  have h : 0 ≤ (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ := by positivity
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (hu k) h
  · rw [norm_zero]
    exact mul_nonneg h hM

 
theorem abs_clockSum_one_sub_le (hs : 0 < s) (hn : (n : ℝ) ≤ s) (t : I) :
    |clockSum s n (fun _ => 1) t - t| ≤ (s - n + 1) / s := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hns : (n : ℝ) / s ≤ 1 := (div_le_one hs).2 hn
  have ht0 := t.2.1
  have ht1 := t.2.2
  have h5 : (s - n + 1) / s = 1 - n / s + 1 / s := by
    field_simp
  have h6 : 0 < 1 / s := one_div_pos.2 hs
  by_cases ht : (t : ℝ) < 1
  · have h1 := sum_gain_mem hs n (clockIndex_of_lt (s := s) ht)
    rw [clockSum_eq_sum (clockIndex_of_lt ht)]
    simp only [mul_one]
    have h2 : (n : ℝ) / s * t ≤ t := mul_le_of_le_one_left ht0 hns
    have h3 : (n : ℝ) / s * (t - 1 / s) = n / s * t - n / s * (1 / s) := by ring
    have h4 : (n : ℝ) / s * (1 / s) ≤ 1 / s := mul_le_of_le_one_left h6.le hns
    have h7 : (1 - (n : ℝ) / s) * t ≤ 1 - n / s := mul_le_of_le_one_right (by linarith) ht1
    rw [abs_le, h5]
    constructor <;> linarith [h1.1, h1.2]
  · have h1 : t = 1 := Subtype.ext (le_antisymm ht1 (not_lt.1 ht))
    have h2 := tsum_gain_mem hs n
    rw [h1, clockSum_one]
    simp only [mul_one, Set.Icc.coe_one]
    have h3 : 1 - (n : ℝ) / (s + 1) ≤ (s - n + 1) / s := by
      rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) hs]
      nlinarith
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2]

 
theorem enorm_clockSum_sub_le (hs : 0 < s) (hn : (n : ℝ) ≤ s) {u : ℕ → ℝ} {M : ℝ}
    (hu : ∀ k, |u k| ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (t : I) :
    ENNReal.ofReal |clockSum s n u t - t| ≤
      ∑' k : ℕ, ENNReal.ofReal ((n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * |u k - v|) +
        ENNReal.ofReal ((s - n + 1) / s + (1 - v)) := by
  classical
  have hM (k : ℕ) : |u k - v| ≤ M + 1 := by
    have h1 := abs_sub (u k) v
    rw [abs_of_nonneg hv0] at h1
    linarith [hu k]
  have h1 : clockSum s n u t - t = clockSum s n (fun k => u k - v) t +
      (v * (clockSum s n (fun _ => 1) t - t) - (1 - v) * t) := by
    have h2 : clockSum s n u t = clockSum s n (fun k => u k - v) t +
        v * clockSum s n (fun _ => 1) t := by
      rw [clockSum, clockSum, clockSum, ← tsum_mul_left,
        ← (summable_clockSum hs n hM t).tsum_add ((summable_clockSum hs n (u := fun _ => 1)
          (M := 1) (fun _ => (abs_one).le) t).mul_left v)]
      refine tsum_congr fun k => ?_
      split_ifs <;> ring
    rw [h2]
    ring
  have h3 : |v * (clockSum s n (fun _ => 1) t - t) - (1 - v) * t| ≤ (s - n + 1) / s + (1 - v) := by
    have h4 := abs_clockSum_one_sub_le hs hn t
    have h5 : |v * (clockSum s n (fun _ => 1) t - t)| ≤ (s - n + 1) / s := by
      rw [abs_mul, abs_of_nonneg hv0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv1).trans h4
    have h6 : |(1 - v) * t| ≤ 1 - v := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) t.2.1)]
      exact mul_le_of_le_one_right (by linarith) t.2.2
    exact (abs_sub _ _).trans (add_le_add h5 h6)
  have h7 : ENNReal.ofReal |clockSum s n (fun k => u k - v) t| ≤
      ∑' k : ℕ, ENNReal.ofReal ((n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * |u k - v|) := by
    rw [← Real.eNorm_eq_ofReal_abs, clockSum]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k => ?_)
    have h : 0 ≤ (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ := by positivity
    split_ifs
    · rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg h]
    · rw [eNorm_zero]
      exact zero_le
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add h7 (ENNReal.ofReal_le_ofReal h3)

 
theorem monotone_clockSum (hs : 0 < s) (n : ℕ) {u : ℕ → ℝ} {M : ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu : ∀ k, u k ≤ M) : Monotone (clockSum s n u) := by
  classical
  intro t t' h
  have hu' (k : ℕ) : |u k| ≤ M := by rw [abs_of_nonneg (hu0 k)]; exact hu k
  refine (summable_clockSum hs n hu' t).tsum_le_tsum (fun k => ?_) (summable_clockSum hs n hu' t')
  have h1 : 0 ≤ (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * u k := mul_nonneg (by positivity) (hu0 k)
  by_cases h2 : ((k + 1 : ℕ) : ℕ∞) ≤ clockIndex s t
  · rw [ite_eq_left h2, ite_eq_left (h2.trans (monotone_clockIndex hs h))]
  · rw [ite_eq_right h2]
    split_ifs
    · exact h1
    · exact le_rfl

theorem clockSum_one_le (hs : 0 < s) (n : ℕ) {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu : ∀ k, u k ≤ 1) : clockSum s n u 1 ≤ n / s := by
  rw [clockSum_one]
  have h (k : ℕ) : (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * u k ≤ n * ((s + k + 1) ^ 2)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (hu k)
  refine (Summable.tsum_le_tsum h (Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (by positivity) (hu0 k)) h (summable_gain hs n)) (summable_gain hs n)).trans ?_
  exact (tsum_gain_mem hs n).2

end ClockSum

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ}



noncomputable def urnVariation (g : E → ℝ) (n : ℕ) (x : Fin n → E) (t : I) (p : ℕ → E) : ℝ :=
  clockSum (a + n) n (fun k => 1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) t

variable [Nonempty E]

 
theorem condExp_sq_embeddedUrn_step (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) (k : ℕ) :
    (continuation ((polyaRule Q₀ ha).future n) x)[fun p =>
        (√n * (pathMean ((polyaRule Q₀ ha).future n) g x (k + 1) p -
            (polyaRule Q₀ ha).predictiveMean g n x) -
          √n * (pathMean ((polyaRule Q₀ ha).future n) g x k p -
            (polyaRule Q₀ ha).predictiveMean g n x)) ^ 2 | futureFiltration E x k]
      =ᵐ[continuation ((polyaRule Q₀ ha).future n) x] fun p =>
        n * ((a + n + k + 1) ^ 2)⁻¹ *
          (1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have h1 := ((polyaRule Q₀ ha).harmonicSteps n).condExp_pathMean_step_sq (by positivity) hg hB x k
  have h2 : (fun p => (√n * (pathMean ((polyaRule Q₀ ha).future n) g x (k + 1) p -
            (polyaRule Q₀ ha).predictiveMean g n x) -
          √n * (pathMean ((polyaRule Q₀ ha).future n) g x k p -
            (polyaRule Q₀ ha).predictiveMean g n x)) ^ 2) =
      (n : ℝ) • fun p => (pathMean ((polyaRule Q₀ ha).future n) g x (k + 1) p -
        pathMean ((polyaRule Q₀ ha).future n) g x k p) ^ 2 := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h2]
  filter_upwards [condExp_smul (μ := continuation ((polyaRule Q₀ ha).future n) x) (n : ℝ)
    (fun p => (pathMean ((polyaRule Q₀ ha).future n) g x (k + 1) p -
      pathMean ((polyaRule Q₀ ha).future n) g x k p) ^ 2) (futureFiltration E x k), h1] with p h3 h4
  have h5 : pathMean ((polyaRule Q₀ ha).future n) (fun y => g y ^ 2) x k p = 1 := by
    simp only [pathMean, hg1, integral_const, probReal_univ, one_smul]
  have h6 : pathStepLoss ((polyaRule Q₀ ha).future n) ((polyaRule Q₀ ha).futureSmoothing n) g x k
      p = 0 := pathStepLoss_polyaRule Q₀ ha g n x k p
  rw [h3, Pi.smul_apply, h4, h5, h6, smul_eq_mul, sub_zero]
  ring

omit [Nonempty E] in
 
theorem abs_embeddedUrn_step_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) (k : ℕ) (p : ℕ → E) :
    |√n * (pathMean ((polyaRule Q₀ ha).future n) g x (k + 1) p -
          (polyaRule Q₀ ha).predictiveMean g n x) -
        √n * (pathMean ((polyaRule Q₀ ha).future n) g x k p -
          (polyaRule Q₀ ha).predictiveMean g n x)| ≤ 2 * √n / (a + n + 1) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : |∫ y, g y ∂((polyaRule Q₀ ha).futureSmoothing n k (withStart x k p, p k)) -
      pathMean ((polyaRule Q₀ ha).future n) g x k p| ≤ 2 := by
    have h3 := abs_integral_le_of_abs_le
      (q := (polyaRule Q₀ ha).futureSmoothing n k (withStart x k p, p k)) hB
    have h4 : |pathMean ((polyaRule Q₀ ha).future n) g x k p| ≤ 1 := abs_integral_le_of_abs_le hB
    exact (abs_sub _ _).trans (by linarith)
  rw [← mul_sub, sub_sub_sub_cancel_right,
    ((polyaRule Q₀ ha).harmonicSteps n).pathMean_step (by positivity) hg hB x k p, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (by positivity)]
  have h5 : (a + n + k + 1)⁻¹ ≤ (a + n + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  calc √n * ((a + n + k + 1)⁻¹ * _) ≤ √n * ((a + n + 1)⁻¹ * 2) := by gcongr
    _ = 2 * √n / (a + n + 1) := by ring

omit [Nonempty E] in
theorem sq_pathMean_mem (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ) (x : Fin n → E) (k : ℕ) (p : ℕ → E) :
    0 ≤ 1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2 ∧
      1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2 ≤ 1 := by
  have h1 : |pathMean ((polyaRule Q₀ ha).future n) g x k p| ≤ 1 :=
    abs_integral_le_of_abs_le (abs_le_one_of_sq_eq_one hg1)
  have h2 := (sq_le_one_iff_abs_le_one _).2 h1
  constructor <;> nlinarith [sq_nonneg (pathMean ((polyaRule Q₀ ha).future n) g x k p)]

omit [Nonempty E] in
 
theorem monotone_urnVariation (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ) (x : Fin n → E) (p : ℕ → E) :
    Monotone fun t => urnVariation Q₀ ha g n x t p :=
  monotone_clockSum (by positivity) n (fun k => (sq_pathMean_mem Q₀ ha hg1 n x k p).1) fun k =>
    (sq_pathMean_mem Q₀ ha hg1 n x k p).2

omit [Nonempty E] in
 
theorem urnVariation_one_le (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ) (x : Fin n → E) (p : ℕ → E) :
    urnVariation Q₀ ha g n x 1 p ≤ n / (a + n) ∧ (n : ℝ) / (a + n) < 1 :=
  ⟨clockSum_one_le (by positivity) n (fun k => (sq_pathMean_mem Q₀ ha hg1 n x k p).1) fun k =>
    (sq_pathMean_mem Q₀ ha hg1 n x k p).2, (div_lt_one (by positivity)).2 (by linarith)⟩

 
theorem integral_abs_sq_pathMean_sub_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) (k : ℕ) :
    ∫ p, |(1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) -
        (1 - (polyaRule Q₀ ha).predictiveMean g n x ^ 2)|
      ∂(continuation ((polyaRule Q₀ ha).future n) x) ≤ 4 / √(a + n) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hs : (0 : ℝ) < a + n := by positivity
  have h := ((polyaRule Q₀ ha).harmonicSteps n).harmonicPath hs.le hg hB x
  have hm : ∫ t, g t ∂((polyaRule Q₀ ha).future n 0 (start x)) =
      (polyaRule Q₀ ha).predictiveMean g n x := by rw [future_zero, predictiveMean]
  have h1 := h.integral_abs_mean_sub_le hs k
  rw [hm] at h1
  have hX : Integrable (fun p => |pathMean ((polyaRule Q₀ ha).future n) g x k p -
      (polyaRule Q₀ ha).predictiveMean g n x|) (continuation ((polyaRule Q₀ ha).future n) x) :=
    (((h.memLp_mean k 1).integrable le_rfl).sub (integrable_const _)).abs
  calc ∫ p, |(1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) -
        (1 - (polyaRule Q₀ ha).predictiveMean g n x ^ 2)|
          ∂(continuation ((polyaRule Q₀ ha).future n) x)
      ≤ ∫ p, 2 * |pathMean ((polyaRule Q₀ ha).future n) g x k p -
          (polyaRule Q₀ ha).predictiveMean g n x|
            ∂(continuation ((polyaRule Q₀ ha).future n) x) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) (hX.const_mul 2)
          (ae_of_all _ fun p => ?_)
        have h2 : |pathMean ((polyaRule Q₀ ha).future n) g x k p| ≤ 1 :=
          abs_integral_le_of_abs_le hB
        have h3 : |(polyaRule Q₀ ha).predictiveMean g n x| ≤ 1 := abs_integral_le_of_abs_le hB
        have h4 : (1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) -
            (1 - (polyaRule Q₀ ha).predictiveMean g n x ^ 2) =
              -((pathMean ((polyaRule Q₀ ha).future n) g x k p +
                (polyaRule Q₀ ha).predictiveMean g n x) *
                  (pathMean ((polyaRule Q₀ ha).future n) g x k p -
                    (polyaRule Q₀ ha).predictiveMean g n x)) := by ring
        simp only [h4, abs_neg, abs_mul]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        linarith
    _ ≤ 2 * (2 * 1 / √(a + n)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h1 zero_le_two
    _ = 4 / √(a + n) := by ring

 
theorem measure_urnVariation_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) {ε : ℝ} (hε : 0 < ε)
    (hδ : (a + 1) / (a + n) + (polyaRule Q₀ ha).predictiveMean g n x ^ 2 ≤ ε / 2) :
    continuation ((polyaRule Q₀ ha).future n) x
        {p | ∃ t, ε < |urnVariation Q₀ ha g n x t p - t|} ≤
      ENNReal.ofReal (4 / √(a + n)) / ENNReal.ofReal (ε / 2) := by
  have hs : (0 : ℝ) < a + n := by positivity
  have hn : (n : ℝ) ≤ a + n := by linarith
  set μ := continuation ((polyaRule Q₀ ha).future n) x with hμ
  set c := (polyaRule Q₀ ha).predictiveMean g n x with hc
  set u : (ℕ → E) → ℕ → ℝ := fun p k => 1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2
    with hu
  have hc1 : |c| ≤ 1 := abs_integral_le_of_abs_le (abs_le_one_of_sq_eq_one hg1)
  have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hc1
  set T : (ℕ → E) → ℝ≥0∞ := fun p =>
    ∑' k : ℕ, ENNReal.ofReal ((n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ * |u p k - (1 - c ^ 2)|) with hT
  have hXm (k : ℕ) : Measurable (pathMean ((polyaRule Q₀ ha).future n) g x k) :=
    (hg.stronglyMeasurable.integral_kernel (κ := (polyaRule Q₀ ha).future n k)).measurable.comp
      (measurable_withStart x k)
  have hum (k : ℕ) : Measurable fun p => |u p k - (1 - c ^ 2)| :=
    continuous_abs.measurable.comp ((((hXm k).pow_const 2).const_sub 1).sub_const _)
  have hTm : Measurable T := Measurable.tsum fun k => ((hum k).const_mul _).ennreal_ofReal
  have h1 : ∫⁻ p, T p ∂μ ≤ ENNReal.ofReal (4 / √(a + n)) := by
    rw [hT, lintegral_tsum fun k => ((hum k).const_mul _).ennreal_ofReal.aemeasurable]
    have h2 (k : ℕ) : ∫⁻ p, ENNReal.ofReal ((n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ *
        |u p k - (1 - c ^ 2)|) ∂μ ≤
          ENNReal.ofReal ((n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ * (4 / √(a + n))) := by
      have hb (p : ℕ → E) : |u p k - (1 - c ^ 2)| ≤ 2 := by
        have h3 := sq_pathMean_mem Q₀ ha hg1 n x k p
        have h4 : u p k = 1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2 := rfl
        rw [abs_le, h4]
        constructor <;> nlinarith [sq_nonneg c]
      have hi : Integrable (fun p => (n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ *
          |u p k - (1 - c ^ 2)|) μ :=
        (Integrable.of_bound (hum k).aestronglyMeasurable 2 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hb p)).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => by positivity),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (integral_abs_sq_pathMean_sub_le Q₀ ha hg hg1 n x k) (by positivity))
    refine (tsum_le_tsum h2).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_gain hs n).mul_right _), tsum_mul_right]
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) ?_)
    exact (tsum_gain_mem hs n).2.trans ((div_le_one hs).2 hn)
  refine le_trans (measure_mono ?_) (((meas_ge_le_lintegral_div hTm.aemeasurable
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne' ENNReal.ofReal_ne_top)).trans
      (ENNReal.div_le_div_right h1 _))
  rintro p ⟨t, ht⟩
  have h5 := enorm_clockSum_sub_le (u := u p) hs hn (M := 1) (fun k => by
    have h6 := sq_pathMean_mem Q₀ ha hg1 n x k p
    rw [abs_of_nonneg h6.1]
    exact h6.2) (v := 1 - c ^ 2) (by linarith) (by linarith [sq_nonneg c]) t
  have h7 : (a + n - n + 1) / (a + n) + (1 - (1 - c ^ 2)) ≤ ε / 2 := by
    rw [add_sub_cancel_right, sub_sub_cancel]
    exact hδ
  have h8 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) ≤ T p + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (ENNReal.ofReal_le_ofReal ht.le).trans (h5.trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h7)))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h8



theorem tendsto_measure_urnVariation (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {y : ℕ → Σ n, Fin n → E} (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2
      {p | ∃ t, ε < |urnVariation Q₀ ha g (y j).1 (y j).2 t p - t|}) atTop (𝓝 0) := by
  have hNR : Tendsto (fun j => a + ((y j).1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hN)
  have h1 : Tendsto (fun j => (a + 1) / (a + ((y j).1 : ℝ)) +
      (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2 ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hNR).add (hc.pow 2)
  have h2 : Tendsto (fun j => ENNReal.ofReal (4 / √(a + ((y j).1 : ℝ))) /
      ENNReal.ofReal (ε / 2)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j => ENNReal.ofReal (4 / √(a + ((y j).1 : ℝ)))) atTop (𝓝 0) := by
      have h4 := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp hNR))
      rwa [ENNReal.ofReal_zero] at h4
    have h5 := ENNReal.Tendsto.div_const h3 (b := ENNReal.ofReal (ε / 2))
      (Or.inr (ENNReal.ofReal_pos.2 (half_pos hε)).ne')
    rwa [ENNReal.zero_div] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1.eventually_le_const (half_pos hε)] with j hj
  exact measure_urnVariation_le Q₀ ha hg hg1 (y j).1 (y j).2 hε hj

end HarmonicRule

end CovarianceLoss.GaussianInterval
