import CovarianceLoss.GaussianInterval.HarmonicPath










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem integral_abs_le_sqrt [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {A : ℝ}
    (hA : ∫ ω, Z ω ^ 2 ∂μ ≤ A) : ∫ ω, |Z ω| ∂μ ≤ √A := by
  have h1 := variance_nonneg (fun ω => |Z ω|) μ
  rw [variance_eq_sub (X := fun ω => |Z ω|) hZ.abs] at h1
  have h2 : ∫ ω, ((fun ω => |Z ω|) ^ 2) ω ∂μ = ∫ ω, Z ω ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Pi.pow_apply, sq_abs]
  rw [h2] at h1
  exact Real.le_sqrt_of_sq_le (by linarith)

namespace HarmonicPath

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}
  {Θ : Ω → ℝ}

 
noncomputable def stepVariance (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (c : ℝ)
    (n k : ℕ) : Ω → ℝ :=
  μ[fun ω => (√n * (X (k + 1) ω - c) - √n * (X k ω - c)) ^ 2 | ℱ k]

omit [IsProbabilityMeasure μ] in
theorem stepVariance_ae_eq (h : HarmonicPath μ ℱ X Y D s B c w) (n k : ℕ) :
    stepVariance μ ℱ X c n k =ᵐ[μ] fun ω =>
      n * ((s + k + 1) ^ 2)⁻¹ * (Y k ω - X k ω ^ 2 - D k ω) := by
  have h1 : (fun ω => (√n * (X (k + 1) ω - c) - √n * (X k ω - c)) ^ 2) =
      (n : ℝ) • fun ω => (X (k + 1) ω - X k ω) ^ 2 := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [stepVariance, h1]
  filter_upwards [condExp_smul (μ := μ) (n : ℝ) (fun ω => (X (k + 1) ω - X k ω) ^ 2) (ℱ k),
    h.variance k] with ω h2 h3
  rw [h2, Pi.smul_apply, h3, smul_eq_mul, div_eq_mul_inv]
  ring

omit [IsProbabilityMeasure μ] in
 
theorem martingaleRow (h : HarmonicPath μ ℱ X Y D s B c w) (hB : 0 ≤ B) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (K : ℕ) :
    MartingaleRow μ ℱ (fun k ω => √n * (X k ω - c)) (stepVariance μ ℱ X c n) (2 * B / √s) K where
  start := h.mean_start.mono fun ω hω => by rw [hω, sub_self, mul_zero]
  adapted k _ := ((h.mean_adapted k).sub stronglyMeasurable_const).const_mul _
  adapted_variance k _ := stronglyMeasurable_condExp
  bound k _ := (h.mean_step k).mono fun ω hω => by
    have h1 : √(n : ℝ) ≤ √s := Real.sqrt_le_sqrt hn
    have h2 : 2 * B / (s + k + 1) ≤ 2 * B / s := by
      refine div_le_div_of_nonneg_left (by positivity) hs ?_
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h3 : √s * (2 * B / s) = 2 * B / √s := by
      have h4 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      nth_rewrite 2 [← Real.mul_self_sqrt hs.le]
      field_simp
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← h3]
    exact mul_le_mul h1 (hω.trans h2) (abs_nonneg _) (Real.sqrt_nonneg _)
  centred k _ := by
    have h1 : (fun ω => √n * (X (k + 1) ω - c) - √n * (X k ω - c)) =
        √(n : ℝ) • fun ω => X (k + 1) ω - X k ω := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right]
    rw [h1]
    filter_upwards [condExp_smul (μ := μ) √(n : ℝ) (fun ω => X (k + 1) ω - X k ω) (ℱ k),
      h.mean_centred k] with ω h2 h3
    rw [h2, Pi.smul_apply, h3]
    simp
  variance k _ := EventuallyEq.rfl

 
theorem sum_scaled_gain_le (hs : 0 < s) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ) :
    ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ ≤ 1 := by
  have h1 : 0 ≤ (s + K)⁻¹ := by positivity
  rw [← mul_sum]
  calc (n : ℝ) * ∑ k ∈ range K, ((s + k + 1) ^ 2)⁻¹ ≤ s * s⁻¹ :=
        mul_le_mul hn ((sum_inv_sq_le hs K).trans (by linarith))
          (sum_nonneg fun _ _ => by positivity) hs.le
    _ = 1 := mul_inv_cancel₀ hs.ne'

omit [IsProbabilityMeasure μ] in
 
theorem sum_stepVariance_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (K : ℕ) :
    ∀ᵐ ω ∂μ, ∑ k ∈ range K, stepVariance μ ℱ X c n k ω ≤ B ^ 2 := by
  filter_upwards [ae_all_iff.2 (h.stepVariance_ae_eq n), ae_all_iff.2 h.square_bound,
    ae_all_iff.2 h.loss_nonneg] with ω h1 h2 h3
  calc ∑ k ∈ range K, stepVariance μ ℱ X c n k ω
      ≤ ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * B ^ 2 := by
        refine sum_le_sum fun k _ => ?_
        rw [h1 k]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [h2 k, h3 k, sq_nonneg (X k ω)]
    _ = (∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹) * B ^ 2 := (sum_mul _ _ _).symm
    _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right (sum_scaled_gain_le hs hn K) (sq_nonneg _)
    _ = B ^ 2 := one_mul _

 
theorem sum_sq_bound_le (hs : 0 < s) (C : ℝ) (K : ℕ) :
    ∑ k ∈ range K, (C / (s + k + 1)) ^ 2 ≤ (C / √s) ^ 2 := by
  have h1 : ∑ k ∈ range K, (C / (s + k + 1)) ^ 2 =
      C ^ 2 * ∑ k ∈ range K, ((s + k + 1) ^ 2)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [div_pow, div_eq_mul_inv]
  have h2 : 0 ≤ (s + K)⁻¹ := by positivity
  rw [h1, div_pow, Real.sq_sqrt hs.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((sum_inv_sq_le hs K).trans (by linarith)) (sq_nonneg _)

 
theorem integral_abs_square_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    ∫ ω, |Y k ω - w| ∂μ ≤ B ^ 2 / √s := by
  have h1 := (h.squareMartingale.second_moment_le k).trans (sum_sq_bound_le hs _ k)
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 := integral_abs_le_sqrt (h.squareMartingale.memLp k 2) h1
  rwa [Real.sqrt_sq (by positivity)] at h2

 
theorem integral_abs_mean_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    ∫ ω, |X k ω - c| ∂μ ≤ 2 * B / √s := by
  have hB := h.bound_nonneg
  have h1 := (h.meanMartingale.second_moment_le k).trans (sum_sq_bound_le hs _ k)
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 := integral_abs_le_sqrt (h.meanMartingale.memLp k 2) h1
  rwa [Real.sqrt_sq (by positivity)] at h2

 
theorem sum_gain_loss_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (n K : ℕ) :
    ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * ∫ ω, D k ω ∂μ ≤ 2 * pathLoss μ D s n := by
  have hd (k : ℕ) : 0 ≤ ∫ ω, D k ω ∂μ := integral_nonneg_of_ae (h.loss_nonneg k)
  have h1 := (h.hasSum_loss hs hΘ).summable.sum_le_tsum (range K) fun k _ =>
    div_nonneg (hd k) (by positivity : (0 : ℝ) ≤ (s + k + 1) * (s + k + 2))
  calc ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * ∫ ω, D k ω ∂μ
      ≤ ∑ k ∈ range K, 2 * n * ((∫ ω, D k ω ∂μ) / ((s + k + 1) * (s + k + 2))) := by
        refine sum_le_sum fun k _ => ?_
        have h2 : ((s + k + 1) ^ 2)⁻¹ ≤ 2 * ((s + k + 1) * (s + k + 2))⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        calc (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * ∫ ω, D k ω ∂μ
            ≤ n * (2 * ((s + k + 1) * (s + k + 2))⁻¹) * ∫ ω, D k ω ∂μ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) (hd k)
          _ = _ := by rw [div_eq_mul_inv]; ring
    _ = 2 * n * ∑ k ∈ range K, (∫ ω, D k ω ∂μ) / ((s + k + 1) * (s + k + 2)) :=
        (mul_sum _ _ _).symm
    _ ≤ 2 * n * ∑' k : ℕ, (∫ ω, D k ω ∂μ) / ((s + k + 1) * (s + k + 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * pathLoss μ D s n := by rw [pathLoss]; ring

omit [IsProbabilityMeasure μ] in
 
theorem abs_sum_stepVariance_sub_le [IsProbabilityMeasure μ]
    (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ) (v : ℝ) :
    ∀ᵐ ω ∂μ, |∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v| ≤
      ∑ k ∈ range K, ((n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * (|Y k ω - w| + 2 * B * |X k ω - c|) +
        (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * D k ω) +
      (B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) + |w - c ^ 2 - v|) := by
  have hc := h.abs_center_le
  have hw := h.second_moment_mem
  have hG1 := sum_scaled_gain_le hs hn K
  have hG2 : (n : ℝ) * ((s + 1)⁻¹ - (s + K + 1)⁻¹) ≤
      ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_sum_inv_sq hs K) (Nat.cast_nonneg n)
  filter_upwards [ae_all_iff.2 (h.stepVariance_ae_eq n), ae_all_iff.2 h.mean_bound,
    ae_all_iff.2 h.loss_nonneg] with ω h1 h2 h3
  set g : ℕ → ℝ := fun k => (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ with hg
  have hg0 (k : ℕ) : 0 ≤ g k := by positivity
  have he : ∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v =
      ∑ k ∈ range K, g k * ((Y k ω - w) - (X k ω ^ 2 - c ^ 2)) - ∑ k ∈ range K, g k * D k ω +
        ((w - c ^ 2) * (∑ k ∈ range K, g k - 1) + (w - c ^ 2 - v)) := by
    have h4 : ∑ k ∈ range K, stepVariance μ ℱ X c n k ω =
        ∑ k ∈ range K, g k * ((Y k ω - w) - (X k ω ^ 2 - c ^ 2)) - ∑ k ∈ range K, g k * D k ω +
          (w - c ^ 2) * ∑ k ∈ range K, g k := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [h1 k]; ring
    rw [h4]
    ring
  have h5 : |∑ k ∈ range K, g k * ((Y k ω - w) - (X k ω ^ 2 - c ^ 2))| ≤
      ∑ k ∈ range K, g k * (|Y k ω - w| + 2 * B * |X k ω - c|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hg0 k)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (hg0 k)
    rw [show X k ω ^ 2 - c ^ 2 = (X k ω + c) * (X k ω - c) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [abs_add_le (X k ω) c, h2 k]
  have h6 : |∑ k ∈ range K, g k * D k ω| = ∑ k ∈ range K, g k * D k ω :=
    abs_of_nonneg (sum_nonneg fun k _ => mul_nonneg (hg0 k) (h3 k))
  have h7 : |(w - c ^ 2) * (∑ k ∈ range K, g k - 1)| ≤
      B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) := by
    have h8 : |w - c ^ 2| ≤ B ^ 2 := by
      have h9 : c ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      rw [abs_le]
      constructor <;> linarith [sq_nonneg c]
    rw [abs_mul, abs_of_nonpos (by linarith : ∑ k ∈ range K, g k - 1 ≤ 0)]
    exact mul_le_mul h8 (by linarith) (by linarith) (sq_nonneg _)
  rw [he, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h5 h6.le))
    ((abs_add_le _ _).trans (add_le_add h7 le_rfl)))

 
theorem integral_abs_sum_stepVariance_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ)
    (v : ℝ) :
    ∫ ω, |∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v| ∂μ ≤
      5 * B ^ 2 / √s + 2 * pathLoss μ D s n +
        (B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) + |w - c ^ 2 - v|) := by
  have hB := h.bound_nonneg
  have hY (k : ℕ) : Integrable (fun ω => |Y k ω - w|) μ :=
    ((h.integrable_square k).sub (integrable_const w)).abs
  have hX (k : ℕ) : Integrable (fun ω => 2 * B * |X k ω - c|) μ :=
    (((h.memLp_mean k 1).integrable le_rfl).sub (integrable_const c)).abs.const_mul _
  have h1 (k : ℕ) : Integrable (fun ω => (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ *
      (|Y k ω - w| + 2 * B * |X k ω - c|)) μ := ((hY k).add (hX k)).const_mul _
  have h2 (k : ℕ) : Integrable (fun ω => (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * D k ω) μ :=
    (h.integrable_loss hs k).const_mul _
  have h12 (k : ℕ) : Integrable (fun ω => (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ *
      (|Y k ω - w| + 2 * B * |X k ω - c|) + (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * D k ω) μ :=
    (h1 k).add (h2 k)
  have h3 : Integrable (fun ω => ∑ k ∈ range K, ((n : ℝ) * ((s + k + 1) ^ 2)⁻¹ *
      (|Y k ω - w| + 2 * B * |X k ω - c|) + (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * D k ω)) μ :=
    integrable_finsetSum _ fun k _ => h12 k
  have h4 : Integrable (fun ω => |∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v|) μ :=
    ((integrable_finsetSum _ fun k _ => integrable_condExp).sub (integrable_const v)).abs
  refine (integral_mono_ae h4 (h3.add (integrable_const _))
    (h.abs_sum_stepVariance_sub_le hs hn K v)).trans ?_
  have h5 (k : ℕ) : ∫ ω, ((n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * (|Y k ω - w| + 2 * B * |X k ω - c|) +
      (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * D k ω) ∂μ ≤
      (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * (5 * B ^ 2 / √s) +
        (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * ∫ ω, D k ω ∂μ := by
    rw [integral_add (h1 k) (h2 k), integral_const_mul, integral_const_mul,
      integral_add (hY k) (hX k), integral_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    have h6 := mul_le_mul_of_nonneg_left (h.integral_abs_mean_sub_le hs k)
      (by positivity : 0 ≤ 2 * B)
    calc ∫ ω, |Y k ω - w| ∂μ + 2 * B * ∫ ω, |X k ω - c| ∂μ
        ≤ B ^ 2 / √s + 2 * B * (2 * B / √s) := add_le_add (h.integral_abs_square_sub_le hs k) h6
      _ = 5 * B ^ 2 / √s := by ring
  have h7 : ∫ ω, ∑ k ∈ range K, ((n : ℝ) * ((s + k + 1) ^ 2)⁻¹ *
      (|Y k ω - w| + 2 * B * |X k ω - c|) + (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * D k ω) ∂μ ≤
      5 * B ^ 2 / √s + 2 * pathLoss μ D s n := by
    rw [integral_finsetSum _ fun k _ => h12 k]
    refine (sum_le_sum fun k _ => h5 k).trans ?_
    rw [sum_add_distrib, ← sum_mul]
    refine add_le_add ?_ (h.sum_gain_loss_le hs hΘ n K)
    exact mul_le_of_le_one_left (by positivity) (sum_scaled_gain_le hs hn K)
  have h8 := integral_add h3 (integrable_const (μ := μ)
    (B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) + |w - c ^ 2 - v|))
  simp only [integral_const, probReal_univ, one_smul] at h8
  exact h8.le.trans (add_le_add h7 le_rfl)



noncomputable def gaussianError (t B s L δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (t ^ 2 / 2 * B ^ 2) *
    ((4 * |t| ^ 3 * (2 * B / √s) + t ^ 4 * (2 * B / √s) ^ 2 / 4) * B ^ 2 +
      t ^ 2 / 2 * (5 * B ^ 2 / √s + 2 * L + (B ^ 2 * (1 - n * (s + 1)⁻¹) + δ)))




theorem norm_integral_cexp_terminal_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) {v : ℝ}
    (hv : 0 ≤ v) (hvB : v ≤ B ^ 2) (t : ℝ) :
    ‖∫ ω, Complex.exp ((t * (√n * (Θ ω - c)) : ℝ) * Complex.I) ∂μ -
        (Real.exp (-(t ^ 2 / 2 * v)) : ℂ)‖ ≤
      gaussianError t B s (pathLoss μ D s n) |w - c ^ 2 - v| n := by
  have hB := h.bound_nonneg
  have h1 : Tendsto (fun K : ℕ => ∫ ω, Complex.exp ((t * (√n * (X K ω - c)) : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ ω, Complex.exp ((t * (√n * (Θ ω - c)) : ℝ) * Complex.I) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K => ?_)
      (integrable_const 1) (fun K => Eventually.of_forall fun ω => ?_) ?_
    · have h2 : Continuous fun x : ℝ => Complex.exp ((t * (√n * (x - c)) : ℝ) * Complex.I) := by
        fun_prop
      exact h2.comp_aestronglyMeasurable ((h.mean_adapted K).mono (ℱ.le K)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hΘ] with ω hω
      have h2 : Continuous fun x : ℝ => Complex.exp ((t * (√n * (x - c)) : ℝ) * Complex.I) := by
        fun_prop
      exact (h2.tendsto _).comp hω
  have h2 : Tendsto (fun K : ℕ => (s + K + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop))
  have h3 : Tendsto (fun K : ℕ => Real.exp (t ^ 2 / 2 * B ^ 2) *
      ((4 * |t| ^ 3 * (2 * B / √s) + t ^ 4 * (2 * B / √s) ^ 2 / 4) * B ^ 2 +
        t ^ 2 / 2 * (5 * B ^ 2 / √s + 2 * pathLoss μ D s n +
          (B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) + |w - c ^ 2 - v|)))) atTop
      (𝓝 (gaussianError t B s (pathLoss μ D s n) |w - c ^ 2 - v| n)) := by
    have h4 := (((((((h2.const_sub ((s + 1)⁻¹)).const_mul (n : ℝ)).const_sub 1).const_mul
      (B ^ 2)).add_const |w - c ^ 2 - v|).const_add
        (5 * B ^ 2 / √s + 2 * pathLoss μ D s n)).const_mul (t ^ 2 / 2)).const_add
          ((4 * |t| ^ 3 * (2 * B / √s) + t ^ 4 * (2 * B / √s) ^ 2 / 4) * B ^ 2)
    have h5 := h4.const_mul (Real.exp (t ^ 2 / 2 * B ^ 2))
    rwa [sub_zero] at h5
  refine le_of_tendsto_of_tendsto' (h1.sub_const _).norm h3 fun K => ?_
  have h4 := (h.martingaleRow hB hs hn K).norm_integral_cexp_sub_le (by positivity)
    (h.sum_stepVariance_le hs hn K) hv hvB t
  refine h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (h.integral_abs_sum_stepVariance_sub_le hs hΘ hn K v)
    (by positivity)

end HarmonicPath

end CovarianceLoss.GaussianInterval
