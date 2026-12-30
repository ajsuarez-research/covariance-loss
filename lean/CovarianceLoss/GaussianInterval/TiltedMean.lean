import CovarianceLoss.GaussianInterval.HarmonicCoverage










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

variable {E : Type*} [MeasurableSpace E] {φ : E → ℝ} {C : ℝ}

private theorem inv_sqrt_cast_le_one (n : ℕ) : (√(n : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))

omit [MeasurableSpace E] in
private theorem sum_centred (φ : E → ℝ) (m : ℝ) (n : ℕ) (x : Fin n → E) :
    ∑ i, (√(n : ℝ))⁻¹ * (φ (x i) - m) = √n * ((n : ℝ)⁻¹ * ∑ i, φ (x i) - m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul₀ hn0.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hs,
      Real.mul_self_sqrt hn0.le]
  have h2 : (√(n : ℝ))⁻¹ * n = √n := by
    rw [inv_mul_eq_iff_eq_mul₀ hs, Real.mul_self_sqrt hn0.le]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, h1, h2]



theorem tendsto_empMean_rows (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) {R : ℕ → Measure E}
    [∀ n, IsProbabilityMeasure (R n)] {v : ℝ≥0}
    (hv : Tendsto (fun n => Var[φ; R n]) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((Measure.pi fun _ : Fin n => R n).map fun x =>
      √n * (empMean φ n x - ∫ y, φ y ∂(R n))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  set Z : ℕ → E → ℝ := fun n x => (√(n : ℝ))⁻¹ * (φ x - ∫ y, φ y ∂(R n)) with hZ
  have hs0 (n : ℕ) : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  have hC0 : 0 ≤ C := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (R 0)
    exact (abs_nonneg _).trans (hC y)
  have hZm (n : ℕ) : Measurable (Z n) := (hφ.sub_const _).const_mul _
  have hZb (n : ℕ) (x : E) : |Z n x| ≤ 2 * C * (√(n : ℝ))⁻¹ := by
    rw [hZ, abs_mul, abs_of_nonneg (hs0 n), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hs0 n)
    linarith [abs_sub (φ x) (∫ y, φ y ∂(R n)), hC x, abs_integral_le_of_abs_le (q := R n) hC]
  have hLp (n : ℕ) (p : ℝ≥0∞) : MemLp (Z n) p (R n) :=
    MemLp.of_bound (hZm n).aestronglyMeasurable (2 * C * (√(n : ℝ))⁻¹)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hZb n x)
  have hsq (n : ℕ) : Integrable (fun x => Z n x ^ 2) (R n) := (hLp n 2).integrable_sq
  have hcube (n : ℕ) : Integrable (fun x => |Z n x| ^ 3) (R n) := by
    have h1 := MemLp.integrable_norm_pow (p := 3) (hLp n 3) (by norm_num)
    simpa only [Real.norm_eq_abs] using h1
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  set D : ℝ := 2 * C + (2 * C) ^ 2 with hD
  have h2 (n : ℕ) : ∫ x, Z n x ^ 2 ∂(R n) = (n : ℝ)⁻¹ * Var[φ; R n] := by
    rw [variance_eq_integral hφ.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hZ, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hlim := tendsto_rowSum_gaussianReal (ι := fun n => Fin n) (Q := fun n _ => R n)
    (Z := fun n _ => Z n) (c := fun n => D * (√(n : ℝ))⁻¹) (v := v)
    (fun n _ => hZm n) (fun n _ => hLp n 3) (by simpa using hinv.const_mul D) ?_ ?_ ?_ ?_
  · refine hlim.congr fun n => ?_
    congr 2
    funext x
    exact sum_centred φ _ n x
  · refine Eventually.of_forall fun n _ => ?_
    simp only [hZ]
    rw [integral_const_mul, integral_sub (integrable_of_abs_le hφ hC) (integrable_const _)]
    simp
  · refine Eventually.of_forall fun n _ => ?_
    have hle (x : E) : Z n x ^ 2 ≤ D * (√(n : ℝ))⁻¹ := by
      have h3 : (√(n : ℝ))⁻¹ ^ 2 ≤ (√(n : ℝ))⁻¹ := by nlinarith [hs0 n, inv_sqrt_cast_le_one n]
      calc Z n x ^ 2 = |Z n x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * C * (√(n : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hZb n x) 2
        _ = (2 * C) ^ 2 * (√(n : ℝ))⁻¹ ^ 2 := by ring
        _ ≤ (2 * C) ^ 2 * (√(n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ ≤ D * (√(n : ℝ))⁻¹ := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (hs0 n)
    calc ∫ x, Z n x ^ 2 ∂(R n) ≤ ∫ _x, D * (√(n : ℝ))⁻¹ ∂(R n) :=
          integral_mono (hsq n) (integrable_const _) hle
      _ = D * (√(n : ℝ))⁻¹ := by simp
  · refine Eventually.of_forall fun n _ => ?_
    rw [← integral_const_mul]
    refine integral_mono (hcube n) ((hsq n).const_mul _) fun x => ?_
    change |Z n x| ^ 3 ≤ D * (√(n : ℝ))⁻¹ * Z n x ^ 2
    calc |Z n x| ^ 3 = |Z n x| * Z n x ^ 2 := by
          rw [← sq_abs (Z n x)]
          ring
      _ ≤ 2 * C * (√(n : ℝ))⁻¹ * Z n x ^ 2 :=
          mul_le_mul_of_nonneg_right (hZb n x) (sq_nonneg _)
      _ ≤ D * (√(n : ℝ))⁻¹ * Z n x ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (by rw [hD]; nlinarith [sq_nonneg (2 * C)]) (hs0 n)
  · refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn0, one_mul]

variable {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ} {B : ℝ} {h : ℕ → ℝ} {M : ℝ}

theorem tendsto_local_scale (hM : ∀ n, |h n| ≤ M) :
    Tendsto (fun n : ℕ => h n * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (a := fun n : ℕ => M * (√(n : ℝ))⁻¹) (fun n => ?_)
    (by simpa using hinv.const_mul M)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (√(n : ℝ))⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

omit [IsProbabilityMeasure P] [MeasurableSpace E] in
theorem eventually_local_scale_le (hM : ∀ n, |h n| ≤ M) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, h n ^ 2 * B ^ 2 ≤ n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (M ^ 2 * B ^ 2)]
    with n hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)) hn
  rw [← sq_abs (h n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2

 
theorem IsBoundedScore.integral_localTilt_eq (hg : IsBoundedScore P g B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) {n : ℕ} {c : ℝ} (hn : c ^ 2 * B ^ 2 ≤ n) :
    ∫ y, φ y ∂(localTilt P g n c) = ∫ y, φ y ∂P + c * (√n)⁻¹ * ∫ y, g y * φ y ∂P := by
  have h1 : Integrable φ P := integrable_of_abs_le hφ hC
  have h2 : Integrable (fun y => g y * φ y) P :=
    integrable_of_abs_le (hg.measurable.mul hφ) (C := B * C) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hg.bound x) (hC x) (abs_nonneg _) hg.nonneg
  rw [localTilt, hg.integral_scoreTilt (local_scale_le hn), ← integral_const_mul,
    ← integral_add h1 (h2.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

 
theorem IsBoundedScore.tendsto_integral_localTilt (hg : IsBoundedScore P g B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hM : ∀ n, |h n| ≤ M) :
    Tendsto (fun n => ∫ y, φ y ∂(localTilt P g n (h n))) atTop (𝓝 (∫ y, φ y ∂P)) := by
  have h1 := ((tendsto_local_scale hM).mul_const (∫ y, g y * φ y ∂P)).const_add (∫ y, φ y ∂P)
  rw [zero_mul, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_local_scale_le hM B] with n hn
  exact (hg.integral_localTilt_eq hφ hC hn).symm




theorem IsBoundedScore.tendsto_measure_empMean (hg : IsBoundedScore P g B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hM : ∀ n, |h n| ≤ M) {S : Set ℝ} (hS : MeasurableSet S)
    (hfr : gaussianReal 0 Var[φ; P].toNNReal (frontier S) = 0) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P g n (h n))
      {x | √n * (empMean φ n x - ∫ y, φ y ∂(localTilt P g n (h n))) ∈ S}) atTop
      (𝓝 (gaussianReal 0 Var[φ; P].toNNReal S)) := by
  classical
  set R : ℕ → Measure E := fun n => if h n ^ 2 * B ^ 2 ≤ n then localTilt P g n (h n) else P
    with hR
  have hRp : ∀ n, IsProbabilityMeasure (R n) := fun n => by
    by_cases hn : h n ^ 2 * B ^ 2 ≤ n
    · simp only [hR, hn, ite_true]
      exact hg.isProbabilityMeasure_localTilt hn
    · simp only [hR, hn, ite_false]
      infer_instance
  have hRe : ∀ᶠ n in atTop, R n = localTilt P g n (h n) := by
    filter_upwards [eventually_local_scale_le hM B] with n hn
    simp only [hR, hn, ite_true]
  have hvar : Tendsto (fun n => Var[φ; R n]) atTop (𝓝 ((Var[φ; P].toNNReal : ℝ≥0) : ℝ)) := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_sub (memLp_two_of_abs_le hφ hC)]
    have hC2 (x : E) : |φ x ^ 2| ≤ C ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    refine ((hg.tendsto_integral_localTilt (hφ.pow_const 2) hC2 hM).sub
      ((hg.tendsto_integral_localTilt hφ hC hM).pow 2)).congr' ?_
    filter_upwards [hRe] with n hn
    rw [variance_eq_sub (memLp_two_of_abs_le hφ hC), hn]
    rfl
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_empMean_rows hφ hC hvar) (E := S) hfr
  refine hlim.congr' ?_
  filter_upwards [hRe] with n hRn
  have hm : Measurable fun x : Fin n → E => √n * (empMean φ n x - ∫ y, φ y ∂(R n)) :=
    ((measurable_empMean hφ n).sub_const _).const_mul _
  rw [Measure.coe_toProbabilityMeasure, Measure.map_apply hm hS, hRn]
  rfl

end CovarianceLoss.GaussianInterval
