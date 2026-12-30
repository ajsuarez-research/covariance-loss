import CovarianceLoss.GaussianInterval.LindebergLimits
import CovarianceLoss.TraceClass.DirichletGaussian




















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass
open scoped ENNReal NNReal Topology RealInnerProductSpace

section Total

variable {J : Type*} [Fintype J] {α : J → ℝ}



theorem measure_gammaTotal_div_ge_le (hα : ∀ j, 0 ≤ α j) {s : ℝ} (hs : 0 < s)
    (hsum : ∑ j, α j = s) {δ : ℝ} (hδ : 0 < δ) :
    gammaVectorMeasure α {y | δ ≤ |gammaTotal y / s - 1|} ≤ ENNReal.ofReal (1 / (s * δ ^ 2)) := by
  have h1 (y : J → ℝ) : gammaTotal y / s - 1 = gammaSum (fun _ => s⁻¹) α y := by
    rw [gammaSum, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, gammaTotal]
    field_simp
  have h2 : ∑ j, s⁻¹ ^ 2 * α j = s⁻¹ := by
    rw [← Finset.mul_sum, hsum]
    field_simp
  have h3 := lintegral_sq_gammaSum hα fun _ => s⁻¹
  rw [h2] at h3
  have h4 : {y : J → ℝ | δ ≤ |gammaTotal y / s - 1|} ⊆
      {y | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (gammaSum (fun _ => s⁻¹) α y ^ 2)} := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← h1, ← sq_abs (gammaTotal y / s - 1)]
    exact pow_le_pow_left₀ hδ.le hy 2
  refine (measure_mono h4).trans ((meas_ge_le_lintegral_div
    ((measurable_gammaSum _ _).pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans (le_of_eq ?_))
  rw [h3, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp



theorem tendsto_measure_gammaTotal_div {J : ℕ → Type*} [∀ n, Fintype (J n)] {α : ∀ n, J n → ℝ}
    (hα : ∀ n j, 0 ≤ α n j) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs1 : Tendsto s atTop atTop)
    (hsum : ∀ n, ∑ j, α n j = s n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => gammaVectorMeasure (α n) {y | δ ≤ |gammaTotal y / s n - 1|}) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (1 / (s n * δ ^ 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 1 / (s n * δ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hs1.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => measure_gammaTotal_div_ge_le (hα n) (hs n) (hsum n) hδ

end Total

section Cells

variable {E : Type*} [MeasurableSpace E]




theorem map_cellMean_eq {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {c : E → J} (hc : Measurable c)
    (b : J → ℝ) :
    (stickLaw s hs q).map (fun p : ProbabilityMeasure E => √s * ∫ y, b (c y) ∂(p : Measure E)) =
      (gammaVectorMeasure (cellShape s q c)).map fun y =>
        gammaRow s b y / (gammaTotal y / s) := by
  have h1 : (fun p : ProbabilityMeasure E => √s * ∫ y, b (c y) ∂(p : Measure E)) =
      (fun w : J → ℝ => √s * ∑ j, b j * w j) ∘ cellVector c := by
    funext p
    rw [Function.comp_apply, integral_cells (p : Measure E) hc b]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h2 : (stickLaw s hs q).map
      (fun p : ProbabilityMeasure E => √s * ∫ y, b (c y) ∂(p : Measure E)) =
        dirichletSumLaw (√s) b (cellShape s q c) := by
    rw [h1, ← Measure.map_map (by fun_prop) (measurable_cellVector hc),
      map_cellVector_stickLaw hs q hc]
    rfl
  rw [h2, dirichletSumLaw_eq]
  congr 1
  funext y
  have hs' : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h3 : ∑ j, b j * gammaNormalized y j = (∑ j, b j * y j) / gammaTotal y := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  rw [h3, gammaRow, div_div_eq_mul_div, mul_right_comm, ← mul_div_assoc]
  congr 2
  rw [inv_mul_eq_div, Real.div_sqrt]

variable {J : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, MeasurableSpace (J n)]
  [∀ n, MeasurableSingletonClass (J n)] {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  (hs1 : Tendsto s atTop atTop) {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
  {c : ∀ n, E → J n} (hc : ∀ n, Measurable (c n)) {b : ∀ n, J n → ℝ} {G : ℕ → ℝ}
  (hb : ∀ n y, |b n (c n y)| ≤ G n) (hGs : Tendsto (fun n => G n / √(s n)) atTop (𝓝 0))
  (h0 : ∀ n, ∫ y, b n (c n y) ∂q n = 0) {v : ℝ≥0}
  (hv : Tendsto (fun n => ∫ y, b n (c n y) ^ 2 ∂q n) atTop (𝓝 (v : ℝ)))
include hs hc hb hGs h0 hv



theorem tendsto_gammaRow
    [∀ n, IsProbabilityMeasure (gammaVectorMeasure (cellShape (s n) (q n) (c n)))] :
    Tendsto (fun n => ((gammaVectorMeasure (cellShape (s n) (q n) (c n))).map
      (gammaRow (s n) (b n))).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  simp only [charFun_gammaRow (hs _) (q _) (hc _)]
  have h1 : charFun (gaussianReal 0 v) t = Complex.exp ((-(t ^ 2 / 2 * (v : ℝ)) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [h1]
  refine (Complex.continuous_exp.tendsto _).comp ?_
  have h2 : Tendsto (fun n => ((-(t ^ 2 / 2 * ∫ y, b n (c n y) ^ 2 ∂q n) : ℝ) : ℂ)) atTop
      (𝓝 ((-(t ^ 2 / 2 * (v : ℝ)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.const_mul (t ^ 2 / 2)).neg
  have h3 : Tendsto (fun n => |t| ^ 3 * G n * (∫ y, b n (c n y) ^ 2 ∂q n) / √(s n)) atTop
      (𝓝 0) := by
    have h4 := (hGs.const_mul (|t| ^ 3)).mul hv
    rw [mul_zero, zero_mul] at h4
    exact h4.congr fun n => by ring
  refine h2.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3)
  have h5 : ∀ᶠ n in atTop, |t| * (G n / √(s n)) < 1 / 2 := by
    have h6 := hGs.const_mul |t|
    rw [mul_zero] at h6
    exact h6.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h5] with n hn
  have hs' : 0 < √(s n) := Real.sqrt_pos.2 (hs n)
  rw [dist_comm, dist_eq_norm]
  refine norm_integral_log_sub_le (hs n) (q n) ((measurable_of_countable (b n)).comp (hc n))
    (hb n) (h0 n) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hs'] at hn
  linarith

include hs1

 
theorem tendsto_cellMean :
    Tendsto (fun n => ((stickLaw (s n) (hs n) (q n)).map fun p : ProbabilityMeasure E =>
      √(s n) * ∫ y, b n (c n y) ∂(p : Measure E)).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  have hα (n : ℕ) := cellShape_nonneg (hs n) (q n) (c := c n)
  have (n : ℕ) := isProbabilityMeasure_gammaVectorMeasure (hα n)
  have h1 := tendsto_map_div_of_tendsto_one (fun n => measurable_gammaRow (s n) (b n))
    (fun n => measurable_gammaTotal.div_const (s n)) (tendsto_gammaRow hs hc hb hGs h0 hv)
    fun δ hδ => tendsto_measure_gammaTotal_div hα hs hs1
      (fun n => sum_scaled_weight (hc n) (q n) (s n)) hδ
  refine h1.congr fun n => Subtype.ext ?_
  exact (map_cellMean_eq (hs n) (q n) (hc n) (b n)).symm

end Cells

section Mean

variable {E : Type*} [MeasurableSpace E]

 
theorem integral_sq_scaledMean_le {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (h0 : ∫ y, f y ∂q = 0) :
    ∫ p : ProbabilityMeasure E, (√s * ∫ y, f y ∂(p : Measure E)) ^ 2 ∂(stickLaw s hs q) ≤
      B ^ 2 := by
  have h1 (y : E) : f y ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have h2 : ∫ y, f y ^ 2 ∂q ≤ B ^ 2 := by
    have h3 := integral_mono_of_nonneg (μ := q) (f := fun y => f y ^ 2) (g := fun _ => B ^ 2)
      (ae_of_all _ fun y => sq_nonneg _) (integrable_const _) (ae_of_all _ h1)
    rwa [integral_const, probReal_univ, one_smul] at h3
  have h4 : 0 ≤ ∫ y, f y ^ 2 ∂q := integral_nonneg fun y => sq_nonneg _
  have h5 : s / (s + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [integral_sq_stickLaw q hs hf (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)) h0]
  exact (mul_le_of_le_one_left h4 h5).trans h2






theorem tendsto_scaledMean {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs1 : Tendsto s atTop atTop)
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)] {g : ℕ → E → ℝ}
    (hg : ∀ n, Measurable (g n)) {G : ℕ → ℝ} (hG : ∀ n y, |g n y| ≤ G n)
    (hGs : Tendsto (fun n => G n / √(s n)) atTop (𝓝 0)) (h0 : ∀ n, ∫ y, g n y ∂q n = 0) {v : ℝ≥0}
    (hv : Tendsto (fun n => ∫ y, g n y ^ 2 ∂q n) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((stickLaw (s n) (hs n) (q n)).map fun p : ProbabilityMeasure E =>
      √(s n) * ∫ y, g n y ∂(p : Measure E)).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  choose N c b hc hb0 hgb using fun n =>
    exists_cells_approx (q n) (hg n) (hG n) (h0 n) (one_div_pos.2 (hs n))
  have hinv : Tendsto (fun n => 1 / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs1
  have hroot : Tendsto (fun n => (√(s n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs1)
  have hbm (n : ℕ) : Measurable fun y => b n (c n y) := (measurable_of_countable (b n)).comp (hc n)
  have hbG (n : ℕ) (y : E) : |b n (c n y)| ≤ G n + 2 * (1 / s n) := by
    have h1 := abs_sub_abs_le_abs_sub (b n (c n y)) (g n y)
    rw [abs_sub_comm] at h1
    linarith [hgb n y, hG n y]
  have hG0 (n : ℕ) : 0 ≤ G n := by
    obtain ⟨y⟩ := (q n).nonempty_of_neZero
    exact (abs_nonneg _).trans (hG n y)
  have hGs' : Tendsto (fun n => (G n + 2 * (1 / s n)) / √(s n)) atTop (𝓝 0) := by
    have h1 := hGs.add ((hinv.const_mul 2).mul hroot)
    simp only [mul_zero, add_zero] at h1
    exact h1.congr fun n => by ring
  have hgi (n : ℕ) : Integrable (fun y => g n y) (q n) :=
    Integrable.of_bound (hg n).aestronglyMeasurable (G n) (ae_of_all _ (hG n))
  have hbi (n : ℕ) : Integrable (fun y => b n (c n y)) (q n) :=
    Integrable.of_bound (hbm n).aestronglyMeasurable _ (ae_of_all _ (hbG n))
  have hsq {f : E → ℝ} (n : ℕ) (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
      Integrable (fun y => f y ^ 2) (q n) :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2)
  have hv' : Tendsto (fun n => ∫ y, b n (c n y) ^ 2 ∂q n) atTop (𝓝 (v : ℝ)) := by
    have h1 : Tendsto (fun n => 2 * (1 / s n) * (2 * G n + 2 * (1 / s n))) atTop (𝓝 0) := by
      have h2 := ((hGs.mul hroot).const_mul 4).add ((hinv.mul hinv).const_mul 4)
      simp only [mul_zero, add_zero] at h2
      refine h2.congr fun n => ?_
      have h3 : (√(s n))⁻¹ * (√(s n))⁻¹ = 1 / s n := by
        rw [← mul_inv, Real.mul_self_sqrt (hs n).le, one_div]
      calc 4 * (G n / √(s n) * (√(s n))⁻¹) + 4 * (1 / s n * (1 / s n))
          = 4 * G n * ((√(s n))⁻¹ * (√(s n))⁻¹) + 4 * (1 / s n * (1 / s n)) := by ring
        _ = 2 * (1 / s n) * (2 * G n + 2 * (1 / s n)) := by
            rw [h3]
            ring
    refine hv.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1)
    rw [dist_comm, Real.dist_eq, ← integral_sub (hsq n (hbm n) (hbG n)) (hsq n (hg n) (hG n))]
    have h2 := norm_integral_le_of_norm_le_const (μ := q n)
      (f := fun y => b n (c n y) ^ 2 - g n y ^ 2)
      (C := 2 * (1 / s n) * (2 * G n + 2 * (1 / s n))) (ae_of_all _ fun y => ?_)
    · rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h2
    · have h3 : b n (c n y) ^ 2 - g n y ^ 2 =
          -(g n y - b n (c n y)) * (b n (c n y) + g n y) := by ring
      have h4 := hs n
      rw [h3, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (hgb n y) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      linarith [hbG n y, hG n y]
  have hmean {f : ℕ → E → ℝ} (hf : ∀ n, Measurable (f n)) (n : ℕ) :
      Measurable fun p : ProbabilityMeasure E => √(s n) * ∫ y, f n y ∂(p : Measure E) :=
    (measurable_mean (hf n)).const_mul _
  refine tendsto_map_of_lintegral_abs_sub (hmean hg) (hmean hbm)
    (tendsto_cellMean hs hs1 hc hbG hGs' hb0 hv') ?_
  have h1 : Tendsto (fun n => ENNReal.ofReal (2 * (1 / s n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hinv.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have h2 (p : ProbabilityMeasure E) : √(s n) * ∫ y, g n y ∂(p : Measure E) -
      √(s n) * ∫ y, b n (c n y) ∂(p : Measure E) =
        √(s n) * ∫ y, (g n y - b n (c n y)) ∂(p : Measure E) := by
    rw [integral_sub (Integrable.of_bound (hg n).aestronglyMeasurable _ (ae_of_all _ (hG n)))
      (Integrable.of_bound (hbm n).aestronglyMeasurable _ (ae_of_all _ (hbG n))), mul_sub]
  simp only [h2]
  refine lintegral_abs_stickLaw_le (hs n) (q n) ((hg n).sub (hbm n)) (hgb n) ?_
  exact (integral_sub (hgi n) (hbi n)).trans (by rw [h0, hb0, sub_zero])

end Mean

section Projection

variable {E : Type*} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]




theorem tendsto_inner_scaledMean {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs1 : Tendsto s atTop atTop)
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)] {Φ : E → H} (hΦ : StronglyMeasurable Φ)
    {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) {C : Operator H}
    (hC : Tendsto (fun n => covariance (q n) Φ) atTop (𝓝 C)) (u : H) :
    Tendsto (fun n => ((stickLaw (s n) (hs n) (q n)).map fun p : ProbabilityMeasure E =>
      ⟪u, √(s n) • (∫ y, Φ y ∂(p : Measure E) - ∫ y, Φ y ∂q n)⟫).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 ⟪(C : H →L[ℝ] H) u, u⟫.toNNReal).toProbabilityMeasure) := by
  have hi (m : Measure E) [IsProbabilityMeasure m] : MemLp Φ 2 m :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hpos : 0 ≤ ⟪(C : H →L[ℝ] H) u, u⟫ :=
    (tendsto_isPositive hC fun n => covariance_isPositive (hi (q n))).inner_nonneg_left u
  have hm (n : ℕ) : ‖∫ z, Φ z ∂q n‖ ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q n) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  have hv : Tendsto (fun n => ∫ y, ⟪u, Φ y - ∫ z, Φ z ∂q n⟫ ^ 2 ∂q n) atTop
      (𝓝 (⟪(C : H →L[ℝ] H) u, u⟫.toNNReal : ℝ)) := by
    have h1 := ((coeff u u).continuous.tendsto C).comp hC
    simp only [Function.comp_def, coeff_apply] at h1
    rw [Real.coe_toNNReal _ hpos]
    exact h1.congr fun n => (integral_sq_inner_sub (q n) (hi (q n)) u).symm
  have h1 := tendsto_scaledMean hs hs1 (q := q) (g := fun n y => ⟪u, Φ y - ∫ z, Φ z ∂q n⟫)
    (G := fun _ => ‖u‖ * (2 * B))
    (fun n => (stronglyMeasurable_const.inner (hΦ.sub stronglyMeasurable_const)).measurable)
    (fun n y => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by linarith [hB y, hm n])) (norm_nonneg u)))
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs1))
    (fun n => integral_inner_sub (q n) (hi (q n)) u) hv
  refine h1.congr fun n => ?_
  congr 2
  funext p
  have h2 : Integrable Φ (p : Measure E) := (hi (p : Measure E)).integrable one_le_two
  have h3 : Integrable (fun y => Φ y - ∫ z, Φ z ∂q n) (p : Measure E) :=
    h2.sub (integrable_const _)
  rw [real_inner_smul_right, integral_inner h3, integral_sub h2 (integrable_const _),
    integral_const, probReal_univ, one_smul]

end Projection

end CovarianceLoss.PrintedSteps
