import CovarianceLoss.GaussianInterval.PairedQuantile















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section OneHistory

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {f : E → ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ}

 
noncomputable def standardErrorLaw (κ : ∀ n, Kernel (Fin n → E) ℝ) (f : E → ℝ) (v : ℝ) (n : ℕ)
    (x : Fin n → E) : Measure ℝ :=
  (κ n x).map fun y => √n / √v * (y - empMean f n x)

variable [∀ n, IsMarkovKernel (κ n)]

instance isProbabilityMeasure_standardErrorLaw (v : ℝ) (n : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure (standardErrorLaw κ f v n x) := by
  rw [standardErrorLaw]
  infer_instance

variable {n : ℕ} {x : Fin n → E}

theorem memLp_standardErrorLaw (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (v : ℝ) :
    MemLp (fun y : ℝ => y) 2 (standardErrorLaw κ f v n x) := by
  rw [standardErrorLaw]
  refine (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr ?_
  exact (h2.sub (memLp_const (empMean f n x))).const_mul (√n / √v)

theorem integral_standardErrorLaw (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (v : ℝ) :
    ∫ y, y ∂(standardErrorLaw κ f v n x) =
      √n / √v * (∫ z, z ∂(κ n x) - empMean f n x) := by
  rw [standardErrorLaw, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_sub (h2.integrable (by norm_num)) (integrable_const _)]
  simp

theorem variance_standardErrorLaw (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) {v : ℝ} (hv : 0 < v) :
    Var[fun y => y; standardErrorLaw κ f v n x] =
      (∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) / v := by
  rw [variance_eq_integral (by fun_prop), integral_standardErrorLaw h2, standardErrorLaw,
    integral_map (by fun_prop) (by fun_prop), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← mul_sub, sub_sub_sub_cancel_right, mul_pow, mul_pow, div_pow, Real.sq_sqrt hv.le]
  ring

theorem toReal_halfWidthSq_standardErrorLaw (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) {v : ℝ}
    (hv : 0 < v) (hn : 0 < n) :
    (halfWidthSq (standardErrorLaw κ f v n x)).toReal = reportedWidth (κ n x) v n := by
  have h1 := h2.integrable_sq.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)] at h1
  rw [standardErrorLaw, halfWidthSq_rescale_eq_reportedWidth _ hv hn _ h1.ne,
    ENNReal.toReal_ofReal]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun u _ => ?_)
  exact sq_nonneg _

theorem toReal_wassersteinTwo_empiricalErrorLaw (hv : 0 < Var[f; P]) (n : ℕ) (x : Fin n → E) :
    (wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)).toReal =
      √Var[f; P] *
        (wassersteinTwo (standardErrorLaw κ f Var[f; P] n x) (gaussianReal 0 1)).toReal := by
  rw [wassersteinTwo_empiricalErrorLaw hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), standardErrorLaw]

theorem wassersteinTwo_empiricalErrorLaw_ne_top (h2 : MemLp (fun y : ℝ => y) 2 (κ n x))
    (hv : 0 < Var[f; P]) :
    wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) ≠ ∞ := by
  rw [wassersteinTwo_empiricalErrorLaw hv]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (wassersteinTwo_gaussianReal_ne_top (memLp_standardErrorLaw (f := f) h2 Var[f; P]))

 
theorem paired_width_le (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (hv : 0 < Var[f; P])
    (hn : 0 < n) :
    (√n * (∫ z, z ∂(κ n x) - empMean f n x)) ^ 2 +
        (∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) -
          Var[f; P] * reportedWidth (κ n x) Var[f; P] n) +
        Var[f; P] * (√(reportedWidth (κ n x) Var[f; P] n) - 1) ^ 2 ≤
      (wassersteinTwo (empiricalErrorLaw κ f n x)
        (gaussianReal 0 Var[f; P].toNNReal)).toReal ^ 2 := by
  have h1 := paired_quantile_le (memLp_standardErrorLaw (f := f) h2 Var[f; P])
  rw [integral_standardErrorLaw h2, variance_standardErrorLaw h2 hv,
    toReal_halfWidthSq_standardErrorLaw h2 hv hn] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hv.le
  have h4 : √Var[f; P] ^ 2 = Var[f; P] := Real.sq_sqrt hv.le
  rw [toReal_wassersteinTwo_empiricalErrorLaw hv, mul_pow √Var[f; P], h4]
  refine le_trans (le_of_eq ?_) h3
  have h5 : (√n / √Var[f; P] * (∫ z, z ∂(κ n x) - empMean f n x)) ^ 2 =
      (√n * (∫ z, z ∂(κ n x) - empMean f n x)) ^ 2 / Var[f; P] := by
    rw [mul_pow, div_pow, h4, mul_pow]
    ring
  rw [h5]
  field_simp

 
theorem sq_displacement_add_le (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (hv : 0 < Var[f; P]) :
    (√n * (∫ z, z ∂(κ n x) - empMean f n x)) ^ 2 +
        (√(∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) - √Var[f; P]) ^ 2 ≤
      (wassersteinTwo (empiricalErrorLaw κ f n x)
        (gaussianReal 0 Var[f; P].toNNReal)).toReal ^ 2 := by
  have h1 := sq_mean_add_sq_sqrt_variance_le (memLp_standardErrorLaw (f := f) h2 Var[f; P])
  rw [integral_standardErrorLaw h2, variance_standardErrorLaw h2 hv, Real.sqrt_div' _ hv.le] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hv.le
  have h4 : √Var[f; P] ^ 2 = Var[f; P] := Real.sq_sqrt hv.le
  have h6 : √Var[f; P] ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [toReal_wassersteinTwo_empiricalErrorLaw hv, mul_pow √Var[f; P], h4]
  refine le_trans (le_of_eq ?_) h3
  set s := √(∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x))
  set e := ∫ z, z ∂(κ n x) - empMean f n x
  set σ := √Var[f; P]
  rw [← h4]
  field_simp



theorem variance_shortfall_le (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (hv : 0 < Var[f; P]) :
    Var[f; P] - ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) ≤
      Var[f; P] * (2 * shortfallRadius (standardErrorLaw κ f Var[f; P] n x) -
        shortfallRadius (standardErrorLaw κ f Var[f; P] n x) ^ 2) := by
  have h1 := one_sub_variance_le (memLp_standardErrorLaw (f := f) h2 Var[f; P])
  rw [variance_standardErrorLaw h2 hv] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hv.le
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hv.ne'] at h3

 
theorem shortfall_le_distance (hv : 0 < Var[f; P]) (n : ℕ) (x : Fin n → E) :
    Var[f; P] * (2 * shortfallRadius (standardErrorLaw κ f Var[f; P] n x) -
        shortfallRadius (standardErrorLaw κ f Var[f; P] n x) ^ 2) ≤
      2 * √Var[f; P] * (wassersteinTwo (empiricalErrorLaw κ f n x)
        (gaussianReal 0 Var[f; P].toNNReal)).toReal := by
  have h1 := shortfallRadius_le (standardErrorLaw κ f Var[f; P] n x)
  have h3 : √Var[f; P] ^ 2 = Var[f; P] := Real.sq_sqrt hv.le
  rw [toReal_wassersteinTwo_empiricalErrorLaw hv]
  calc Var[f; P] * (2 * shortfallRadius (standardErrorLaw κ f Var[f; P] n x) -
        shortfallRadius (standardErrorLaw κ f Var[f; P] n x) ^ 2)
      ≤ Var[f; P] * (2 * (wassersteinTwo (standardErrorLaw κ f Var[f; P] n x)
          (gaussianReal 0 1)).toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ hv.le
        linarith [sq_nonneg (shortfallRadius (standardErrorLaw κ f Var[f; P] n x))]
    _ = 2 * √Var[f; P] * (√Var[f; P] * (wassersteinTwo (standardErrorLaw κ f Var[f; P] n x)
          (gaussianReal 0 1)).toReal) := by
        rw [show ∀ q : ℝ, 2 * √Var[f; P] * (√Var[f; P] * q) = √Var[f; P] ^ 2 * (2 * q) from
          fun q => by ring, h3]



theorem variance_deficit_le_two (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (hv : 0 < Var[f; P]) :
    ENNReal.ofReal (Var[f; P] - ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) ≤
      ENNReal.ofReal (2 * √Var[f; P]) *
        wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  rw [← ENNReal.ofReal_toReal (wassersteinTwo_empiricalErrorLaw_ne_top (f := f) h2 hv),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    ((variance_shortfall_le h2 hv).trans (shortfall_le_distance hv n x))

end OneHistory

section Loss

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {f : E → ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ} {a : ℝ} {V Ω : ∀ n, (Fin n → E) → ℝ}




theorem HasCovarianceLoss.bookkeeping (h : HasCovarianceLoss κ a V Ω) (v : ℝ) (n : ℕ)
    (x : Fin n → E) :
    Ω n x + (1 - n / (a + n + 1)) * V n x + max (v - V n x) 0 =
      max (V n x - v) 0 + (v - ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) := by
  rw [h.identity n x]
  rcases le_total v (V n x) with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

variable [∀ n, IsMarkovKernel (κ n)]



theorem HasCovarianceLoss.max_loss_le (h : HasCovarianceLoss κ a V Ω) {n : ℕ} {x : Fin n → E}
    (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (hv : 0 < Var[f; P]) (hn : 0 < n) :
    max (Ω n x) |V n x - Var[f; P]| ≤ max (V n x - Var[f; P]) 0 +
      Var[f; P] * (2 * shortfallRadius (standardErrorLaw κ f Var[f; P] n x) -
        shortfallRadius (standardErrorLaw κ f Var[f; P] n x) ^ 2) := by
  have h1 := variance_shortfall_le (f := f) (P := P) h2 hv
  have h3 := h.variance_le hn x
  have h4 := h.loss_nonneg n x
  have h5 := le_max_left (V n x - Var[f; P]) 0
  have h6 := le_max_right (V n x - Var[f; P]) 0
  have h7 := mul_nonneg hv.le
    (two_mul_shortfallRadius_sub_sq_nonneg (standardErrorLaw κ f Var[f; P] n x))
  refine max_le (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)

 
theorem HasCovarianceLoss.ofReal_max_loss_le (h : HasCovarianceLoss κ a V Ω) {n : ℕ}
    {x : Fin n → E} (h2 : MemLp (fun y : ℝ => y) 2 (κ n x)) (hv : 0 < Var[f; P]) (hn : 0 < n) :
    ENNReal.ofReal (max (Ω n x) |V n x - Var[f; P]|) ≤ ENNReal.ofReal (V n x - Var[f; P]) +
      ENNReal.ofReal (2 * √Var[f; P]) *
        wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  rw [← ENNReal.ofReal_toReal (wassersteinTwo_empiricalErrorLaw_ne_top (f := f) h2 hv),
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal ((h.max_loss_le h2 hv hn).trans
    (add_le_add le_rfl (shortfall_le_distance hv n x)))).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq ?_) le_rfl)
  rcases le_total (V n x - Var[f; P]) 0 with h1 | h1
  · rw [max_eq_right h1, ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_zero]
  · rw [max_eq_left h1]

end Loss

section Limits

variable {E : Type*} [MeasurableSpace E] {P : Measure E}

 
theorem VanishesInProbability.of_le_comp {X Y : ∀ n, (Fin n → E) → ℝ≥0∞}
    (hY : VanishesInProbability P Y) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x, X n x ≤ φ (Y n x)) : VanishesInProbability P X := by
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := ENNReal.nhds_zero_basis.eventually_iff.mp (hφ.eventually_lt_const hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  exact absurd (hω.trans (hn _)) (not_le.mpr (hδφ (not_le.mp hcon)))

private theorem tendsto_mul_two_add (c : ℝ) :
    Tendsto (fun y : ℝ≥0∞ => ENNReal.ofReal c * (y * (2 + y))) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ≥0∞ => y * (2 + y)) (𝓝 0) (𝓝 (0 * (2 + 0))) :=
    ENNReal.Tendsto.mul tendsto_id (Or.inr (by simp)) (tendsto_const_nhds.add tendsto_id)
      (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at h1
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) h1 (Or.inr ENNReal.ofReal_ne_top)
  rwa [mul_zero] at h2

variable {f : E → ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]

theorem vanishes_standardErrorLaw_iff (hv : 0 < Var[f; P]) :
    (VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) ↔
    VanishesInProbability P fun n x =>
      wassersteinTwo (standardErrorLaw κ f Var[f; P] n x) (gaussianReal 0 1) := by
  have hs : ENNReal.ofReal √Var[f; P] ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hv)).ne'
  constructor
  · intro h
    refine h.of_le_const_mul (c := (ENNReal.ofReal √Var[f; P])⁻¹) (ENNReal.inv_ne_top.mpr hs)
      (Eventually.of_forall fun n x => ?_)
    rw [wassersteinTwo_empiricalErrorLaw hv, ← mul_assoc,
      ENNReal.inv_mul_cancel hs ENNReal.ofReal_ne_top, one_mul, standardErrorLaw]
  · intro h
    refine h.of_le_const_mul (c := ENNReal.ofReal √Var[f; P]) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun n x => ?_)
    rw [wassersteinTwo_empiricalErrorLaw hv, standardErrorLaw]




theorem converges_of_vanishes (hv : 0 < Var[f; P])
    (h2 : ∀ n, 0 < n → ∀ x, MemLp (fun y : ℝ => y) 2 (κ n x))
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    ConvergesInProbability P (fun n x => √n * (∫ z, z ∂(κ n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P
        (fun n x => ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) Var[f; P] ∧
      ConvergesInProbability P (fun n x => reportedWidth (κ n x) Var[f; P] n) 1 ∧
      ConvergesInProbability P (fun n x => ∫ u in Ioo (0 : ℝ) 1,
        (lawMidpoint (standardErrorLaw κ f Var[f; P] n x) u -
          ∫ y, y ∂(standardErrorLaw κ f Var[f; P] n x)) ^ 2) 0 := by
  have hD := (vanishes_standardErrorLaw_iff hv).mp hlim
  have hs := Real.sqrt_pos.mpr hv
  have hfin : ∀ n, 0 < n → ∀ x,
      wassersteinTwo (standardErrorLaw κ f Var[f; P] n x) (gaussianReal 0 1) ≠ ∞ :=
    fun n hn x => wassersteinTwo_gaussianReal_ne_top (memLp_standardErrorLaw (h2 n hn x) _)
  have hφ : ∀ {c : ℝ}, 0 ≤ c → ∀ {n : ℕ}, 0 < n → ∀ {x : Fin n → E} {q : ℝ},
      q ≤ c * ((wassersteinTwo (standardErrorLaw κ f Var[f; P] n x) (gaussianReal 0 1)).toReal *
        (2 + (wassersteinTwo (standardErrorLaw κ f Var[f; P] n x)
          (gaussianReal 0 1)).toReal)) →
      ENNReal.ofReal q ≤ ENNReal.ofReal c *
        (wassersteinTwo (standardErrorLaw κ f Var[f; P] n x) (gaussianReal 0 1) *
          (2 + wassersteinTwo (standardErrorLaw κ f Var[f; P] n x) (gaussianReal 0 1))) := by
    intro c hc n hn x q hq
    have h3 : (0 : ℝ) ≤ (wassersteinTwo (standardErrorLaw κ f Var[f; P] n x)
      (gaussianReal 0 1)).toReal := ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_le_ofReal hq).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul h3, ENNReal.ofReal_add zero_le_two h3,
      ENNReal.ofReal_toReal (hfin n hn x), ENNReal.ofReal_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hlim.mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    have h3 := sq_displacement_add_le (f := f) (h2 n hn x) hv
    rw [sub_zero, ← ENNReal.ofReal_toReal
      (wassersteinTwo_empiricalErrorLaw_ne_top (f := f) (h2 n hn x) hv)]
    refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq ?_ ENNReal.toReal_nonneg)
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h3
  · refine hD.of_le_comp (tendsto_mul_two_add Var[f; P]) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    refine hφ hv.le hn ?_
    have h3 := (abs_moments_le (memLp_standardErrorLaw (f := f) (h2 n hn x) Var[f; P])).2.2.1
    rw [variance_standardErrorLaw (h2 n hn x) hv] at h3
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hv.le)
    rw [← abs_of_pos hv, ← abs_mul, abs_of_pos hv, mul_sub, mul_one, mul_div_cancel₀ _ hv.ne']
  · refine hD.of_le_comp (tendsto_mul_two_add 1) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    refine hφ zero_le_one hn ?_
    have h3 := (abs_moments_le (memLp_standardErrorLaw (f := f) (h2 n hn x) Var[f; P])).2.2.2
    rwa [toReal_halfWidthSq_standardErrorLaw (h2 n hn x) hv hn, ← one_mul (_ * _)] at h3
  · refine hD.of_le_comp (tendsto_mul_two_add 1) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    refine hφ zero_le_one hn ?_
    have h3 := (abs_moments_le (memLp_standardErrorLaw (f := f) (h2 n hn x) Var[f; P])).2.1
    rw [sub_zero, abs_of_nonneg (integral_nonneg fun u => sq_nonneg _), one_mul]
    refine h3.trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    linarith



theorem HasCovarianceLoss.vanishes_max_loss {a : ℝ} {V Ω : ∀ n, (Fin n → E) → ℝ}
    (h : HasCovarianceLoss κ a V Ω) (hv : 0 < Var[f; P])
    (h2 : ∀ n, 0 < n → ∀ x, MemLp (fun y : ℝ => y) 2 (κ n x))
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - Var[f; P]))
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    VanishesInProbability P fun n x => ENNReal.ofReal (max (Ω n x) |V n x - Var[f; P]|) := by
  refine hceil.of_le_add (hlim.const_mul (c := ENNReal.ofReal (2 * √Var[f; P]))
    ENNReal.ofReal_ne_top) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn x
  exact h.ofReal_max_loss_le (h2 n hn x) hv hn

end Limits

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ} {P : Measure E}

 
theorem memLp_terminalLaw (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    MemLp (fun y : ℝ => y) 2 (R.terminalLaw f n x) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h1 := second_moment_ne_top (fourth_moment_le_of_terminalBounds
    fun n x => R.terminalBounds ha hf hB n x) hv hn x
  refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]
  exact h1.lt_top




theorem paired_width_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    (√n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) ^ 2 +
        (n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x -
          Var[f; P] * reportedWidth (R.terminalLaw f n x) Var[f; P] n) +
        Var[f; P] * (√(reportedWidth (R.terminalLaw f n x) Var[f; P] n) - 1) ^ 2 ≤
      (wassersteinTwo (empiricalErrorLaw (R.terminalLaw f) f n x)
        (gaussianReal 0 Var[f; P].toNNReal)).toReal ^ 2 := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h1 := GaussianInterval.paired_width_le (f := f) (R.memLp_terminalLaw ha hf hB hv hn x) hv hn
  rwa [R.integral_terminalLaw ha hf hB, R.covariance_loss_identity ha hf hB] at h1



theorem max_futureLoss_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    max (R.futureLoss f n x) |Var[f; R.opinion n x] - Var[f; P]| ≤
      max (Var[f; R.opinion n x] - Var[f; P]) 0 + Var[f; P] *
        (2 * shortfallRadius (standardErrorLaw (R.terminalLaw f) f Var[f; P] n x) -
          shortfallRadius (standardErrorLaw (R.terminalLaw f) f Var[f; P] n x) ^ 2) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  exact (hasCovarianceLoss_of_terminalBounds ha.le
    fun n x => R.terminalBounds ha hf hB n x).max_loss_le (R.memLp_terminalLaw ha hf hB hv hn x)
      hv hn

 
theorem max_futureLoss_le_distance (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    max (R.futureLoss f n x) |Var[f; R.opinion n x] - Var[f; P]| ≤
      max (Var[f; R.opinion n x] - Var[f; P]) 0 + 2 * √Var[f; P] *
        (wassersteinTwo (empiricalErrorLaw (R.terminalLaw f) f n x)
          (gaussianReal 0 Var[f; P].toNNReal)).toReal := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  exact (R.max_futureLoss_le ha hf hB hv hn x).trans
    (add_le_add le_rfl (shortfall_le_distance hv n x))

 
theorem converges_of_vanishes (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) (hlim : VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    ConvergesInProbability P
        (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P (fun n x =>
        n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x) Var[f; P] ∧
      ConvergesInProbability P (fun n x => reportedWidth (R.terminalLaw f n x) Var[f; P] n) 1 ∧
      ConvergesInProbability P (fun n x => ∫ u in Ioo (0 : ℝ) 1,
        (lawMidpoint (standardErrorLaw (R.terminalLaw f) f Var[f; P] n x) u -
          ∫ y, y ∂(standardErrorLaw (R.terminalLaw f) f Var[f; P] n x)) ^ 2) 0 := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h := GaussianInterval.converges_of_vanishes hv
    (fun n hn x => R.memLp_terminalLaw ha hf hB hv hn x) hlim
  simpa only [R.integral_terminalLaw ha hf hB, R.covariance_loss_identity ha hf hB] using h

end HarmonicRule

end CovarianceLoss.GaussianInterval
