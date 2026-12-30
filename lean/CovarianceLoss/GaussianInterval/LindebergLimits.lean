import CovarianceLoss.GaussianInterval.BayesianBootstrap
import CovarianceLoss.GaussianInterval.CellLimits
import CovarianceLoss.GaussianInterval.LindebergRows
import CovarianceLoss.GaussianInterval.TiltedLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter AsymptoticStatistics
open scoped ENNReal NNReal Topology

private theorem tendsto_inv_sqrt : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

section Score

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ}
  {B : ℝ}



theorem IsBoundedScore.weakConverges_scoreSum_sub (hg : IsBoundedScore P g B) {h : ℕ → ℝ} {M : ℝ}
    (hM : ∀ n, |h n| ≤ M) :
    WeakConverges (fun n => (Measure.pi fun _ : Fin n => localTilt P g n (h n)).map fun x =>
      scoreSum g n x - h n) (gaussianReal 0 1) := by
  have hB := hg.nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (M ^ 2 * B ^ 2)
  have hN : ∀ k : ℕ, (h (k + (n₀ + 1))) ^ 2 * B ^ 2 ≤ ((k + (n₀ + 1) : ℕ) : ℝ) := fun k => by
    have h1 : (h (k + (n₀ + 1))) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
    push_cast
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((k + (n₀ + 1) : ℕ) : ℝ) := fun k => by positivity
  have hshift : Tendsto (fun k : ℕ => (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_sqrt.comp (tendsto_add_atTop_nat (n₀ + 1))
  have hsc : ∀ k : ℕ, |h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹| ≤
      M * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ := fun k => by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have hone : ∀ k : ℕ, (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ ≤ 1 := fun k => by
    have h1 : 1 ≤ k + (n₀ + 1) := by omega
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast h1))
  have : ∀ k, IsProbabilityMeasure (localTilt P g (k + (n₀ + 1)) (h (k + (n₀ + 1)))) := fun k =>
    hg.isProbabilityMeasure_localTilt (hN k)
  have hlim := tendsto_rowSum_of_bounded (ι := fun k => Fin (k + (n₀ + 1)))
    (Q := fun k _ => localTilt P g (k + (n₀ + 1)) (h (k + (n₀ + 1))))
    (Z := fun k _ x => (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ *
      (g x - h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹)) (v := 1)
    (fun k _ => (hg.measurable.sub_const _).const_mul _)
    (c := fun k => (B + M) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹)
    (by simpa using hshift.const_mul (B + M))
    (fun k _ x => by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ by positivity), mul_comm]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hg.bound x) ?_))
        (by positivity)
      exact (hsc k).trans (mul_le_of_le_one_right hM0 (hone k)))
    (Eventually.of_forall fun k _ => by
      have hi : Integrable g (localTilt P g (k + (n₀ + 1)) (h (k + (n₀ + 1)))) :=
        Integrable.of_bound hg.measurable.aestronglyMeasurable B
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg.bound x)
      have h1 : ∫ x, g x ∂(localTilt P g (k + (n₀ + 1)) (h (k + (n₀ + 1)))) =
          h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ :=
        hg.integral_score (local_scale_le (hN k))
      rw [integral_const_mul, integral_sub hi (integrable_const _), h1, integral_const,
        probReal_univ, one_smul, sub_self, mul_zero]) ?_
  · have h3 : ∀ k, ((Measure.pi fun _ : Fin (k + (n₀ + 1)) =>
        localTilt P g (k + (n₀ + 1)) (h (k + (n₀ + 1)))).map fun x =>
          ∑ i, (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ *
            (g (x i) - h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹)) =
        (Measure.pi fun _ : Fin (k + (n₀ + 1)) =>
          localTilt P g (k + (n₀ + 1)) (h (k + (n₀ + 1)))).map fun x =>
            scoreSum g (k + (n₀ + 1)) x - h (k + (n₀ + 1)) := fun k => by
      congr 1
      funext x
      have hs : (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ =
          (((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (hpos k).le]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, scoreSum, mul_sub]
      congr 1
      calc (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ * (((k + (n₀ + 1) : ℕ) : ℝ) *
            (h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹)) =
          h (k + (n₀ + 1)) * (((k + (n₀ + 1) : ℕ) : ℝ) *
            ((√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹)) := by ring
        _ = h (k + (n₀ + 1)) := by rw [hs, mul_inv_cancel₀ (hpos k).ne', mul_one]
    intro F
    refine (tendsto_add_atTop_iff_nat (n₀ + 1)).1 ?_
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim F).congr fun k => ?_
    exact congrArg (fun m : Measure ℝ => ∫ y, F y ∂m) (h3 k)
  · have hc0 : Tendsto (fun k : ℕ => h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹) atTop
        (𝓝 0) :=
      squeeze_zero_norm (a := fun k : ℕ => M * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹)
        (fun k => (Real.norm_eq_abs _).trans_le (hsc k)) (by simpa using hshift.const_mul M)
    have h1 : Tendsto (fun k : ℕ => 1 + h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹ *
        (∫ x, g x ^ 3 ∂P) - (h (k + (n₀ + 1)) * (√((k + (n₀ + 1) : ℕ) : ℝ))⁻¹) ^ 2) atTop
          (𝓝 (((1 : ℝ≥0) : ℝ))) := by
      simpa using ((hc0.mul_const (∫ x, g x ^ 3 ∂P)).const_add 1).sub (hc0.pow 2)
    refine h1.congr fun k => ?_
    simp only [mul_pow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul,
      localTilt, hg.integral_sq_sub (local_scale_le (hN k)), inv_pow, Real.sq_sqrt (hpos k).le,
      ← mul_assoc, mul_inv_cancel₀ (hpos k).ne', one_mul, mul_pow, inv_pow,
      Real.sq_sqrt (hpos k).le]

end Score

section Exponential

variable {a : ∀ n, Fin n → ℝ} {C : ℝ} {v : ℝ≥0}

private theorem integrable_sq_sub_one : Integrable (fun x : ℝ => (x - 1) ^ 2) (expMeasure 1) :=
  (memLp_two_expMeasure.sub (memLp_const 1)).integrable_sq

private theorem measurableSet_abs_sub_one (R : ℝ) : MeasurableSet {x : ℝ | R < |x - 1|} :=
  measurableSet_lt measurable_const (by fun_prop)

 
theorem tendsto_setIntegral_sq_sub_one :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x - 1|}, (x - 1) ^ 2 ∂(expMeasure 1)) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => ∫ x, ({x : ℝ | R < |x - 1|} : Set ℝ).indicator
      (fun x => (x - 1) ^ 2) x ∂(expMeasure 1)) atTop (𝓝 (∫ _x, (0 : ℝ) ∂(expMeasure 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (x - 1) ^ 2)
      (Eventually.of_forall fun R => ((by fun_prop : Measurable fun x : ℝ => (x - 1) ^ 2).indicator
        (measurableSet_abs_sub_one R)).aestronglyMeasurable)
      (Eventually.of_forall fun R => ae_of_all _ fun x => ?_) integrable_sq_sub_one
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, indicator_apply]
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]
      · rw [abs_zero]
        positivity
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |x - 1|] with R hR
      rw [indicator_of_notMem]
      exact not_lt.2 hR
  rw [integral_zero] at h1
  exact h1.congr fun R => integral_indicator (measurableSet_abs_sub_one R)

 
theorem tendsto_lindeberg_exponential (hC : ∀ n j, |a n j| ≤ C)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, a n j ^ 2) atTop (𝓝 (v : ℝ))) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => ∑ j : Fin n, ∫ x in {x : ℝ | ε < |(√n)⁻¹ * a n j * (x - 1)|},
      ((√n)⁻¹ * a n j * (x - 1)) ^ 2 ∂(expMeasure 1)) atTop (𝓝 0) := by
  have hC1 : 0 < |C| + 1 := by positivity
  have hR : Tendsto (fun n : ℕ => ε / (|C| + 1) * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have h1 := hv.mul (tendsto_setIntegral_sq_sub_one.comp hR)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun x => sq_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h2 : ∀ x : ℝ, ((√n)⁻¹ * a n j * (x - 1)) ^ 2 = (n : ℝ)⁻¹ * a n j ^ 2 * (x - 1) ^ 2 :=
    fun x => by rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn0.le]
  simp only [h2]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_set integrable_sq_sub_one.integrableOn
    (ae_of_all _ fun x => sq_nonneg _) (Eventually.of_forall fun x hx => ?_)
  have hx1 : ε < |(√n)⁻¹ * a n j * (x - 1)| := hx
  change ε / (|C| + 1) * √(n : ℝ) < |x - 1|
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs)] at hx1
  have h3 : |a n j| ≤ |C| + 1 := (hC n j).trans ((le_abs_self C).trans (by linarith))
  have h4 : (√(n : ℝ))⁻¹ * |a n j| * |x - 1| ≤ (√(n : ℝ))⁻¹ * (|C| + 1) * |x - 1| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (abs_nonneg _)
  have h5 := hx1.trans_le h4
  rw [div_mul_eq_mul_div, div_lt_iff₀ hC1]
  have h6 : (√(n : ℝ))⁻¹ * (|C| + 1) * |x - 1| = |x - 1| * (|C| + 1) / √(n : ℝ) := by ring
  rwa [h6, lt_div_iff₀ hs] at h5



theorem tendsto_scaled_sum_of_lindeberg (hC : ∀ n j, |a n j| ≤ C)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, a n j ^ 2) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((unitExponentials n).map (scaledSum (a n))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine tendsto_rowSum_of_lindeberg (Q := fun n (_ : Fin n) => expMeasure 1)
    (Z := fun n j x => (√n)⁻¹ * a n j * (x - 1)) (fun n j => by fun_prop)
    (fun n j => (memLp_two_expMeasure.sub (memLp_const 1)).const_mul _)
    (Eventually.of_forall fun n j => ?_) ?_ fun ε hε => tendsto_lindeberg_exponential hC hv hε
  · rw [integral_const_mul, integral_sub_one_expMeasure, mul_zero]
  · refine hv.congr fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ x : ℝ, ((√n)⁻¹ * a n j * (x - 1)) ^ 2 = (n : ℝ)⁻¹ * a n j ^ 2 * (x - 1) ^ 2 :=
      fun x => by rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [h1]
    rw [integral_const_mul, integral_sq_sub_one_expMeasure, mul_one]



theorem tendsto_map_div_of_tendsto_one {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {R : ∀ n, Measure (𝒳 n)} [∀ n, IsProbabilityMeasure (R n)] {X S : ∀ n, 𝒳 n → ℝ}
    {ρ : ProbabilityMeasure ℝ} (hX : ∀ n, Measurable (X n)) (hS : ∀ n, Measurable (S n))
    (hlim : Tendsto (fun n => ((R n).map (X n)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hone : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => R n {x | δ ≤ |S n x - 1|}) atTop (𝓝 0)) :
    Tendsto (fun n => ((R n).map fun x => X n x / S n x).toProbabilityMeasure) atTop (𝓝 ρ) := by
  have hg : Continuous fun y : ℝ => (y, (1 : ℝ)) := by fun_prop
  have hf : Measurable fun p : ℝ × ℝ => p.1 / p.2 := measurable_fst.div measurable_snd
  have h1 : Tendsto (fun n => ((R n).map fun x => (X n x, (1 : ℝ))).toProbabilityMeasure) atTop
      (𝓝 (ρ.map fun y : ℝ => (y, (1 : ℝ)))) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hg).congr
      fun n => Subtype.ext ?_
    exact Measure.map_map hg.measurable (hX n)
  have h2 := tendsto_map_of_tendsto_dist (fun n => (hX n).prodMk measurable_const)
    (fun n => (hX n).prodMk (hS n)) h1 fun δ hδ => by
      refine (hone δ hδ).congr fun n => ?_
      congr 1
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
        dist_comm, Real.dist_eq]
  have h3 := tendsto_map_of_ae_continuousAt h2 hf (by
    rw [ProbabilityMeasure.toMeasure_map]
    have h4 : ∀ᵐ p ∂((ρ : Measure ℝ).map fun y : ℝ => (y, (1 : ℝ))), p.2 = 1 :=
      (ae_map_iff hg.measurable.aemeasurable (measurableSet_eq_fun measurable_snd
        measurable_const)).2 (ae_of_all _ fun y => rfl)
    filter_upwards [h4] with p hp
    exact continuousAt_fst.div continuousAt_snd (hp.trans_ne one_ne_zero))
  have h5 : (ρ.map fun y : ℝ => (y, (1 : ℝ))).map (fun p : ℝ × ℝ => p.1 / p.2) = ρ := by
    refine Subtype.ext ?_
    refine (Measure.map_map hf hg.measurable).trans ?_
    have h6 : ((fun p : ℝ × ℝ => p.1 / p.2) ∘ fun y : ℝ => (y, (1 : ℝ))) = id := by
      funext y
      simp
    rw [h6, Measure.map_id]
    rfl
  rw [h5] at h3
  refine h3.congr fun n => Subtype.ext ?_
  exact Measure.map_map hf ((hX n).prodMk (hS n))

 
theorem tendsto_measure_mean_exponentials {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => unitExponentials n {e | δ ≤ |(n : ℝ)⁻¹ * ∑ j, e j - 1|}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)⁻¹) / ENNReal.ofReal (δ ^ 2)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using ENNReal.Tendsto.div_const h2 (Or.inr (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 := lintegral_sq_centered (fun _ : Fin n => (n : ℝ)⁻¹)
  have h4 : ∑ _j : Fin n, ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h5 : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0]
  rw [h4, h5] at h3
  simp only [← Finset.mul_sum] at h3
  rw [← h3]
  refine (measure_mono fun e he => ?_).trans (meas_ge_le_lintegral_div (by fun_prop)
    (by positivity) ENNReal.ofReal_ne_top)
  change ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ j, e j - 1) ^ 2)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs ((n : ℝ)⁻¹ * ∑ j, e j - 1)]
  exact pow_le_pow_left₀ hδ.le he 2

 
theorem scaledAverage_eq_div {n : ℕ} (hn : 0 < n) {b : Fin n → ℝ} (h0 : ∑ j, b j = 0)
    (e : Fin n → ℝ) : scaledAverage b e = scaledSum b e / ((n : ℝ)⁻¹ * ∑ j, e j) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have h2 : scaledSum b e = (√n)⁻¹ * ∑ j, b j * e j := by
    have h3 : ∀ j, (√n)⁻¹ * b j * (e j - 1) = (√n)⁻¹ * (b j * e j) - (√n)⁻¹ * b j :=
      fun j => by ring
    simp only [scaledSum, h3]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  rw [h2, scaledAverage]
  rcases eq_or_ne (∑ j, e j) 0 with h4 | h4
  · rw [h4, div_zero, mul_zero, mul_zero, div_zero]
  · have h5 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
    generalize √(n : ℝ) = s at hs h5
    rw [← h5]
    field_simp



theorem tendsto_scaledAverage_of_lindeberg (hC : ∀ n j, |a n j| ≤ C) (h0 : ∀ n, ∑ j, a n j = 0)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, a n j ^ 2) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((unitExponentials n).map (scaledAverage (a n))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  have h1 := tendsto_map_div_of_tendsto_one (R := unitExponentials)
    (S := fun n e => (n : ℝ)⁻¹ * ∑ j, e j) (fun n => measurable_scaledSum (a n))
    (fun n => by fun_prop) (tendsto_scaled_sum_of_lindeberg hC hv)
    fun δ hδ => tendsto_measure_mean_exponentials hδ
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 2
  funext e
  exact (scaledAverage_eq_div hn (h0 n) e).symm

end Exponential

section Bootstrap

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ}





theorem ae_tendsto_bootstrap_of_lindeberg (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ((unitExponentials n).map fun e => (√n)⁻¹ * ∑ j, (e j - 1) *
        (f (samplePrefix n ω j) - empMean f n (samplePrefix n ω))).toProbabilityMeasure) atTop
          (𝓝 (gaussianReal 0 Var[f; P].toNNReal).toProbabilityMeasure) ∧
      Tendsto (fun n => ((bootstrapKernel hf n (samplePrefix n ω)).map fun y =>
        √n * (y - empMean f n (samplePrefix n ω))).toProbabilityMeasure) atTop
          (𝓝 (gaussianReal 0 Var[f; P].toNNReal).toProbabilityMeasure) := by
  have hB0 : 0 ≤ B := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hB x)
  filter_upwards [ae_tendsto_empirical_variance (P := P) hf hB] with ω hω
  have hC : ∀ (n : ℕ) (j : Fin n),
      |f (samplePrefix n ω j) - empMean f n (samplePrefix n ω)| ≤ B + B := fun n j =>
    (abs_sub _ _).trans (add_le_add (hB _) (abs_empMean_le hB0 hB n _))
  have hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, (f (samplePrefix n ω j) -
      empMean f n (samplePrefix n ω)) ^ 2) atTop (𝓝 ((Var[f; P].toNNReal : ℝ≥0) : ℝ)) := by
    rwa [Real.coe_toNNReal _ (variance_nonneg f P)]
  constructor
  · refine (tendsto_scaled_sum_of_lindeberg
      (a := fun n j => f (samplePrefix n ω j) - empMean f n (samplePrefix n ω)) hC hv).congr
        fun n => ?_
    congr 2
    funext e
    rw [scaledSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine (tendsto_scaledAverage_of_lindeberg
      (a := fun n j => f (samplePrefix n ω j) - empMean f n (samplePrefix n ω)) hC
        (fun n => sum_sub_empMean f _) hv).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Subtype.ext (empiricalErrorLaw_bootstrapKernel hf hn _).symm

end Bootstrap

end CovarianceLoss.GaussianInterval
