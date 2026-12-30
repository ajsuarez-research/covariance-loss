import CovarianceLoss.GaussianInterval.CrimaldiCid
import CovarianceLoss.PredictiveCentering.IncrementLimit















namespace CovarianceLoss.PredictiveCentering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}

section Average



theorem exists_eLpNorm_average_error_le (hYa : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (Y j))
    (hY : UniformIntegrable Y 1 μ) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, ∀ n : ℕ, 0 < n →
      eLpNorm (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, (Y j ω - (μ[Y j | 𝒢 j]) ω)) 1 μ ≤
        ENNReal.ofReal (B * (√(n : ℝ))⁻¹ + 2 * ε) := by
  obtain ⟨C, hC⟩ := hY.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε)
  have hYi (j : ℕ) : Integrable (Y j) μ := memLp_one_iff_integrable.1 (hY.memLp one_ne_zero j)
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Ω → ℝ, H = fun j => {x | C ≤ ‖Y j x‖₊}.indicator (Y j) := ⟨_, rfl⟩
  have hHe (j : ℕ) : eLpNorm (H j) 1 μ ≤ ENNReal.ofReal ε := by
    rw [hH]
    exact hC j
  have hHm (j : ℕ) : StronglyMeasurable[𝒢 (j + 1)] (H j) := by
    rw [hH]
    exact (hYa j).indicator ((measurable_nnNorm.comp (hYa j).measurable) measurableSet_Ici)
  have hHi (j : ℕ) : Integrable (H j) μ :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      ((hHe j).trans_lt ENNReal.ofReal_lt_top))
  have hB (j : ℕ) (ω : Ω) : ‖(Y j - H j) ω‖ ≤ C := by
    have h0 : H j ω = {x | C ≤ ‖Y j x‖₊}.indicator (Y j) ω := by rw [hH]
    rw [Pi.sub_apply, h0]
    by_cases hω : ω ∈ {x | C ≤ ‖Y j x‖₊}
    · rw [Set.indicator_of_mem hω, sub_self, norm_zero]
      exact C.2
    · rw [Set.indicator_of_notMem hω, sub_zero]
      have h1 : ¬C ≤ ‖Y j ω‖₊ := hω
      exact_mod_cast (not_le.1 h1).le
  have hG2 (j : ℕ) : MemLp (Y j - H j) 2 μ :=
    MemLp.of_bound ((hYi j).sub (hHi j)).aestronglyMeasurable C (ae_of_all _ (hB j))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Ω → ℝ, ψ = fun j => Y j - H j - μ[Y j - H j | 𝒢 j] := ⟨_, rfl⟩
  have hψm (j : ℕ) : StronglyMeasurable[𝒢 (j + 1)] (ψ j) := by
    rw [hψ]
    exact ((hYa j).sub (hHm j)).sub (stronglyMeasurable_condExp.mono (𝒢.mono j.le_succ))
  have hψ2 (j : ℕ) : MemLp (ψ j) 2 μ := by
    rw [hψ]
    exact (hG2 j).sub ((hG2 j).condExp one_le_two)
  have hψc (j : ℕ) : μ[ψ j | 𝒢 j] =ᵐ[μ] 0 := by
    have h1 := condExp_sub ((hYi j).sub (hHi j)) (integrable_condExp (m := 𝒢 j)
      (f := Y j - H j) (μ := μ)) (𝒢 j)
    rw [condExp_of_stronglyMeasurable (𝒢.le j) stronglyMeasurable_condExp integrable_condExp,
      sub_self] at h1
    rw [hψ]
    exact h1
  have hψb (j : ℕ) : ∫ ω, ψ j ω ^ 2 ∂μ ≤ (2 * C) ^ 2 := by
    have h1 : ∀ᵐ ω ∂μ, ψ j ω ^ 2 ≤ (2 * C) ^ 2 := by
      filter_upwards [ae_norm_condExp_le_of_bound (𝒢.le j)
        ((hYi j).sub (hHi j)).aestronglyMeasurable (ae_of_all _ (hB j))] with ω hω
      have h2 : ‖ψ j ω‖ ≤ 2 * C := by
        rw [hψ, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hB j ω) hω)
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h2 := integral_mono_ae (hψ2 j).integrable_sq (integrable_const _) h1
    rwa [integral_const, probReal_univ, one_smul] at h2
  have hS2 (n : ℕ) : MemLp (fun ω => ∑ j ∈ range n, ψ j ω) 2 μ := memLp_finsetSum _ fun j _ => hψ2 j
  have hS (n : ℕ) : eLpNorm (fun ω => ∑ j ∈ range n, ψ j ω) 1 μ ≤
      ENNReal.ofReal (2 * C * √(n : ℝ)) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    rw [← ENNReal.ofReal_toReal (hS2 n).eLpNorm_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
    rw [← HilbertCoupling.integral_sq_eq (hS2 n)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [integral_sq_sum hψm hψ2 hψc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine (sum_le_sum fun j _ => hψb j).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  refine ⟨2 * C, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h1 : (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, (Y j ω - (μ[Y j | 𝒢 j]) ω)) =ᵐ[μ]
      (n : ℝ)⁻¹ • ((fun ω => ∑ j ∈ range n, ψ j ω) + ∑ j ∈ range n, (H j - μ[H j | 𝒢 j])) := by
    have h2 : ∀ᵐ ω ∂μ, ∀ j, Y j ω - (μ[Y j | 𝒢 j]) ω =
        ψ j ω + (H j - μ[H j | 𝒢 j]) ω := by
      refine ae_all_iff.2 fun j => ?_
      have h3 := condExp_add (m := 𝒢 j) ((hYi j).sub (hHi j)) (hHi j)
      rw [sub_add_cancel] at h3
      filter_upwards [h3] with ω h4
      rw [h4, hψ]
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    filter_upwards [h2] with ω hω
    rw [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, ← sum_add_distrib, smul_eq_mul]
    exact congrArg _ (sum_congr rfl fun j _ => hω j)
  have h2 : eLpNorm (∑ j ∈ range n, (H j - μ[H j | 𝒢 j])) 1 μ ≤ ENNReal.ofReal (n * (2 * ε)) := by
    refine (eLpNorm_sum_le le_rfl).trans ((sum_le_sum fun j _ =>
      (eLpNorm_sub_le le_rfl).trans (add_le_add (hHe j)
        ((eLpNorm_condExp_le_eLpNorm (H j) le_rfl).trans (hHe j)))).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_add hε.le hε.le, ← two_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [eLpNorm_congr_ae h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.2 hn0.le)]
  refine (mul_le_mul_right ((eLpNorm_add_le le_rfl).trans (add_le_add (hS n) h2)) _).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le)]
  congr 1
  have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  field_simp
  linear_combination (C : ℝ) * h3



theorem tendsto_eLpNorm_average_error (hYa : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (Y j))
    (hY : UniformIntegrable Y 1 μ) : Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, (Y j ω - (μ[Y j | 𝒢 j]) ω)) 1 μ) atTop
        (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have h0 : min η 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : 0 < (min η 1).toReal := ENNReal.toReal_pos (lt_min hη one_pos).ne' h0
  obtain ⟨B, hB⟩ := exists_eLpNorm_average_error_le hYa hY (ε := (min η 1).toReal / 4)
    (by positivity)
  have h2 : Tendsto (fun n : ℕ => B * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul B
  filter_upwards [h2.eventually (ge_mem_nhds (half_pos h1)), eventually_gt_atTop 0] with n h3 hn
  refine (hB n hn).trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans
    ((ENNReal.ofReal_toReal h0).le.trans (min_le_left _ _)))

 
theorem tendstoInMeasure_average_error (hYa : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (Y j))
    (hY : UniformIntegrable Y 1 μ) : TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n, (Y j ω - (μ[Y j | 𝒢 j]) ω)) atTop fun _ => 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    ((tendsto_eLpNorm_average_error hYa hY).congr fun n => congrArg (eLpNorm · 1 μ) ?_)
  funext ω
  exact (sub_zero _).symm

end Average

section Squares




theorem tendsto_average_sq_sub {y z : ℕ → ℝ} {v w : ℝ} {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (hz : Tendsto z atTop (𝓝 v))
    (h1 : Tendsto (fun i => (ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), y j) atTop (𝓝 v))
    (h2 : Tendsto (fun i => (ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), y j ^ 2) atTop (𝓝 w)) :
    Tendsto (fun i => (ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), (y j - z j) ^ 2) atTop
      (𝓝 (w - v ^ 2)) := by
  have hz0 : Tendsto (fun j => z j - v) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.2 hz
  have h3 : Tendsto (fun i => (ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), (z j - v)) atTop (𝓝 0) :=
    hz0.cesaro.comp hns
  have h4 : Tendsto (fun i => (ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), (z j - v) ^ 2) atTop (𝓝 0) := by
    have h5 := hz0.pow 2
    rw [zero_pow two_ne_zero] at h5
    exact h5.cesaro.comp hns
  have h5 : Tendsto (fun i => (ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), y j * (z j - v)) atTop
      (𝓝 0) := by
    have h6 := h2.mul h4
    rw [mul_zero] at h6
    have h7 : Tendsto (fun i => ((ns i : ℝ)⁻¹ * ∑ j ∈ range (ns i), y j * (z j - v)) ^ 2) atTop
        (𝓝 0) := by
      refine squeeze_zero (fun i => sq_nonneg _) (fun i => ?_) h6
      rw [mul_pow, mul_mul_mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
    have h8 := (Real.continuous_sqrt.tendsto _).comp h7
    rw [Real.sqrt_zero] at h8
    refine tendsto_zero_iff_abs_tendsto_zero _ |>.2 (h8.congr fun i => ?_)
    rw [Function.comp_apply, Function.comp_apply, Real.sqrt_sq_eq_abs]
  have h6 := ((((h2.sub (h1.const_mul (2 * v))).add_const (v ^ 2)).sub (h5.const_mul 2)).add
    (h3.const_mul (2 * v))).add h4
  have h7 : w - 2 * v * v + v ^ 2 - 2 * 0 + 2 * v * 0 + 0 = w - v ^ 2 := by ring
  rw [h7] at h6
  refine h6.congr' ?_
  filter_upwards [hns.eventually (eventually_gt_atTop 0)] with i hi
  have hi0 : ((ns i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
  have h8 : ∑ j ∈ range (ns i), (y j - z j) ^ 2 = ∑ j ∈ range (ns i), y j ^ 2 -
      2 * v * ∑ j ∈ range (ns i), y j + ns i * v ^ 2 -
        2 * ∑ j ∈ range (ns i), y j * (z j - v) + 2 * v * ∑ j ∈ range (ns i), (z j - v) +
          ∑ j ∈ range (ns i), (z j - v) ^ 2 := by
    have h9 : (ns i : ℝ) * v ^ 2 = ∑ _j ∈ range (ns i), v ^ 2 := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [h9, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h8]
  field_simp

variable {V W : Ω → ℝ}




theorem tendstoInMeasure_average_sq_error (h : IsAdaptedCid μ 𝒢 Y)
    (h' : IsAdaptedCid μ 𝒢 fun n ω => Y n ω ^ 2) (h2 : MemLp (Y 0) 2 μ)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => Y n ω ^ 2 | 𝒢 n]) ω) atTop (𝓝 (W ω))) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, (Y j ω - (μ[Y j | 𝒢 j]) ω) ^ 2)
      atTop fun ω => W ω - V ω ^ 2 := by
  have hu : UniformIntegrable Y 1 μ := MemLp.uniformIntegrable_of_identDistrib le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 (h2.integrable one_le_two)) h.identDistrib
  have hu' : UniformIntegrable (fun n ω => Y n ω ^ 2) 1 μ :=
    MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 h2.integrable_sq) h'.identDistrib
  have h1 := tendstoInMeasure_average_error h.adapted hu
  have h3 := tendstoInMeasure_average_error h'.adapted hu'
  have hZm (j : ℕ) : Measurable (μ[Y j | 𝒢 j]) :=
    (stronglyMeasurable_condExp.mono (𝒢.le j)).measurable
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n => ((Finset.measurable_fun_sum _ fun j _ =>
    ((h.measurable j).sub (hZm j)).pow_const 2).const_mul _).aestronglyMeasurable).2
      fun ns hns => ?_
  obtain ⟨ks, hks, h4⟩ := (h1.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h5⟩ :=
    (h3.comp (hns.tendsto_atTop.comp hks.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun i => ks (ms i), hks.comp hms, ?_⟩
  have hN : Tendsto (fun i => ns (ks (ms i))) atTop atTop :=
    hns.tendsto_atTop.comp (hks.tendsto_atTop.comp hms.tendsto_atTop)
  filter_upwards [h4, h5, hV, hW] with ω h4 h5 h6 h7
  have hadd {y z : ℕ → ℝ} {v : ℝ} (hz : Tendsto z atTop (𝓝 v)) (hyz : Tendsto (fun i =>
      ((ns (ks (ms i)) : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (ns (ks (ms i))), (y j - z j)) atTop (𝓝 0)) :
      Tendsto (fun i => ((ns (ks (ms i)) : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (ns (ks (ms i))), y j) atTop
        (𝓝 v) := by
    have h8 := hyz.add (hz.cesaro.comp hN)
    rw [zero_add] at h8
    refine h8.congr fun i => ?_
    rw [Function.comp_apply, ← mul_add, ← sum_add_distrib]
    simp only [sub_add_cancel]
  exact tendsto_average_sq_sub hN h6 (hadd h6 (h4.comp hms.tendsto_atTop)) (hadd h7 h5)

end Squares

end CovarianceLoss.PredictiveCentering
