import CovarianceLoss.HilbertCoupling
import CovarianceLoss.GaussianInterval.CallHarmonic
import CovarianceLoss.GaussianInterval.MomentConvergence
import CovarianceLoss.NormalCompletion.RowLimit












namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicPath
open scoped ENNReal NNReal Topology

section OnePath

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ} {Θ : Ω → ℝ}

 
theorem integral_max_sum_stepVariance_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (K : ℕ) :
    ∫ ω, max (∑ k ∈ range K, stepVariance μ ℱ X c n k ω - 1) 0 ∂μ ≤
      max (w - c ^ 2 - 1) 0 + 5 * B ^ 2 / √s := by
  refine le_trans ?_ (h.sum_integral_stepExcess_le hs hn 1 K)
  rw [← integral_finsetSum _ fun k _ => h.integrable_stepExcess 1 n k]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _)
    (integrable_finsetSum _ fun k _ => h.integrable_stepExcess 1 n k) ?_
  filter_upwards [ae_all_iff.2 fun k => h.stepVariance_le_gain_add 1 n k] with ω hω
  have h1 : ∑ k ∈ range K, stepVariance μ ℱ X c n k ω ≤ ∑ k ∈ range K, stepGain s 1 n k +
      ∑ k ∈ range K, stepExcess X Y s B c w 1 n k ω := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => hω k
  have h2 := sum_stepGain_le hs zero_le_one hn K
  exact max_le (by linarith) (sum_nonneg fun k _ => stepExcess_nonneg h.bound_nonneg 1 n k ω)

 
theorem integral_stepVariance_le (h : HarmonicPath μ ℱ X Y D s B c w) (n k : ℕ) :
    ∫ ω, stepVariance μ ℱ X c n k ω ∂μ ≤ n * B ^ 2 * ((s + k + 1) ^ 2)⁻¹ := by
  have h1 : ∀ᵐ ω ∂μ, stepVariance μ ℱ X c n k ω ≤ n * B ^ 2 * ((s + k + 1) ^ 2)⁻¹ := by
    filter_upwards [h.stepVariance_ae_eq n k, h.square_bound k, h.loss_nonneg k] with ω h2 h3 h4
    rw [h2, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) (by positivity)
    linarith [sq_nonneg (X k ω)]
  refine (integral_mono_ae integrable_condExp (integrable_const _) h1).trans (le_of_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

 
theorem integral_remainder_sq_eq (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (n K : ℕ) :
    ∫ ω, (√n * (Θ ω - X K ω)) ^ 2 ∂μ =
      ∫ ω, (√n * (Θ ω - c)) ^ 2 ∂μ - ∫ ω, (√n * (X K ω - c)) ^ 2 ∂μ := by
  have hV : MemLp (fun ω => Θ ω - c) 2 μ := (h.memLp_terminal hΘ 2).sub (memLp_const c)
  have h1 : (fun ω => X K ω - c) =ᵐ[μ] μ[fun ω => Θ ω - c | ℱ K] := by
    refine h.meanMartingale.eq_condExp_limit (C := 2 * B) (fun k => ?_) ?_ K
    · filter_upwards [h.mean_bound k] with ω hω
      rw [Real.norm_eq_abs]
      linarith [abs_sub (X k ω) c, h.abs_center_le]
    · filter_upwards [hΘ] with ω hω
      exact hω.sub_const c
  have h3 : ∀ Z : Ω → ℝ, ∫ ω, (√n * Z ω) ^ 2 ∂μ = n * ∫ ω, Z ω ^ 2 ∂μ := fun Z => by
    simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul]
  have h4 := CovarianceLoss.HilbertCoupling.orthogonality_cost (ℱ.le K) hV h1 (0 : ℝ)
  simp only [sub_zero, sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs] at h4
  rw [h3, h3, h3, h4]
  ring

 
theorem integral_remainder_sq_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ) :
    ∫ ω, (√n * (Θ ω - X K ω)) ^ 2 ∂μ ≤ n * B ^ 2 / (s + K) := by
  have hsK : 0 < s + K := by positivity
  rw [integral_remainder_sq_eq h hΘ, sub_le_iff_le_add]
  refine le_of_tendsto (h.tendsto_integral_sq hΘ n) ?_
  filter_upwards [eventually_ge_atTop K] with M hM
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [← h.sum_integral_stepVariance hs hn, ← h.sum_integral_stepVariance hs hn, sum_range_add,
    add_comm]
  refine add_le_add ?_ le_rfl
  have h1 : ∑ i ∈ range j, ∫ ω, stepVariance μ ℱ X c n (K + i) ω ∂μ ≤
      ∑ i ∈ range j, n * B ^ 2 * ((s + K + i + 1) ^ 2)⁻¹ := sum_le_sum fun i _ => by
    refine (integral_stepVariance_le h n (K + i)).trans (le_of_eq ?_)
    push_cast
    ring_nf
  refine h1.trans ?_
  rw [← mul_sum, div_eq_mul_inv]
  have h2 : 0 ≤ (s + K + j)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_left ((sum_inv_sq_le hsK j).trans (by linarith)) (by positivity)

 
theorem integral_remainder_sq_le_div (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s)
    (hn0 : 0 < n) : ∫ ω, (√n * (Θ ω - X (n ^ 2) ω)) ^ 2 ∂μ ≤ B ^ 2 / n := by
  have h1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine (integral_remainder_sq_le h hs hΘ hn (n ^ 2)).trans ?_
  rw [div_le_div_iff₀ (by positivity) h1]
  push_cast
  nlinarith [mul_nonneg (sq_nonneg B) hs.le]

end OnePath

section Paths

variable {Ω : ℕ → Type*} {m₀ : ∀ j, MeasurableSpace (Ω j)} {μ : ∀ j, Measure (Ω j)}
  [∀ j, IsProbabilityMeasure (μ j)] {ℱ : ∀ j, Filtration ℕ (m₀ j)} {X Y D : ∀ j, ℕ → Ω j → ℝ}
  {s c w : ℕ → ℝ} {B : ℝ} {Θ : ∀ j, Ω j → ℝ} {n : ℕ → ℕ}



theorem mem_completable_of_tendsto_path
    (h : ∀ j, HarmonicPath (μ j) (ℱ j) (X j) (Y j) (D j) (s j) B (c j) (w j)) (hs : ∀ j, 0 < s j)
    (hΘ : ∀ j, ∀ᵐ ω ∂μ j, Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω)))
    (hΘm : ∀ j, Measurable (Θ j)) (hn : ∀ j, (n j : ℝ) ≤ s j) (hn' : Tendsto n atTop atTop)
    (hceil : Tendsto (fun j => max (w j - c j ^ 2 - 1) 0) atTop (𝓝 0)) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (fun j => ((μ j).map fun ω =>
      √(n j) * (Θ j ω - c j)).toProbabilityMeasure) atTop (𝓝 ν)) : ν ∈ completable := by
  have hB : 0 ≤ B := (h 0).bound_nonneg
  have hinf : Tendsto s atTop atTop :=
    tendsto_atTop_mono hn (tendsto_natCast_atTop_atTop.comp hn')
  have hsq : Tendsto (fun j => √(s j)) atTop atTop := Real.tendsto_sqrt_atTop.comp hinf
  have hXm (j k : ℕ) : Measurable (X j k) := (((h j).mean_adapted k).mono ((ℱ j).le k)).measurable
  refine mem_completable_of_tendsto_row (M := B ^ 2)
    (fun j => (h j).martingaleRow hB (hs j) (hn j) (n j ^ 2)) (fun j => by positivity)
    (hsq.const_div_atTop _) (fun j => (h j).sum_stepVariance_le (hs j) (hn j) _)
    (fun ε hε => ?_) ?_
  · have h1 : Tendsto (fun j => ENNReal.ofReal
        ((max (w j - c j ^ 2 - 1) 0 + 5 * B ^ 2 / √(s j)) / ε)) atTop (𝓝 0) := by
      have h2 := (hceil.add (hsq.const_div_atTop (5 * B ^ 2))).div_const ε
      simpa using ENNReal.tendsto_ofReal h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun j => ?_
    have h2 : Integrable (fun ω => max (∑ k ∈ range (n j ^ 2),
        stepVariance (μ j) (ℱ j) (X j) (c j) (n j) k ω - 1) 0) (μ j) :=
      ((integrable_finsetSum _ fun k _ => integrable_condExp).sub (integrable_const 1)).pos_part
    have h3 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => le_max_right (∑ k ∈ range (n j ^ 2),
        stepVariance (μ j) (ℱ j) (X j) (c j) (n j) k ω - 1) 0) h2 ε
    have h4 := integral_max_sum_stepVariance_le (h j) (hs j) (hn j) (n j ^ 2)
    calc μ j {ω | 1 + ε ≤ ∑ k ∈ range (n j ^ 2), stepVariance (μ j) (ℱ j) (X j) (c j) (n j) k ω}
        ≤ μ j {ω | ε ≤ max (∑ k ∈ range (n j ^ 2),
            stepVariance (μ j) (ℱ j) (X j) (c j) (n j) k ω - 1) 0} := by
          refine measure_mono fun ω hω => ?_
          have h5 : 1 + ε ≤ ∑ k ∈ range (n j ^ 2),
            stepVariance (μ j) (ℱ j) (X j) (c j) (n j) k ω := hω
          change ε ≤ max _ _
          refine le_max_of_le_left ?_
          linarith
      _ = ENNReal.ofReal ((μ j).real {ω | ε ≤ max (∑ k ∈ range (n j ^ 2),
            stepVariance (μ j) (ℱ j) (X j) (c j) (n j) k ω - 1) 0}) := by rw [ofReal_measureReal]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hε).2 (by linarith))
  · refine tendsto_map_of_lintegral_abs_sub (fun j => ((hXm j _).sub_const _).const_mul _)
      (fun j => ((hΘm j).sub_const _).const_mul _) hν ?_
    have h1 : Tendsto (fun j => ENNReal.ofReal √(B ^ 2 / √(s j))) atTop (𝓝 0) := by
      have h2 := (Real.continuous_sqrt.tendsto 0).comp (hsq.const_div_atTop (B ^ 2))
      simpa using ENNReal.tendsto_ofReal h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun j => ?_
    have hZ : MemLp (fun ω => √(n j) * (Θ j ω - X j (n j ^ 2) ω)) 2 (μ j) :=
      (((h j).memLp_terminal (hΘ j) 2).sub ((h j).memLp_mean _ 2)).const_mul _
    have h2 : ∫ ω, (√(n j) * (Θ j ω - X j (n j ^ 2) ω)) ^ 2 ∂μ j ≤ B ^ 2 / √(s j) := by
      refine (integral_remainder_sq_le (h j) (hs j) (hΘ j) (hn j) (n j ^ 2)).trans ?_
      have h3 : 0 < √(s j) := Real.sqrt_pos.2 (hs j)
      rw [div_le_div_iff₀ (by have := hs j; positivity) h3]
      push_cast
      have h4 : (n j : ℝ) * √(s j) ≤ s j + (n j : ℝ) ^ 2 := by
        nlinarith [Real.sq_sqrt (hs j).le, sq_nonneg ((n j : ℝ) - √(s j)),
          sq_nonneg ((n j : ℝ) + √(s j))]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg B)]
    have h3 : ∀ ω, |√(n j) * (X j (n j ^ 2) ω - c j) - √(n j) * (Θ j ω - c j)| =
        |√(n j) * (Θ j ω - X j (n j ^ 2) ω)| := fun ω => by
      rw [← abs_neg]
      congr 1
      ring
    simp only [h3]
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ.integrable (by norm_num)).abs
      (ae_of_all _ fun ω => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_le_sqrt hZ h2)

end Paths

end CovarianceLoss.NormalCompletion
