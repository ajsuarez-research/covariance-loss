import CovarianceLoss.GaussianInterval.DirichletCLT
import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.GaussianInterval.PartitionRoute
import CovarianceLoss.Interior.Projections
import CovarianceLoss.StationaryCovariance

















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet (gammaNormalizedLaw)
open scoped ENNReal NNReal Topology

universe v

variable {J : Type v} [Fintype J]

section Fixed

variable {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
include hα hs

 
theorem ae_sum_mul_weight_sub (β : J → ℝ) : ∀ᵐ w ∂gammaNormalizedLaw α,
    ∑ j, β j * (w j - α j / ∑ i, α i) =
      ∑ j, (β j - ∑ i, α i / (∑ k, α k) * β i) * w j := by
  filter_upwards [ae_sum_gammaNormalizedLaw hα hs] with w hw
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit hα in
theorem sum_centred_coefficient_mul (β : J → ℝ) :
    ∑ j, (β j - ∑ i, α i / (∑ k, α k) * β i) * α j = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm, div_mul_cancel₀ _ hs.ne', mul_comm]

 
theorem integral_sq_weight_sub (j : J) :
    MemLp (fun w : J → ℝ => w j - α j / ∑ i, α i) 2 (gammaNormalizedLaw α) ∧
      ∫ w, (w j - α j / ∑ i, α i) ^ 2 ∂gammaNormalizedLaw α =
        α j / (∑ i, α i) * (1 - α j / ∑ i, α i) / (∑ i, α i + 1) := by
  classical
  have hp := isProbabilityMeasure_gammaNormalizedLaw hα
  set s := ∑ i, α i with hsdef
  set β : J → ℝ := Pi.single j 1 with hβ
  have hβs (f : J → ℝ) : ∑ i, f i * β i = f j := by
    simp [hβ, Pi.single_apply]
  have h1 := lintegral_sq_dirichletSum hα hs (sum_centred_coefficient_mul hs β)
  have h2 : ∀ᵐ w ∂gammaNormalizedLaw α,
      w j - α j / s = ∑ i, (β i - ∑ k, α k / (∑ l, α l) * β k) * w i := by
    filter_upwards [ae_sum_mul_weight_sub hα hs β] with w hw
    rw [← hw]
    have h3 := hβs fun i => w i - α i / s
    simp only [mul_comm (β _)]
    exact h3.symm
  have h4 : ∑ i, (β i - ∑ k, α k / (∑ l, α l) * β k) ^ 2 * α i = α j * (1 - α j / s) := by
    rw [hβs fun k => α k / ∑ l, α l, ← hsdef]
    have h5 (i : J) : (β i - α j / s) ^ 2 * α i =
        (β i * α i) * β i - 2 * (α j / s) * (α i * β i) + (α j / s) ^ 2 * α i := by ring
    simp only [h5]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hβs fun i => β i * α i, hβs α, ← hsdef]
    have h6 : β j = 1 := by simp [hβ]
    rw [h6]
    field_simp
    ring
  have hs1 : 0 < s + 1 := by linarith
  have h7 : ∫⁻ w, ENNReal.ofReal ((w j - α j / s) ^ 2) ∂gammaNormalizedLaw α =
      ENNReal.ofReal (α j / s * (1 - α j / s) / (s + 1)) := by
    rw [lintegral_congr_ae (h2.mono fun w hw => by rw [hw]), h1, h4]
    congr 1
    rw [← hsdef]
    field_simp
  have hm : AEStronglyMeasurable (fun w : J → ℝ => w j - α j / s) (gammaNormalizedLaw α) :=
    ((measurable_pi_apply j).sub_const _).aestronglyMeasurable
  have hi : Integrable (fun w : J → ℝ => (w j - α j / s) ^ 2) (gammaNormalizedLaw α) := by
    refine ⟨hm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _), h7]
    exact ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, ?_⟩
  have hq1 : α j / s ≤ 1 := by
    rw [div_le_one₀ hs]
    exact Finset.single_le_sum (f := α) (fun i _ => hα i) (Finset.mem_univ j)
  have hq0 : 0 ≤ α j / s := div_nonneg (hα j) hs.le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hm.pow 2), h7,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hq0 (sub_nonneg.2 hq1)) hs1.le)]

 
theorem integral_abs_weight_sub_le (j : J) :
    ∫ w, |w j - α j / ∑ i, α i| ∂gammaNormalizedLaw α ≤ √((∑ i, α i + 1)⁻¹) := by
  have hp := isProbabilityMeasure_gammaNormalizedLaw hα
  obtain ⟨h1, h2⟩ := integral_sq_weight_sub hα hs j
  refine integral_abs_le_sqrt h1 (h2.le.trans ?_)
  have hq1 : α j / ∑ i, α i ≤ 1 := by
    rw [div_le_one₀ hs]
    exact Finset.single_le_sum (f := α) (fun i _ => hα i) (Finset.mem_univ j)
  have hq0 : 0 ≤ α j / ∑ i, α i := div_nonneg (hα j) hs.le
  rw [div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) ?_
  nlinarith

end Fixed

section Sequence

variable {α β : ℕ → J → ℝ} {s ρ : ℕ → ℝ} {p β₀ : J → ℝ} (hα : ∀ n j, 0 ≤ α n j)
  (hsum : ∀ n, ∑ j, α n j = s n) (hs : ∀ n, 0 < s n) (hs1 : Tendsto s atTop atTop)
include hα hsum hs hs1




theorem tendsto_integral_cexp_weights (hρ : Tendsto (fun n => ρ n ^ 2 / s n) atTop (𝓝 1))
    (hq : ∀ j, Tendsto (fun n => α n j / s n) atTop (𝓝 (p j)))
    (hβ : ∀ j, Tendsto (fun n => β n j) atTop (𝓝 (β₀ j))) :
    Tendsto (fun n => ∫ w, Complex.exp
        (((ρ n * ∑ j, β n j * (w j - α n j / s n) : ℝ) : ℂ) * Complex.I) ∂gammaNormalizedLaw (α n))
      atTop (𝓝 (Complex.exp
        (-(((∑ j, p j * (β₀ j - ∑ i, p i * β₀ i) ^ 2) / 2 : ℝ) : ℂ)))) := by
  have hp (j : J) : 0 ≤ p j :=
    ge_of_tendsto' (hq j) fun n => div_nonneg (hα n j) (hs n).le
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = ∑ j, p j * (β₀ j - ∑ i, p i * β₀ i) ^ 2 :=
    ⟨_, Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _))⟩
  have hb (j : J) : Tendsto (fun n => β n j - ∑ i, α n i / s n * β n i) atTop
      (𝓝 (β₀ j - ∑ i, p i * β₀ i)) :=
    (hβ j).sub (tendsto_finsetSum _ fun i _ => (hq i).mul (hβ i))
  obtain ⟨C, hC⟩ : ∃ C, ∀ n j, |β n j - ∑ i, α n i / s n * β n i| ≤ C := by
    have h1 (j : J) : ∃ C, ∀ n, |β n j - ∑ i, α n i / s n * β n i| ≤ C := by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hb j)).exists_norm_le
      exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
    choose C hC using h1
    exact ⟨∑ j, |C j|, fun n j => (hC j n).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))⟩
  have h0 (n : ℕ) : ∑ j, (β n j - ∑ i, α n i / s n * β n i) * α n j = 0 := by
    have h1 := sum_centred_coefficient_mul (α := α n) (by rw [hsum]; exact hs n) (β n)
    rwa [hsum] at h1
  have h2 := tendsto_wassersteinTwo_dirichletSumLaw (v := v) hα hsum hs hs1 hρ hC h0 (by
    rw [hv]
    refine tendsto_finsetSum _ fun j _ => ?_
    have h3 := ((hb j).pow 2).mul (hq j)
    rwa [mul_comm] at h3)
  have hP (n : ℕ) := isProbabilityMeasure_gammaNormalizedLaw (hα n)
  have hm (n : ℕ) : Measurable fun w : J → ℝ =>
      ρ n * ∑ j, (β n j - ∑ i, α n i / s n * β n i) * w j := by fun_prop
  have hD (n : ℕ) : IsProbabilityMeasure (dirichletSumLaw (ρ n)
      (fun j => β n j - ∑ i, α n i / s n * β n i) (α n)) := by
    rw [dirichletSumLaw]
    infer_instance
  have h4 : Tendsto (fun n => charFun (dirichletSumLaw (ρ n)
      (fun j => β n j - ∑ i, α n i / s n * β n i) (α n)) 1) atTop
        (𝓝 (charFun (gaussianReal 0 v) 1)) := by
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => Interior.enorm_charFun_sub_le _ _
  have h5 : charFun (gaussianReal 0 v) 1 = Complex.exp
      (-(((∑ j, p j * (β₀ j - ∑ i, p i * β₀ i) ^ 2) / 2 : ℝ) : ℂ)) := by
    rw [charFun_gaussianReal, ← hv]
    push_cast
    ring_nf
  rw [h5] at h4
  refine h4.congr fun n => ?_
  rw [charFun_apply_real, dirichletSumLaw, integral_map (hm n).aemeasurable (by fun_prop)]
  have h6 := ae_sum_mul_weight_sub (hα n) (by rw [hsum]; exact hs n) (β n)
  rw [hsum] at h6
  refine integral_congr_ae ?_
  filter_upwards [h6] with w hw
  rw [hw, Complex.ofReal_one, one_mul]



theorem tendsto_weights_multivariateGaussian [DecidableEq J]
    (hρ : Tendsto (fun n => ρ n ^ 2 / s n) atTop (𝓝 1))
    (hq : ∀ j, Tendsto (fun n => α n j / s n) atTop (𝓝 (p j))) :
    Tendsto (fun n =>
        have := isProbabilityMeasure_gammaNormalizedLaw (hα n)
        ((gammaNormalizedLaw (α n)).map fun w : J → ℝ =>
          (WithLp.toLp 2 fun j => ρ n * (w j - α n j / s n) :
            EuclideanSpace ℝ J)).toProbabilityMeasure) atTop
      (𝓝 (multivariateGaussian (0 : EuclideanSpace ℝ J)
        (CovarianceOrder.probabilityCovariance p)).toProbabilityMeasure) := by
  have hp (j : J) : 0 ≤ p j :=
    ge_of_tendsto' (hq j) fun n => div_nonneg (hα n j) (hs n).le
  have hp1 : ∑ j, p j = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hq j)
      (tendsto_const_nhds.congr fun n => ?_)
    rw [← Finset.sum_div, hsum, div_self (hs n).ne']
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 := tendsto_integral_cexp_weights hα hsum hs hs1 (β := fun _ => t) (β₀ := t) hρ hq
    fun j => tendsto_const_nhds
  have h2 := CovarianceOrder.probabilityCovariance_quadratic p t hp1
  rw [star_trivial] at h2
  rw [Measure.coe_toProbabilityMeasure, charFun_multivariateGaussian
    (CovarianceOrder.probabilityCovariance_posSemidef hp hp1), h2, inner_zero_right]
  simp only [Measure.coe_toProbabilityMeasure]
  have h3 (n : ℕ) : Measurable fun w : J → ℝ =>
      (WithLp.toLp 2 fun j => ρ n * (w j - α n j / s n) : EuclideanSpace ℝ J) := by fun_prop
  convert h1 using 2 with n
  · rw [charFun_apply, integral_map (h3 n).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    congr 3
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  · congr 1
    push_cast
    rw [zero_mul, zero_sub]



theorem tendsto_integral_abs_weight_sub {r : ℕ → ℝ} {v C : ℝ} (hr : ∀ᶠ n in atTop, |r n| ≤ C)
    (j : J)
    (hv : Tendsto (fun n => r n * (α n j / s n)) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ w, |r n * w j - v| ∂gammaNormalizedLaw (α n)) atTop (𝓝 0) := by
  have hP (n : ℕ) := isProbabilityMeasure_gammaNormalizedLaw (hα n)
  have h1 : Tendsto (fun n => C * √((s n + 1)⁻¹) + |r n * (α n j / s n) - v|) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (s n + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ hs1)
    have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).const_mul C
    have h4 := (hv.sub_const v).abs
    rw [Real.sqrt_zero, mul_zero] at h3
    rw [sub_self, abs_zero] at h4
    simpa using h3.add h4
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_ h1
  filter_upwards [hr] with n hn
  have hsn : 0 < ∑ i, α n i := by
    rw [hsum]
    exact hs n
  have h5 := (integral_sq_weight_sub (hα n) hsn j).1
  have h6 := integral_abs_weight_sub_le (hα n) hsn j
  rw [hsum] at h5 h6
  have h7 : Integrable (fun w : J → ℝ => |w j - α n j / s n|) (gammaNormalizedLaw (α n)) :=
    (h5.integrable one_le_two).abs
  calc ∫ w, |r n * w j - v| ∂gammaNormalizedLaw (α n)
      ≤ ∫ w, (|r n| * |w j - α n j / s n| + |r n * (α n j / s n) - v|)
          ∂gammaNormalizedLaw (α n) := by
        refine integral_mono ?_ ((h7.const_mul _).add (integrable_const _)) fun w => ?_
        · have h8 := (((h5.integrable one_le_two).const_mul (r n)).add
            (integrable_const (r n * (α n j / s n) - v))).abs
          refine h8.congr (ae_of_all _ fun w => ?_)
          simp only [Pi.add_apply]
          congr 1
          ring
        · have h9 : r n * w j - v = r n * (w j - α n j / s n) + (r n * (α n j / s n) - v) := by ring
          beta_reduce
          rw [h9, ← abs_mul]
          exact abs_add_le _ _
    _ = |r n| * ∫ w, |w j - α n j / s n| ∂gammaNormalizedLaw (α n) + |r n * (α n j / s n) - v| := by
        rw [integral_add (h7.const_mul _) (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
    _ ≤ C * √((s n + 1)⁻¹) + |r n * (α n j / s n) - v| := by
        refine add_le_add_left ?_ _
        exact mul_le_mul hn h6 (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hn)

end Sequence

end CovarianceLoss.CellStreams
