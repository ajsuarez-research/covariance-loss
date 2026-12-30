import CovarianceLoss.GaussianInterval.ClockBlocks
import CovarianceLoss.GaussianInterval.CubicRows
import CovarianceLoss.GaussianInterval.FunctionalLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

section Gaussian

 
theorem integral_cexp_affine (x c : ℝ) (v : ℝ≥0) :
    ∫ y, Complex.exp ((x + c * y : ℝ) * Complex.I) ∂(gaussianReal 0 v) =
      Complex.exp ((x : ℂ) * Complex.I) * (Real.exp (-(c ^ 2 * v / 2)) : ℂ) := by
  have h1 := charFun_gaussianReal (μ := 0) (v := v) c
  rw [charFun_apply_real] at h1
  have h2 (y : ℝ) : Complex.exp ((x + c * y : ℝ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (c * y * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h2]
  rw [integral_const_mul, h1, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

 
theorem integral_cexp_pi {N : ℕ} (θ x r : Fin N → ℝ) (v : ℝ≥0) :
    ∫ g, Complex.exp ((∑ j, θ j * (x j + r j * g j) : ℝ) * Complex.I)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 v) =
      Complex.exp ((∑ j, θ j * x j : ℝ) * Complex.I) *
        (Real.exp (-((∑ j, θ j ^ 2 * (r j ^ 2 * v)) / 2)) : ℂ) := by
  have h1 (g : Fin N → ℝ) : Complex.exp ((∑ j, θ j * (x j + r j * g j) : ℝ) * Complex.I) =
      ∏ j, Complex.exp ((θ j * x j + θ j * r j * g j : ℝ) * Complex.I) := by
    rw [← Complex.exp_sum, ← sum_mul]
    congr 2
    push_cast
    exact sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [integral_fintype_prod_eq_prod fun j y =>
    Complex.exp ((θ j * x j + θ j * r j * y : ℝ) * Complex.I)]
  simp only [integral_cexp_affine]
  rw [prod_mul_distrib, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  · push_cast
    rfl
  · congr 2
    rw [sum_neg_distrib, sum_div]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)

theorem continuous_cexp_combination {N : ℕ} (θ : Fin N → ℝ) :
    Continuous fun z : Fin N → ℝ => Complex.exp ((∑ j, θ j * z j : ℝ) * Complex.I) := by
  fun_prop

end Gaussian

section Increments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

 
def gridIncrement (B : ℝ≥0 → Ω → ℝ) (η : ℝ≥0) (N : ℕ) (ω : Ω) (j : Fin N) : ℝ :=
  B ((j + 1 : ℕ) * η) ω - B ((j : ℕ) * η) ω

theorem IsNormalizedBrownian.measurable_gridIncrement (hB : IsNormalizedBrownian B P) (η : ℝ≥0)
    (N : ℕ) : Measurable (gridIncrement B η N) :=
  Measurable.of_eval fun _ => (hB.measurable _).sub (hB.measurable _)

 
theorem IsNormalizedBrownian.map_gridIncrement (hB : IsNormalizedBrownian B P) (η : ℝ≥0) (N : ℕ) :
    P.map (gridIncrement B η N) = Measure.pi fun _ => gaussianReal 0 η := by
  have := hB.isProbabilityMeasure
  have h1 := hB.isPreBrownian.hasIndepIncrements N (fun i => (i : ℕ) * η) fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hm (j : Fin N) : Measurable fun ω => B (((j.succ : Fin (N + 1)) : ℕ) * η) ω -
      B (((j.castSucc : Fin (N + 1)) : ℕ) * η) ω := (hB.measurable _).sub (hB.measurable _)
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun j => (hm j).aemeasurable).1 h1
  refine h2.trans (congrArg Measure.pi (funext fun j => ?_))
  have h3 := (hB.isPreBrownian.hasLaw_sub (((j.succ : Fin (N + 1)) : ℕ) * η)
    (((j.castSucc : Fin (N + 1)) : ℕ) * η)).map_eq
  refine h3.trans (congrArg _ ?_)
  refine NNReal.eq ?_
  rw [coe_nnDist, Real.dist_eq]
  change |((((j : ℕ) + 1 : ℕ) : ℝ≥0) : ℝ) * (η : ℝ) - (((j : ℕ) : ℝ≥0) : ℝ) * (η : ℝ)| = η
  rw [NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left,
    NNReal.abs_eq]

theorem IsNormalizedBrownian.integral_cexp_gridIncrement (hB : IsNormalizedBrownian B P) (η : ℝ≥0)
    {N : ℕ} (θ : Fin N → ℝ) :
    ∫ ω, Complex.exp ((∑ j, θ j * gridIncrement B η N ω j : ℝ) * Complex.I) ∂P =
      (Real.exp (-((∑ j, θ j ^ 2 * (η : ℝ)) / 2)) : ℂ) := by
  have h1 := integral_map (hB.measurable_gridIncrement η N).aemeasurable (μ := P)
    (f := fun z : Fin N → ℝ => Complex.exp ((∑ j, θ j * z j : ℝ) * Complex.I))
    (continuous_cexp_combination θ).aestronglyMeasurable
  have h2 := integral_cexp_pi θ 0 1 η
  simp only [Pi.zero_apply, Pi.one_apply, zero_add, one_mul, one_pow, mul_zero, sum_const_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h2
  rw [← h1, hB.map_gridIncrement, h2]

end Increments

section Row

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {D v : ℕ → Ω → ℝ} {η δ T : ℝ} {K N : ℕ}

 
def clock (v : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, v i ω

theorem clock_succ (v : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : clock v (k + 1) ω = clock v k ω + v k ω :=
  sum_range_succ _ _

theorem clock_zero (v : ℕ → Ω → ℝ) (ω : Ω) : clock v 0 ω = 0 :=
  sum_range_zero _

theorem monotone_clock {ω : Ω} (h : ∀ k, 0 ≤ v k ω) : Monotone fun k => clock v k ω :=
  monotone_nat_of_le_succ fun k => by
    rw [clock_succ]
    exact le_add_of_nonneg_right (h k)

theorem clock_nonneg {ω : Ω} (h : ∀ k, 0 ≤ v k ω) (k : ℕ) : 0 ≤ clock v k ω :=
  sum_nonneg fun i _ => h i

 
noncomputable def blockSum (η : ℝ) (v f : ℕ → Ω → ℝ) (j k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, inBlock η j (clock v (i + 1) ω) * f i ω

namespace DifferenceRow

theorem stronglyMeasurable_clock (h : DifferenceRow μ ℱ 1 D v) (k : ℕ) :
    StronglyMeasurable[ℱ k] (clock v (k + 1)) :=
  h.stronglyMeasurable_sum_variance k

theorem measurable_clock (h : DifferenceRow μ ℱ 1 D v) (k : ℕ) : Measurable (clock v k) :=
  Finset.measurable_fun_sum _ fun j _ => h.measurable_variance j

theorem stronglyMeasurable_inBlock (h : DifferenceRow μ ℱ 1 D v) (η : ℝ) (j k : ℕ) :
    StronglyMeasurable[ℱ k] fun ω => inBlock η j (clock v (k + 1) ω) :=
  ((measurable_inBlock η j).comp (h.stronglyMeasurable_clock k).measurable).stronglyMeasurable

theorem measurable_blockSum (h : DifferenceRow μ ℱ 1 D v) (η : ℝ) {f : ℕ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (j k : ℕ) : Measurable (blockSum η v f j k) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_inBlock η j).comp (h.measurable_clock (i + 1))).mul (hf i)

variable [IsProbabilityMeasure μ]

 
theorem block (h : DifferenceRow μ ℱ 1 D v) (η : ℝ) (j : ℕ) :
    DifferenceRow μ ℱ 1 (fun k ω => inBlock η j (clock v (k + 1) ω) * D k ω)
      fun k ω => inBlock η j (clock v (k + 1) ω) * v k ω := by
  have h1 := h.weight (h.stronglyMeasurable_inBlock η j) (Λ := 1) fun _ _ => abs_inBlock_le_one
  simpa only [one_mul, inBlock_sq] using h1

 
theorem integral_pow_four_le_cube (h : DifferenceRow μ ℱ 1 D v) (k : ℕ) :
    ∫ ω, D k ω ^ 4 ∂μ ≤ ∫ ω, |D k ω| ^ 3 ∂μ := by
  refine integral_mono_ae (h.integrable_pow k 4) (h.integrable_abs_pow k 3) ?_
  filter_upwards [h.bound k] with ω hω
  rw [← Even.pow_abs (by decide : Even 4)]
  exact pow_le_pow_of_le_one (abs_nonneg _) hω (by norm_num)

 
theorem norm_integral_compensatedExp_blocks_le (h : DifferenceRow μ ℱ 1 D v) (hη : 0 < η)
    (hT : ∀ᵐ ω ∂μ, clock v K ω ≤ T) (θ : Fin N → ℝ) :
    ‖∫ ω, compensatedExp 1 (∑ j, θ j * blockSum η v D j K ω)
        (∑ j, θ j ^ 2 * blockSum η v v j K ω) ∂μ - 1‖ ≤
      Real.exp ((∑ j, |θ j|) ^ 2 * T / 2) * ((4 * (∑ j, |θ j|) ^ 3 + (∑ j, |θ j|) ^ 4) *
        ∑ k ∈ range K, ∫ ω, |D k ω| ^ 3 ∂μ) := by
  set Λ := ∑ j, |θ j|
  have hΛ : 0 ≤ Λ := sum_nonneg fun j _ => abs_nonneg _
  let w : ℕ → Ω → ℝ := fun k ω => ∑ j, θ j * inBlock η j (clock v (k + 1) ω)
  have hw (k : ℕ) : StronglyMeasurable[ℱ k] (w k) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (h.stronglyMeasurable_inBlock η j k).const_mul _
  have hwΛ (k : ℕ) (ω : Ω) : |w k ω| ≤ Λ := abs_sum_inBlock_le θ
  have hW := h.weight hw hwΛ
  have hsq (k : ℕ) (ω : Ω) : w k ω ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hwΛ k ω) 2
  have hV : ∀ᵐ ω ∂μ, ∑ i ∈ range K, w i ω ^ 2 * v i ω ≤ Λ ^ 2 * T := by
    filter_upwards [h.variance_nonneg, hT] with ω h1 h2
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hsq i ω) (h1 i)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h1 := hW.norm_integral_compensatedExp_sub_one_le hV le_rfl
  have h2 : ∫ ω, compensatedExp 1 (∑ i ∈ range K, w i ω * D i ω)
      (∑ i ∈ range K, w i ω ^ 2 * v i ω) ∂μ =
        ∫ ω, compensatedExp 1 (∑ j, θ j * blockSum η v D j K ω)
          (∑ j, θ j ^ 2 * blockSum η v v j K ω) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.variance_nonneg] with ω h3
    congr 1
    · simp only [w, blockSum, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    · have h4 (i : ℕ) : w i ω ^ 2 = ∑ j : Fin N, θ j ^ 2 * inBlock η j (clock v (i + 1) ω) :=
        sq_sum_inBlock hη (clock_nonneg h3 _) θ
      simp only [h4, blockSum, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h3 := h.integrable_abs_pow k 3
  have h4 : ∫ ω, |w k ω * D k ω| ^ 3 ∂μ ≤ Λ ^ 3 * ∫ ω, |D k ω| ^ 3 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hW.integrable_abs_pow k 3) (h3.const_mul _) fun ω => ?_
    change |w k ω * D k ω| ^ 3 ≤ Λ ^ 3 * |D k ω| ^ 3
    rw [abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hwΛ k ω) 3) (by positivity)
  have h5 : ∫ ω, (w k ω ^ 2 * v k ω) ^ 2 ∂μ ≤ Λ ^ 4 * ∫ ω, v k ω ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hW.integral_variance_sq_le k).1
      ((h.integral_variance_sq_le k).1.const_mul _) fun ω => ?_
    change (w k ω ^ 2 * v k ω) ^ 2 ≤ Λ ^ 4 * v k ω ^ 2
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc (w k ω ^ 2) ^ 2 ≤ (Λ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hsq k ω) 2
      _ = Λ ^ 4 := by ring
  have h6 : ∫ ω, v k ω ^ 2 ∂μ ≤ ∫ ω, |D k ω| ^ 3 ∂μ :=
    (h.integral_variance_sq_le k).2.trans (h.integral_pow_four_le_cube k)
  have h7 : Λ ^ 4 * ∫ ω, v k ω ^ 2 ∂μ ≤ Λ ^ 4 * ∫ ω, |D k ω| ^ 3 ∂μ :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h8 : 0 ≤ Λ ^ 4 * ∫ ω, |D k ω| ^ 3 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun ω => by positivity)
  linarith

end DifferenceRow



noncomputable def filled (η δ : ℝ) (v D : ℕ → Ω → ℝ) (K N : ℕ) (z : Ω × (Fin N → ℝ))
    (j : Fin N) : ℝ :=
  blockSum η v D j K z.1 + √(η + δ - blockSum η v v j K z.1) * z.2 j

namespace DifferenceRow

theorem measurable_filled (h : DifferenceRow μ ℱ 1 D v) (η δ : ℝ) (K N : ℕ) :
    Measurable (filled η δ v D K N) := by
  refine Measurable.of_eval fun j => ?_
  exact ((h.measurable_blockSum η h.measurable j K).comp measurable_fst).add
    ((((measurable_const.sub (h.measurable_blockSum η h.measurable_variance j K)).sqrt).comp
      measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd))

variable [IsProbabilityMeasure μ]



theorem norm_integral_cexp_filled_sub_le (h : DifferenceRow μ ℱ 1 D v) (hη : 0 < η) (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ ω ∂μ, ∀ k, v k ω ≤ δ) (hT : ∀ᵐ ω ∂μ, clock v K ω ≤ T) (θ : Fin N → ℝ) :
    ‖∫ z, Complex.exp ((∑ j, θ j * filled η δ v D K N z j : ℝ) * Complex.I)
        ∂(μ.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
          (Real.exp (-((∑ j, θ j ^ 2 * (η + δ)) / 2)) : ℂ)‖ ≤
      Real.exp ((∑ j, |θ j|) ^ 2 * T / 2) * ((4 * (∑ j, |θ j|) ^ 3 + (∑ j, |θ j|) ^ 4) *
        ∑ k ∈ range K, ∫ ω, |D k ω| ^ 3 ∂μ) := by
  set c := Real.exp (-((∑ j, θ j ^ 2 * (η + δ)) / 2))
  have hc : c ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (add_nonneg hη.le hδ0)) zero_le_two))
  have hm : Measurable fun z : Ω × (Fin N → ℝ) =>
      Complex.exp ((∑ j, θ j * filled η δ v D K N z j : ℝ) * Complex.I) :=
    (continuous_cexp_combination θ).measurable.comp (h.measurable_filled η δ K N)
  have hi : Integrable (fun z : Ω × (Fin N → ℝ) =>
      Complex.exp ((∑ j, θ j * filled η δ v D K N z j : ℝ) * Complex.I))
        (μ.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 : ∫ z, Complex.exp ((∑ j, θ j * filled η δ v D K N z j : ℝ) * Complex.I)
      ∂(μ.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) =
        (c : ℂ) * ∫ ω, compensatedExp 1 (∑ j, θ j * blockSum η v D j K ω)
          (∑ j, θ j ^ 2 * blockSum η v v j K ω) ∂μ := by
    rw [integral_prod _ hi, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.variance_nonneg, hδ] with ω h2 h3
    have h4 := integral_cexp_pi θ (fun j => blockSum η v D j K ω)
      (fun j => √(η + δ - blockSum η v v j K ω)) 1
    refine h4.trans ?_
    have h5 (j : Fin N) : √(η + δ - blockSum η v v j K ω) ^ 2 =
        η + δ - blockSum η v v j K ω := by
      refine Real.sq_sqrt (sub_nonneg.2 ?_)
      have h6 := sum_block_le (monotone_clock h2) (fun i => by
        rw [clock_succ]
        exact add_le_add_right (h3 i) _) hη hδ0 K j
      refine le_trans (le_of_eq ?_) h6
      exact sum_congr rfl fun i _ => by rw [clock_succ, add_sub_cancel_left]
    rw [compensatedExp, mul_comm, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, one_mul]
    congr 3
    simp only [h5, NNReal.coe_one, mul_one, one_pow]
    have h7 : ∑ j, θ j ^ 2 * (η + δ - blockSum η v v j K ω) =
        ∑ j, θ j ^ 2 * (η + δ) - ∑ j, θ j ^ 2 * blockSum η v v j K ω := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h7]
    ring
  have h2 := h.norm_integral_compensatedExp_blocks_le hη hT θ
  rw [h1, ← mul_one (c : ℂ), mul_assoc, one_mul, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h2

end DifferenceRow

end Row

end CovarianceLoss.GaussianInterval
