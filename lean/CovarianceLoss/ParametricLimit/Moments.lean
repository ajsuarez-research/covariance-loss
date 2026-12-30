import CovarianceLoss.ParametricLimit.Resampling
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Martingale.Convergence
















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

universe u

section OneStep

variable {F Ω : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} {Z : Ω → F} {K : ℝ}

omit [InnerProductSpace ℝ F] in
theorem enorm_pow_eq_ofReal (x : F) (n : ℕ) : ‖x‖ₑ ^ n = ENNReal.ofReal (‖x‖ ^ n) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

omit [InnerProductSpace ℝ F] in
theorem one_add_enorm_pow_four (x : F) : 1 + ‖x‖ₑ ^ 4 = ENNReal.ofReal (1 + ‖x‖ ^ 4) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, enorm_pow_eq_ofReal]

theorem norm_add_pow_four_le (x h : F) :
    ‖x + h‖ ^ 4 ≤ ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ⟪x, h⟫ + 8 * ‖x‖ ^ 2 * ‖h‖ ^ 2 + 3 * ‖h‖ ^ 4 := by
  have h2 : ⟪x, h⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm x h)) (real_inner_le_norm x h)
  have h3 : ‖x + h‖ ^ 4 = (‖x‖ ^ 2 + 2 * ⟪x, h⟫ + ‖h‖ ^ 2) ^ 2 := by
    rw [← norm_add_sq_real]
    ring
  rw [h3]
  nlinarith [sq_nonneg (⟪x, h⟫ - ‖h‖ ^ 2)]

omit [InnerProductSpace ℝ F] in
theorem integrable_norm_pow_four (hZ : AEStronglyMeasurable Z μ)
    (hK : ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂μ ≤ ENNReal.ofReal K) : Integrable (fun ω => ‖Z ω‖ ^ 4) μ := by
  refine ⟨hZ.norm.pow 4, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [eNorm_pow, eNorm_norm]
  exact hK.trans_lt ENNReal.ofReal_lt_top

omit [InnerProductSpace ℝ F] in
theorem integral_norm_pow_four_le (hZ : AEStronglyMeasurable Z μ) (hK0 : 0 ≤ K)
    (hK : ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂μ ≤ ENNReal.ofReal K) : ∫ ω, ‖Z ω‖ ^ 4 ∂μ ≤ K := by
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := μ) (f := fun ω => ‖Z ω‖ ^ 4)
    (ae_of_all _ fun _ => by positivity) (hZ.norm.pow 4)
  rw [h1]
  refine ENNReal.toReal_le_of_le_ofReal hK0 (le_of_eq_of_le ?_ hK)
  simp only [enorm_pow_eq_ofReal]

omit [InnerProductSpace ℝ F] in
theorem memLp_two_of_fourth [IsFiniteMeasure μ] (hZ : AEStronglyMeasurable Z μ)
    (hK : ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂μ ≤ ENNReal.ofReal K) : MemLp Z 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hZ).2 (((integrable_const (1 : ℝ)).add
    (integrable_norm_pow_four hZ hK)).mono' (hZ.norm.pow 2) (ae_of_all _ fun ω => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖Z ω‖ ^ 2 - 1), sq_nonneg (‖Z ω‖ ^ 2)]

omit [InnerProductSpace ℝ F] in
theorem integral_affine [IsProbabilityMeasure μ] {u v : Ω → ℝ} (hu : Integrable u μ)
    (hv : Integrable v μ) (c d e : ℝ) : Integrable (fun ω => c + d * u ω + e * v ω) μ ∧
      ∫ ω, (c + d * u ω + e * v ω) ∂μ = c + d * ∫ ω, u ω ∂μ + e * ∫ ω, v ω ∂μ := by
  have h1 : Integrable (fun ω => c + d * u ω) μ := (integrable_const c).add (hu.const_mul d)
  have h2 : Integrable (fun ω => e * v ω) μ := hv.const_mul e
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_add (integrable_const c) (hu.const_mul d), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]

 
theorem lintegral_one_add_pow_four_le [IsProbabilityMeasure μ] [CompleteSpace F]
    (hZ : AEStronglyMeasurable Z μ) (h0 : ∫ ω, Z ω ∂μ = 0) (hK0 : 0 ≤ K)
    (hK : ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂μ ≤ ENNReal.ofReal K) (x : F) (a : ℝ) :
    ∫⁻ ω, (1 + ‖x + a • Z ω‖ₑ ^ 4) ∂μ ≤
      ENNReal.ofReal (1 + (1 + 4 * a ^ 2) * ‖x‖ ^ 4 + (4 * a ^ 2 + 3 * a ^ 4) * K) := by
  have i4 := integrable_norm_pow_four hZ hK
  have i1 : Integrable Z μ := (memLp_two_of_fourth hZ hK).integrable one_le_two
  have hp (ω : Ω) : 1 + ‖x + a • Z ω‖ ^ 4 ≤ (1 + (1 + 4 * a ^ 2) * ‖x‖ ^ 4) +
      4 * ‖x‖ ^ 2 * a * ⟪x, Z ω⟫ + (4 * a ^ 2 + 3 * a ^ 4) * ‖Z ω‖ ^ 4 := by
    have h1 := norm_add_pow_four_le x (a • Z ω)
    rw [inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
      Even.pow_abs (by decide : Even 4)] at h1
    nlinarith [sq_nonneg (a * (‖x‖ ^ 2 - ‖Z ω‖ ^ 2))]
  obtain ⟨i2, i3⟩ := integral_affine (i1.const_inner x) i4 (1 + (1 + 4 * a ^ 2) * ‖x‖ ^ 4)
    (4 * ‖x‖ ^ 2 * a) (4 * a ^ 2 + 3 * a ^ 4)
  calc ∫⁻ ω, (1 + ‖x + a • Z ω‖ₑ ^ 4) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (1 + ‖x + a • Z ω‖ ^ 4) ∂μ :=
        lintegral_congr fun ω => one_add_enorm_pow_four _
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + (1 + 4 * a ^ 2) * ‖x‖ ^ 4) + 4 * ‖x‖ ^ 2 * a * ⟪x, Z ω⟫ +
          (4 * a ^ 2 + 3 * a ^ 4) * ‖Z ω‖ ^ 4) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hp ω)
    _ = ENNReal.ofReal (∫ ω, ((1 + (1 + 4 * a ^ 2) * ‖x‖ ^ 4) + 4 * ‖x‖ ^ 2 * a * ⟪x, Z ω⟫ +
          (4 * a ^ 2 + 3 * a ^ 4) * ‖Z ω‖ ^ 4) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun ω =>
          (by positivity : (0 : ℝ) ≤ 1 + ‖x + a • Z ω‖ ^ 4).trans (hp ω))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [i3, integral_inner i1, h0, inner_zero_right, mul_zero, add_zero]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (integral_norm_pow_four_le hZ hK0 hK)
          (by positivity)) _

 
theorem lintegral_add_smul_sq [IsProbabilityMeasure μ] [CompleteSpace F] (hZ : MemLp Z 2 μ)
    (h0 : ∫ ω, Z ω ∂μ = 0) (x : F) (a : ℝ) :
    ∫⁻ ω, ‖x + a • Z ω‖ₑ ^ 2 ∂μ =
      ‖x‖ₑ ^ 2 + ENNReal.ofReal (a ^ 2) * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ := by
  have i1 : Integrable Z μ := hZ.integrable one_le_two
  have i2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := hZ.norm.integrable_sq
  obtain ⟨i3, i4⟩ := integral_affine (i1.const_inner x) i2 (‖x‖ ^ 2) (2 * a) (a ^ 2)
  have hp (ω : Ω) : ‖x + a • Z ω‖ ^ 2 = ‖x‖ ^ 2 + 2 * a * ⟪x, Z ω⟫ + a ^ 2 * ‖Z ω‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [enorm_pow_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg a), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (sq_nonneg a) (integral_nonneg fun _ => by positivity)),
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    simp only [hp]
    rw [i4, integral_inner i1, h0, inner_zero_right, mul_zero, add_zero]
  · exact i3.congr (ae_of_all _ fun ω => (hp ω).symm)
  · exact ae_of_all _ fun _ => by positivity

omit [InnerProductSpace ℝ F] in
theorem lintegral_sq_le_one_add [IsProbabilityMeasure μ] (Z : Ω → F) :
    ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ ≤ 1 + ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂μ := by
  have h1 (ω : Ω) : ‖Z ω‖ₑ ^ 2 ≤ 1 + ‖Z ω‖ₑ ^ 4 := by
    rcases le_total ‖Z ω‖ₑ 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  refine (lintegral_mono h1).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

end OneStep

namespace GradientModel

variable {F E : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [MeasurableSpace E]



structure IsRegular (M : GradientModel F E) (Θ : Set F) (B C : ℝ) : Prop where
  measurableSet : MeasurableSet Θ
  nonneg_left : 0 ≤ B
  nonneg_right : 0 ≤ C
  mean_zero : ∀ θ ∈ Θ, ∫ y, M.gradient (θ, y) ∂(M.law θ) = 0
  fourth_moment : ∀ θ ∈ Θ,
    ∫⁻ y, ‖M.gradient (θ, y)‖ₑ ^ 4 ∂(M.law θ) ≤ ENNReal.ofReal (B + C * ‖θ‖ ^ 4)



def Stays (M : GradientModel F E) (Θ : Set F) (a : ℕ → ℝ) : Prop :=
  ∀ k, ∀ θ ∈ Θ, ∀ᵐ y ∂(M.law θ), θ + a k • M.gradient (θ, y) ∈ Θ

 
noncomputable def growth (B C S : ℝ) : ℝ := 4 + (4 + 3 * S) * (B + C)



noncomputable def pathBound (B C S R : ℝ) : ℝ := Real.exp (growth B C S * S) * (1 + R ^ 4)

 
noncomputable def gradientBound (B C S R : ℝ) : ℝ := (B + C) * pathBound B C S R

variable [BorelSpace F] [FiniteDimensional ℝ F] {M : GradientModel F E} {Θ : Set F} {B C S R : ℝ}
  {a : ℕ → ℝ} {θ : F}

namespace IsRegular

omit [BorelSpace F] [FiniteDimensional ℝ F] in
theorem bound_nonneg (h : M.IsRegular Θ B C) (x : F) : 0 ≤ B + C * ‖x‖ ^ 4 :=
  add_nonneg h.nonneg_left (mul_nonneg h.nonneg_right (by positivity))

omit [BorelSpace F] [FiniteDimensional ℝ F] in
theorem bound_le (h : M.IsRegular Θ B C) (x : F) : B + C * ‖x‖ ^ 4 ≤ (B + C) * (1 + ‖x‖ ^ 4) := by
  nlinarith [mul_nonneg h.nonneg_left (by positivity : 0 ≤ ‖x‖ ^ 4), h.nonneg_right]

omit [BorelSpace F] [FiniteDimensional ℝ F] in
theorem growth_nonneg (h : M.IsRegular Θ B C) (hS : 0 ≤ S) : 0 ≤ growth B C S := by
  have := h.nonneg_left
  have := h.nonneg_right
  unfold growth
  positivity

theorem aestronglyMeasurable_gradient (x : F) :
    AEStronglyMeasurable (fun y => M.gradient (x, y)) (M.law x) :=
  (M.measurable_gradient.comp measurable_prodMk_left).aestronglyMeasurable

theorem memLp_gradient (h : M.IsRegular Θ B C) {x : F} (hx : x ∈ Θ) :
    MemLp (fun y => M.gradient (x, y)) 2 (M.law x) :=
  memLp_two_of_fourth (aestronglyMeasurable_gradient x) (h.fourth_moment x hx)

 
theorem lintegral_step_le (h : M.IsRegular Θ B C) {x : F} (hx : x ∈ Θ) {b : ℝ} (hb : b ^ 2 ≤ S) :
    ∫⁻ y, (1 + ‖x + b • M.gradient (x, y)‖ₑ ^ 4) ∂(M.law x) ≤
      ENNReal.ofReal (1 + growth B C S * b ^ 2) * (1 + ‖x‖ₑ ^ 4) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hS : 0 ≤ S := (sq_nonneg b).trans hb
  refine (lintegral_one_add_pow_four_le (aestronglyMeasurable_gradient x) (h.mean_zero x hx)
    (h.bound_nonneg x) (h.fourth_moment x hx) x b).trans ?_
  rw [one_add_enorm_pow_four, ← ENNReal.ofReal_mul (add_nonneg zero_le_one
    (mul_nonneg (h.growth_nonneg hS) (sq_nonneg b)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 4 * b ^ 2 + 3 * b ^ 4 ≤ b ^ 2 * (4 + 3 * S) := by nlinarith [sq_nonneg b]
  have h3 : (4 * b ^ 2 + 3 * b ^ 4) * (B + C * ‖x‖ ^ 4) ≤
      b ^ 2 * (4 + 3 * S) * ((B + C) * (1 + ‖x‖ ^ 4)) :=
    mul_le_mul h2 (h.bound_le x) (h.bound_nonneg x) (by positivity)
  unfold growth
  nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 4)]

variable [StandardBorelSpace E] [Nonempty E]

 
theorem ae_path_mem (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ) (k : ℕ) :
    ∀ᵐ y ∂(M.resampling a θ), M.path a θ k y ∈ Θ := by
  induction k with
  | zero => exact ae_of_all _ fun _ => hθ
  | succ k ih =>
    refine M.ae_step a θ k (A := {q | q.1 + a k • M.gradient q ∈ Θ})
      ((measurable_fst.add (M.measurable_gradient.const_smul (a k))) h.measurableSet) ?_
    exact ih.mono fun y hy => hs k _ hy

 
theorem lintegral_path_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, a k ^ 2 ≤ S) (k : ℕ) :
    ∫⁻ y, (1 + ‖M.path a θ k y‖ₑ ^ 4) ∂(M.resampling a θ) ≤
      ENNReal.ofReal (Real.exp (growth B C S * ∑ j ∈ Finset.range k, a j ^ 2)) *
        (1 + ‖θ‖ₑ ^ 4) := by
  have hS : 0 ≤ S := (sq_nonneg _).trans (ha 0)
  induction k with
  | zero =>
    simp only [path_zero, lintegral_const, measure_univ, mul_one, Finset.range_zero,
      Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, le_refl]
  | succ k ih =>
    have hm : Measurable fun q : F × E => 1 + ‖q.1 + a k • M.gradient q‖ₑ ^ 4 :=
      ((measurable_fst.add (M.measurable_gradient.const_smul (a k))).eNorm.pow_const 4).const_add 1
    have h1 : ∫⁻ y, (1 + ‖M.path a θ (k + 1) y‖ₑ ^ 4) ∂(M.resampling a θ) ≤
        ∫⁻ y, ENNReal.ofReal (1 + growth B C S * a k ^ 2) * (1 + ‖M.path a θ k y‖ₑ ^ 4)
          ∂(M.resampling a θ) := by
      refine (M.lintegral_step a θ k hm).trans_le (lintegral_mono_ae ?_)
      filter_upwards [h.ae_path_mem hs hθ k] with y hy
      exact h.lintegral_step_le hy (ha k)
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right ih _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (add_nonneg zero_le_one
      (mul_nonneg (h.growth_nonneg hS) (sq_nonneg _)))]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (growth B C S * a k ^ 2)])
      (Real.exp_pos _).le

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [MeasurableSpace E]
  [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace E] [Nonempty E] in
theorem sq_le_of_sum_le (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (k : ℕ) : a k ^ 2 ≤ S :=
  (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.self_mem_range_succ k)).trans
    (ha (k + 1))

omit [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace E] [Nonempty E] in
theorem gradientBound_nonneg (h : M.IsRegular Θ B C) (S R : ℝ) : 0 ≤ gradientBound B C S R := by
  have := h.nonneg_left
  have := h.nonneg_right
  unfold gradientBound pathBound
  positivity

 
theorem lintegral_path_le_bound (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (k : ℕ) :
    ∫⁻ y, (1 + ‖M.path a θ k y‖ₑ ^ 4) ∂(M.resampling a θ) ≤ ENNReal.ofReal (pathBound B C S R) := by
  have hS : 0 ≤ S := (sq_nonneg _).trans (sq_le_of_sum_le ha 0)
  refine (h.lintegral_path_le hs hθ (sq_le_of_sum_le ha) k).trans ?_
  rw [one_add_enorm_pow_four, pathBound, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (ENNReal.ofReal_le_ofReal ?_)
  · exact mul_le_mul_of_nonneg_left (ha k) (h.growth_nonneg hS)
  · exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hR 4) 1

 
theorem lintegral_gradient_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (k : ℕ) :
    ∫⁻ y, ‖M.gradient (M.path a θ k y, y k)‖ₑ ^ 4 ∂(M.resampling a θ) ≤
      ENNReal.ofReal (gradientBound B C S R) := by
  have hBC : 0 ≤ B + C := add_nonneg h.nonneg_left h.nonneg_right
  rw [M.lintegral_step a θ k (g := fun q => ‖M.gradient q‖ₑ ^ 4)
    (M.measurable_gradient.eNorm.pow_const 4)]
  have h1 : ∀ᵐ y ∂(M.resampling a θ), ∫⁻ z, ‖M.gradient (M.path a θ k y, z)‖ₑ ^ 4
      ∂(M.law (M.path a θ k y)) ≤ ENNReal.ofReal (B + C) * (1 + ‖M.path a θ k y‖ₑ ^ 4) := by
    filter_upwards [h.ae_path_mem hs hθ k] with y hy
    refine (h.fourth_moment _ hy).trans ?_
    rw [one_add_enorm_pow_four, ← ENNReal.ofReal_mul hBC]
    exact ENNReal.ofReal_le_ofReal (h.bound_le _)
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gradientBound, ENNReal.ofReal_mul hBC]
  exact mul_le_mul_right (h.lintegral_path_le_bound hs hθ hR ha k) _

 
theorem lintegral_gradient_sq_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (k : ℕ) :
    ∫⁻ y, ‖M.gradient (M.path a θ k y, y k)‖ₑ ^ 2 ∂(M.resampling a θ) ≤
      ENNReal.ofReal (1 + gradientBound B C S R) := by
  rw [ENNReal.ofReal_add zero_le_one (h.gradientBound_nonneg S R), ENNReal.ofReal_one]
  exact (lintegral_sq_le_one_add _).trans
    (add_le_add_right (h.lintegral_gradient_le hs hθ hR ha k) 1)

 
theorem lintegral_path_sub_sq_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (k : ℕ) :
    ∫⁻ y, ‖M.path a θ k y - θ‖ₑ ^ 2 ∂(M.resampling a θ) ≤
      ENNReal.ofReal ((1 + gradientBound B C S R) * ∑ j ∈ Finset.range k, a j ^ 2) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hK : 0 ≤ 1 + gradientBound B C S R := add_nonneg zero_le_one (h.gradientBound_nonneg S R)
  induction k with
  | zero => simp [path_zero]
  | succ k ih =>
    have hm : Measurable fun q : F × E => ‖q.1 + a k • M.gradient q - θ‖ₑ ^ 2 :=
      ((measurable_fst.add (M.measurable_gradient.const_smul (a k))).sub_const θ).eNorm.pow_const 2
    have hm2 : Measurable fun q : F × E => ‖M.gradient q‖ₑ ^ 2 :=
      M.measurable_gradient.eNorm.pow_const 2
    have h1 : ∀ᵐ y ∂(M.resampling a θ), ∫⁻ z, ‖M.path a θ k y +
        a k • M.gradient (M.path a θ k y, z) - θ‖ₑ ^ 2 ∂(M.law (M.path a θ k y)) =
          ‖M.path a θ k y - θ‖ₑ ^ 2 + ENNReal.ofReal (a k ^ 2) *
            ∫⁻ z, ‖M.gradient (M.path a θ k y, z)‖ₑ ^ 2 ∂(M.law (M.path a θ k y)) := by
      filter_upwards [h.ae_path_mem hs hθ k] with y hy
      simp only [add_sub_right_comm]
      exact lintegral_add_smul_sq (h.memLp_gradient hy) (h.mean_zero _ hy) _ _
    calc ∫⁻ y, ‖M.path a θ (k + 1) y - θ‖ₑ ^ 2 ∂(M.resampling a θ)
        = ∫⁻ y, (‖M.path a θ k y - θ‖ₑ ^ 2 + ENNReal.ofReal (a k ^ 2) *
            ∫⁻ z, ‖M.gradient (M.path a θ k y, z)‖ₑ ^ 2 ∂(M.law (M.path a θ k y)))
              ∂(M.resampling a θ) := (M.lintegral_step a θ k hm).trans (lintegral_congr_ae h1)
      _ = ∫⁻ y, ‖M.path a θ k y - θ‖ₑ ^ 2 ∂(M.resampling a θ) + ENNReal.ofReal (a k ^ 2) *
            ∫⁻ y, ‖M.gradient (M.path a θ k y, y k)‖ₑ ^ 2 ∂(M.resampling a θ) := by
          rw [lintegral_add_left (((M.measurable_path a θ k).sub_const θ).eNorm.pow_const 2),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← M.lintegral_step a θ k hm2]
      _ ≤ ENNReal.ofReal ((1 + gradientBound B C S R) * ∑ j ∈ Finset.range k, a j ^ 2) +
            ENNReal.ofReal (a k ^ 2) * ENNReal.ofReal (1 + gradientBound B C S R) :=
          add_le_add ih (mul_le_mul_right (h.lintegral_gradient_sq_le hs hθ hR ha k) _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add
            (mul_nonneg hK (Finset.sum_nonneg fun j _ => sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hK), Finset.sum_range_succ, mul_comm (a k ^ 2), ← mul_add]

end IsRegular

end GradientModel

end CovarianceLoss.ParametricLimit
