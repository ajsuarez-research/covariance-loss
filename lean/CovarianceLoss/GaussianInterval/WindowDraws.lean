import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.IdentityRestart












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a)

 
theorem continuation_polyaRule_eq [StandardBorelSpace E] [Nonempty E] (n : ℕ) (x : Fin n → E) :
    continuation ((polyaRule Q₀ ha).future n) x =
      drawSequence E ∘ₘ stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x) :=
  continuation_of_identity _ ha n x fun k z y => by rw [polyaRule_smoothing]

end HarmonicRule

section Draws



noncomputable def drawError (t B : ℝ) (n : ℕ) : ℝ :=
  (4 * |t| ^ 3 * (2 * B / √n) + t ^ 4 * (2 * B / √n) ^ 2 / 4) * B ^ 2

theorem tendsto_drawError (t B : ℝ) : Tendsto (drawError t B) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * B / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := (((h1.const_mul (4 * |t| ^ 3)).add
    (((h1.pow 2).const_mul (t ^ 4)).div_const 4)).mul_const (B ^ 2))
  simp only [mul_zero, zero_pow two_ne_zero, zero_div, add_zero, zero_mul] at h2
  exact h2

variable {E : Type u} [MeasurableSpace E] {m : Measure E} [IsProbabilityMeasure m] {f : E → ℝ}
  {B : ℝ}

 
theorem norm_integral_cexp_increment_le {g : E → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ y, |g y| ≤ b) (h0 : ∫ y, g y ∂m = 0) (t : ℝ) :
    ‖(∫ y, Complex.exp ((t * g y : ℝ) * Complex.I) ∂m) -
        (Real.exp (-(t ^ 2 / 2 * ∫ y, g y ^ 2 ∂m)) : ℂ)‖ ≤
      (4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * ∫ y, g y ^ 2 ∂m := by
  set u : ℝ := ∫ y, g y ^ 2 ∂m with hu
  have hb2 (y : E) : g y ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
  have hi1 : Integrable g m := Integrable.of_bound hg.aestronglyMeasurable b (ae_of_all _ hb)
  have hi2 : Integrable (fun y => g y ^ 2) m :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (b ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb2 y)
  have hu0 : 0 ≤ u := integral_nonneg fun y => sq_nonneg _
  have hub : u ≤ b ^ 2 := by
    refine (integral_mono hi2 (integrable_const _) hb2).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have hic : Integrable (fun y => Complex.exp ((t * g y : ℝ) * Complex.I)) m :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hil : Integrable (fun y => ((t * g y : ℝ) : ℂ) * Complex.I) m :=
    ((hi1.const_mul t).ofReal).mul_const _
  have hiq : Integrable (fun y => ((t ^ 2 / 2 * (g y ^ 2 - u) : ℝ) : ℂ)) m :=
    ((hi2.sub (integrable_const u)).const_mul _).ofReal
  have h1 : ∫ y, (((t * g y : ℝ) : ℂ) * Complex.I - ((t ^ 2 / 2 * (g y ^ 2 - u) : ℝ) : ℂ)) ∂m =
      0 := by
    rw [integral_sub hil hiq, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul, integral_const_mul, h0, integral_sub hi2 (integrable_const u),
      integral_const, probReal_univ, one_smul, ← hu, sub_self]
    simp
  have hd : Integrable (fun y => Complex.exp ((t * g y : ℝ) * Complex.I) -
      (Real.exp (-(t ^ 2 / 2 * u)) : ℂ)) m := hic.sub (integrable_const _)
  have he : Integrable (fun y => ((t * g y : ℝ) : ℂ) * Complex.I -
      ((t ^ 2 / 2 * (g y ^ 2 - u) : ℝ) : ℂ)) m := hil.sub hiq
  have hr : Integrable (fun y => 4 * |t| ^ 3 * b * g y ^ 2 + t ^ 4 * b ^ 2 / 4 * u) m :=
    (hi2.const_mul _).add (integrable_const _)
  have h2 : (∫ y, Complex.exp ((t * g y : ℝ) * Complex.I) ∂m) -
      (Real.exp (-(t ^ 2 / 2 * u)) : ℂ) =
      ∫ y, (Complex.exp ((t * g y : ℝ) * Complex.I) - (Real.exp (-(t ^ 2 / 2 * u)) : ℂ) -
        (((t * g y : ℝ) : ℂ) * Complex.I - ((t ^ 2 / 2 * (g y ^ 2 - u) : ℝ) : ℂ))) ∂m := by
    rw [integral_sub hd he, h1, sub_zero, integral_sub hic (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [h2]
  refine (norm_integral_le_of_norm_le hr (ae_of_all _ fun y =>
    norm_cexp_sub_exp_neg_le t (hb y) hu0 hub)).trans_eq ?_
  rw [integral_add (hi2.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hu]
  ring



theorem norm_integral_cexp_draws_sub_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    (hn : 0 < n) (t : ℝ) :
    ‖(∫ y, Complex.exp ((t * (√n * (empMean f n (samplePrefix n y) - ∫ z, f z ∂m)) : ℝ) *
        Complex.I) ∂(Measure.infinitePi fun _ : ℕ => m)) -
        (Real.exp (-(t ^ 2 / 2 * Var[f; m])) : ℂ)‖ ≤ drawError t B n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure m
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z₀)
  have hfi : Integrable f m := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hm : |∫ z, f z ∂m| ≤ B := abs_integral_le_of_abs_le hB
  set g : E → ℝ := fun y => (f y - ∫ z, f z ∂m) / √n with hg
  have hgm : Measurable g := (hf.sub_const _).div_const _
  have hgb (y : E) : |g y| ≤ 2 * B / √n := by
    rw [hg, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hs.le
    linarith [hB y]
  have hg0 : ∫ y, g y ∂m = 0 := by
    rw [hg, integral_div, integral_sub hfi (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self, zero_div]
  have hg2 : ∫ y, g y ^ 2 ∂m = Var[f; m] / n := by
    rw [variance_eq_integral hf.aemeasurable, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hg]
    rw [div_pow, hsq]
  have h1 (x : Fin n → E) : t * (√n * (empMean f n x - ∫ z, f z ∂m)) = ∑ i, t * g (x i) := by
    rw [← Finset.mul_sum, hg]
    simp only
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, empMean]
    congr 1
    rw [eq_div_iff hs.ne', mul_right_comm, ← pow_two, hsq, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hn'.ne', one_mul]
  have h2 : ∫ y, Complex.exp ((t * (√n * (empMean f n (samplePrefix n y) - ∫ z, f z ∂m)) : ℝ) *
      Complex.I) ∂(Measure.infinitePi fun _ : ℕ => m) =
        ∏ _i : Fin n, ∫ y, Complex.exp ((t * g y : ℝ) * Complex.I) ∂m := by
    have h3 : Measurable fun x : Fin n → E => Complex.exp ((t * (√n * (empMean f n x -
        ∫ z, f z ∂m)) : ℝ) * Complex.I) := by
      have h4 : Measurable fun x : Fin n → E => empMean f n x :=
        (Finset.measurable_fun_sum _ fun i _ => hf.comp (measurable_pi_apply i)).const_mul _
      fun_prop
    rw [← integral_map (μ := Measure.infinitePi fun _ : ℕ => m)
      (measurable_samplePrefix n).aemeasurable (f := fun x : Fin n → E =>
        Complex.exp ((t * (√n * (empMean f n x - ∫ z, f z ∂m)) : ℝ) * Complex.I))
          h3.aestronglyMeasurable, map_samplePrefix, ← integral_fintype_prod_eq_prod]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [h1, ← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
  have h5 : (Real.exp (-(t ^ 2 / 2 * Var[f; m])) : ℂ) =
      ∏ _i : Fin n, (Real.exp (-(t ^ 2 / 2 * ∫ y, g y ^ 2 ∂m)) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
      ← Real.exp_natCast_mul, hg2]
    congr 3
    field_simp
  rw [h2, h5]
  refine (norm_prod_sub_prod_le_sum _ (fun i _ => ?_) fun i _ => ?_).trans ?_
  · refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Complex.norm_exp_ofReal_mul_I]
    · rw [probReal_univ, mul_one]
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
      neg_nonpos]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => sq_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 := norm_integral_cexp_increment_le (m := m) hgm hgb hg0 t
    have h7 : 0 ≤ 4 * |t| ^ 3 * (2 * B / √n) + t ^ 4 * (2 * B / √n) ^ 2 / 4 := by positivity
    have h8 : Var[f; m] ≤ B ^ 2 := by
      refine (variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
        (integrable_const (B ^ 2)) (ae_of_all _ fun y => ?_)).trans ?_
      · simp only [Pi.pow_apply]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
      · rw [integral_const, probReal_univ, one_smul]
    calc (n : ℝ) * _ ≤ n * ((4 * |t| ^ 3 * (2 * B / √n) + t ^ 4 * (2 * B / √n) ^ 2 / 4) *
          ∫ y, g y ^ 2 ∂m) := mul_le_mul_of_nonneg_left h6 hn'.le
      _ = (4 * |t| ^ 3 * (2 * B / √n) + t ^ 4 * (2 * B / √n) ^ 2 / 4) * Var[f; m] := by
          rw [hg2]
          field_simp
      _ ≤ drawError t B n := mul_le_mul_of_nonneg_left h8 h7

end Draws

end CovarianceLoss.GaussianInterval
