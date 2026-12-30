import CovarianceLoss.GaussianInterval.HarmonicCoverage









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology



theorem abs_halfWidthSq_sub_one_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : wassersteinTwo ρ (gaussianReal 0 1) ≤ 1) :
    ENNReal.ofReal |(halfWidthSq ρ).toReal - 1| ≤ 3 * wassersteinTwo ρ (gaussianReal 0 1) := by
  set T := wassersteinTwo ρ (gaussianReal 0 1) with hT
  have hTt : T ≠ ∞ := (hρ.trans_lt ENNReal.one_lt_top).ne
  have h1 := halfWidthSq_rpow_le ρ (gaussianReal 0 1)
  have h2 := halfWidthSq_rpow_le (gaussianReal 0 1) ρ
  rw [halfWidthSq_gaussianReal, ENNReal.one_rpow] at h1 h2
  rw [wassersteinTwo_comm, ← hT] at h2
  rw [← hT] at h1
  set r := halfWidthSq ρ ^ (1 / 2 : ℝ) with hr
  have hrt : r ≠ ∞ := (h1.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hTt.lt_top⟩)).ne
  have h3 : halfWidthSq ρ = r ^ 2 := by
    rw [hr, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one]
  have h4 : r.toReal ≤ 1 + T.toReal := by
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hTt⟩) h1
    rwa [ENNReal.toReal_add ENNReal.one_ne_top hTt, ENNReal.toReal_one] at h5
  have h5 : 1 ≤ r.toReal + T.toReal := by
    have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hrt, hTt⟩) h2
    rwa [ENNReal.toReal_add hrt hTt, ENNReal.toReal_one] at h6
  have h6 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h7 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have h8 : T.toReal ≤ 1 := by
    have h9 := ENNReal.toReal_mono ENNReal.one_ne_top hρ
    rwa [ENNReal.toReal_one] at h9
  have h9 : |(halfWidthSq ρ).toReal - 1| ≤ 3 * T.toReal := by
    rw [h3, ENNReal.toReal_pow, abs_le]
    constructor <;> nlinarith
  refine (ENNReal.ofReal_le_ofReal h9).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hTt, ENNReal.ofReal_ofNat]

section Reverse

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {f : E → ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]

 
theorem abs_reportedWidth_sub_one_le (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E)
    (hd : wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) ≤
      ENNReal.ofReal √Var[f; P]) :
    ENNReal.ofReal √Var[f; P] * ENNReal.ofReal |reportedWidth (κ n x) Var[f; P] n - 1| ≤
      3 * wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hσ0 : ENNReal.ofReal √Var[f; P] ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have ha : 0 < √(n : ℝ) / √Var[f; P] :=
    div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) hs
  rw [wassersteinTwo_empiricalErrorLaw hv] at hd ⊢
  set ρ := (κ n x).map fun y => √n / √Var[f; P] * (y - empMean f n x) with hρ
  have hp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have hT : wassersteinTwo ρ (gaussianReal 0 1) ≤ 1 := by
    refine (ENNReal.mul_le_mul_iff_right hσ0 ENNReal.ofReal_ne_top).1 ?_
    rwa [mul_one]
  have h1 := abs_halfWidthSq_sub_one_le ρ hT
  have h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ρ ≠ ∞ := by
    have h3 := second_moment_rpow_le ρ (gaussianReal 0 1)
    rw [lintegral_sq_gaussianReal, ENNReal.coe_one, ENNReal.one_rpow] at h3
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), top_le_iff, ENNReal.add_eq_top] at h3
    exact h3.elim ENNReal.one_ne_top fun h4 => absurd h4 (hT.trans_lt ENNReal.one_lt_top).ne
  have h3 : 0 ≤ reportedWidth (κ n x) Var[f; P] n := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun u _ => ?_)
    exact sq_nonneg _
  rw [halfWidthSq_rescale_eq_reportedWidth _ hv hn _ (lintegral_sq_ne_top_of_rescale _ ha _ h2),
    ENNReal.toReal_ofReal h3] at h1
  calc ENNReal.ofReal √Var[f; P] * ENNReal.ofReal |reportedWidth (κ n x) Var[f; P] n - 1|
      ≤ ENNReal.ofReal √Var[f; P] * (3 * wassersteinTwo ρ (gaussianReal 0 1)) :=
        mul_le_mul_right h1 _
    _ = 3 * (ENNReal.ofReal √Var[f; P] * wassersteinTwo ρ (gaussianReal 0 1)) :=
        mul_left_comm _ _ _



theorem converges_reportedWidth (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    ConvergesInProbability P (fun n x => reportedWidth (κ n x) Var[f; P] n) 1 := by
  intro ε hε
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  set σ := ENNReal.ofReal √Var[f; P] with hσ
  have hσ0 : σ ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hσt : σ ≠ ∞ := ENNReal.ofReal_ne_top
  have h3 : (3 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hδ : 0 < σ * min 1 (ε / 3) :=
    ENNReal.mul_pos hσ0 (lt_min one_pos (ENNReal.div_pos hε.ne' h3)).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim _ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  have h1 := not_le.1 hcon
  have h2 := abs_reportedWidth_sub_one_le (κ := κ) hv hn (samplePrefix n ω)
    (h1.le.trans (mul_le_of_le_one_right' (min_le_left _ _)))
  have h4 : σ * ε < σ * ε := by
    calc σ * ε ≤ σ * ENNReal.ofReal |reportedWidth (κ n (samplePrefix n ω)) Var[f; P] n - 1| :=
          mul_le_mul_right hω _
      _ ≤ 3 * wassersteinTwo (empiricalErrorLaw κ f n (samplePrefix n ω))
            (gaussianReal 0 Var[f; P].toNNReal) := h2
      _ < 3 * (σ * min 1 (ε / 3)) := by
          exact (ENNReal.mul_lt_mul_iff_right (by norm_num) h3).2 h1
      _ ≤ 3 * (σ * (ε / 3)) := mul_le_mul_right (mul_le_mul_right (min_le_right _ _) _) _
      _ = σ * ε := by
          rw [mul_left_comm, ENNReal.mul_div_cancel (by norm_num) h3]
  exact lt_irrefl _ h4

end Reverse

universe u

 
theorem HarmonicRule.converges_reportedWidth {E : Type u} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a) {f : E → ℝ}
    {P : Measure E} (hf : Measurable f) (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    ConvergesInProbability P (fun n x => reportedWidth (R.terminalLaw f n x) Var[f; P] n) 1 := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  exact GaussianInterval.converges_reportedWidth hv hlim

end CovarianceLoss.GaussianInterval
