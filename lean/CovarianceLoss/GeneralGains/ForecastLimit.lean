import CovarianceLoss.GeneralGains.Recursion
import Mathlib.Probability.Distributions.Gaussian.Multivariate











namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology InnerProductSpace Matrix

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E}
  {K : ∀ n, Kernel ((Fin n → E) × E) E} {γ b : ℕ → ℝ} {f : E → ℝ} {C c : ℝ}
  [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)]

section Linear

variable {ι : Type*} [Fintype ι] {φ : ι → E → ℝ}

omit [∀ n, IsMarkovKernel (K n)] in
theorem forecast_sum (hφ : ∀ i, Measurable (φ i)) (hC : ∀ i y, |φ i y| ≤ C) (u : ι → ℝ) (n : ℕ)
    (ω : ℕ → E) : forecast Q (fun y => ∑ i, u i * φ i y) n ω = ∑ i, u i * forecast Q (φ i) n ω := by
  rw [forecast, integral_finsetSum _ fun i _ =>
    (integrable_of_abs_le (hφ i) (hC i)).const_mul (u i)]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

omit [∀ n, IsMarkovKernel (Q n)] in
theorem rowMean_sum (hφ : ∀ i, Measurable (φ i)) (hC : ∀ i y, |φ i y| ≤ C) (u : ι → ℝ) (n : ℕ)
    (p : (Fin n → E) × E) :
    rowMean K (fun y => ∑ i, u i * φ i y) n p = ∑ i, u i * rowMean K (φ i) n p := by
  rw [rowMean, integral_finsetSum _ fun i _ =>
    (integrable_of_abs_le (hφ i) (hC i)).const_mul (u i)]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

 
theorem rowCovariance_sum (hφ : ∀ i, Measurable (φ i)) (hC : ∀ i y, |φ i y| ≤ C) (u : ι → ℝ)
    (n : ℕ) (ω : ℕ → E) :
    rowCovariance Q K (fun y => ∑ i, u i * φ i y) (fun y => ∑ i, u i * φ i y) n ω =
      ∑ i, ∑ j, u i * u j * rowCovariance Q K (φ i) (φ j) n ω := by
  set d : ι → E → ℝ := fun i y => rowMean K (φ i) n (samplePrefix n ω, y) - forecast Q (φ i) n ω
    with hd
  have hdm (i : ι) : Measurable (d i) :=
    (measurable_centredRow (Q := Q) (K := K) (hφ i) n).comp measurable_prodMk_left
  have hdb (i : ι) (y : E) : |d i y| ≤ 2 * C :=
    abs_centredRow_le (Q := Q) (K := K) (hC i) n (samplePrefix n ω, y)
  have hi (i j : ι) : Integrable (fun y => u i * u j * (d i y * d j y)) (Q n (samplePrefix n ω)) :=
    (integrable_of_abs_le (C := 2 * C * (2 * C)) ((hdm i).mul (hdm j)) fun y => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hdb i y) (hdb j y) (abs_nonneg _)
        ((abs_nonneg _).trans (hdb i y))).const_mul _
  have h1 (y : E) : (rowMean K (fun y => ∑ i, u i * φ i y) n (samplePrefix n ω, y) -
      forecast Q (fun y => ∑ i, u i * φ i y) n ω) *
        (rowMean K (fun y => ∑ i, u i * φ i y) n (samplePrefix n ω, y) -
          forecast Q (fun y => ∑ i, u i * φ i y) n ω) =
      ∑ i, ∑ j, u i * u j * (d i y * d j y) := by
    rw [rowMean_sum hφ hC, forecast_sum hφ hC, ← sum_sub_distrib, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hd]
    ring
  rw [rowCovariance]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

omit [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] in
theorem rowCovariance_comm (f g : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    rowCovariance Q K f g n ω = rowCovariance Q K g f n ω :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end Linear

 
noncomputable def scaledErrors {ι : Type*} (Q : ∀ n, Kernel (Fin n → E) E) (b : ℕ → ℝ)
    (φ : ι → E → ℝ) (Θ : ι → (ℕ → E) → ℝ) (n : ℕ) (ω : ℕ → E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => b n * (Θ i ω - forecast Q (φ i) n ω)

namespace GainRecursion

variable [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]

 
theorem exists_condExp_sq_le (h : GainRecursion P Q K γ) (hb : IsScale γ b c) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) {Θ : (ℕ → E) → ℝ}
    (hΘ : ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q f n ω) atTop (𝓝 (Θ ω))) :
    (∀ n, Integrable (fun ω => (b n * (Θ ω - forecast Q f n ω)) ^ 2) P) ∧
      ∃ R, ∀ n, ∀ᵐ ω ∂P,
        (P[fun ω => (b n * (Θ ω - forecast Q f n ω)) ^ 2 | prefixFiltration E n]) ω ≤ R := by
  obtain ⟨S, hS⟩ := hb.variance.bddAbove_range
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary E))
  have h1 (n : ℕ) := (h.smallSteps hf hC).ae_condExp_sq_le (b := b n) (n := n)
    (δ := |b n| * (2 * C)) (R := S * (2 * C) ^ 2) (fun k ω => abs_forecast_le hC k ω)
    (fun k => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (h.le_one _))
      (abs_nonneg _)) (fun L => ?_) hΘ
  · exact ⟨fun n => (h1 n).1, _, fun n => (h1 n).2⟩
  · have h2 : ∑ j ∈ range L, (|b n| * (2 * C * γ (n + j))) ^ 2 =
        b n ^ 2 * (∑ j ∈ range L, γ (n + j) ^ 2) * (2 * C) ^ 2 := by
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, sq_abs]
      ring
    have h3 : Summable fun k => γ (n + k) ^ 2 := by
      simpa only [add_comm n] using (summable_nat_add_iff n).2 hb.summable
    rw [h2]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (h3.sum_le_tsum _ fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (hS ⟨n, rfl⟩)) (sq_nonneg _)



theorem ae_tendsto_condLaw_real (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {Θ V : (ℕ → E) → ℝ} (hΘm : Measurable Θ)
    (hΘ : ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q f n ω) atTop (𝓝 (Θ ω)))
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => rowCovariance Q K f f n ω) atTop (𝓝 (V ω)))
    {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (fun ω => b n * (Θ ω - forecast Q f n ω)) (samplePrefix n)
      (κ n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (c * V ω).toNNReal).toProbabilityMeasure) := by
  obtain ⟨hi, R, hR⟩ := h.exists_condExp_sq_le hb hf hC hΘ
  have hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω := hV.mono fun ω hω =>
    ge_of_tendsto' hω fun n => (rowCovariance_self_mem hC n ω).1
  have hD (n : ℕ) : Measurable fun ω => b n * (Θ ω - forecast Q f n ω) :=
    (hΘm.sub ((stronglyMeasurable_forecast hf n).mono
      ((prefixFiltration E).le n)).measurable).const_mul (b n)
  have hsq (n : ℕ) : (fun ω => ‖b n * (Θ ω - forecast Q f n ω)‖ ^ 2) =
      fun ω => (b n * (Θ ω - forecast Q f n ω)) ^ 2 := by
    funext ω
    rw [Real.norm_eq_abs, sq_abs]
  refine ae_tendsto_condLaw (fun n => measurable_samplePrefix n) hD hκ
    (fun n => by rw [hsq]; exact hi n) (R := R) (fun n => by rw [hsq]; exact hR n) fun t => ?_
  filter_upwards [h.ae_tendsto_condExp_exp hb hf hC hΘ hV t, hV0] with ω h1 h2
  have h3 : charFun ((gaussianReal 0 (c * V ω).toNNReal).toProbabilityMeasure : Measure ℝ) t =
      (Real.exp (-(t ^ 2 / 2 * (c * V ω))) : ℂ) := by
    change charFun (gaussianReal 0 (c * V ω).toNNReal) t = _
    rw [charFun_gaussianReal, Complex.ofReal_exp, Real.coe_toNNReal _ (mul_nonneg hb.nonneg h2)]
    congr 1
    push_cast
    ring
  rw [h3]
  refine h1.congr fun n => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rfl





theorem ae_tendsto_condLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (h : GainRecursion P Q K γ)
    (hb : IsScale γ b c) {φ : ι → E → ℝ} (hφ : ∀ i, Measurable (φ i)) (hC : ∀ i y, |φ i y| ≤ C)
    {Θ : ι → (ℕ → E) → ℝ} (hΘm : ∀ i, Measurable (Θ i))
    (hΘ : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q (φ i) n ω) atTop (𝓝 (Θ i ω)))
    {S : (ℕ → E) → Matrix ι ι ℝ} (hS : ∀ i j, ∀ᵐ ω ∂P,
      Tendsto (fun n => rowCovariance Q K (φ i) (φ j) n ω) atTop (𝓝 (S ω i j)))
    {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (scaledErrors Q b φ Θ n) (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, (S ω).PosSemidef ∧
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (c • S ω)).toProbabilityMeasure) := by
  have hquad (ω : ℕ → E) (hω : ∀ i j, Tendsto (fun n => rowCovariance Q K (φ i) (φ j) n ω) atTop
      (𝓝 (S ω i j))) (u : ι → ℝ) : Tendsto (fun n => rowCovariance Q K
        (fun y => ∑ i, u i * φ i y) (fun y => ∑ i, u i * φ i y) n ω) atTop
          (𝓝 (u ⬝ᵥ S ω *ᵥ u)) := by
    have h1 : u ⬝ᵥ S ω *ᵥ u = ∑ i, ∑ j, u i * u j * S ω i j := by
      simp only [dotProduct, Matrix.mulVec, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h1]
    refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hω i j).const_mul (u i * u j)).congr fun n => ?_
    rw [rowCovariance_sum hφ hC]
  have hfm (u : ι → ℝ) : Measurable fun y => ∑ i, u i * φ i y :=
    Finset.measurable_fun_sum _ fun i _ => (hφ i).const_mul _
  have hfC (u : ι → ℝ) (y : E) : |∑ i, u i * φ i y| ≤ ∑ i, |u i| * C := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC i y) (abs_nonneg _)
  have hS' : ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun n => rowCovariance Q K (φ i) (φ j) n ω) atTop
      (𝓝 (S ω i j)) := ae_all_iff.2 fun i => ae_all_iff.2 fun j => hS i j
  have hpos : ∀ᵐ ω ∂P, (S ω).PosSemidef := by
    filter_upwards [hS'] with ω hω
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [star_trivial]
      exact tendsto_nhds_unique (hω j i)
        ((hω i j).congr fun n => rowCovariance_comm (φ i) (φ j) n ω)
    · rw [star_trivial]
      exact ge_of_tendsto' (hquad ω hω u) fun n => (rowCovariance_self_mem (hfC u) n ω).1
  have hD (n : ℕ) : Measurable (scaledErrors Q b φ Θ n) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
      ((hΘm i).sub ((stronglyMeasurable_forecast (hφ i) n).mono
        ((prefixFiltration E).le n)).measurable).const_mul (b n))
  choose hi R hR using fun i => h.exists_condExp_sq_le hb (hφ i) (hC i) (hΘ i)
  have hsq (n : ℕ) : (fun ω => ‖scaledErrors Q b φ Θ n ω‖ ^ 2) =
      ∑ i, fun ω => (b n * (Θ i ω - forecast Q (φ i) n ω)) ^ 2 := by
    funext ω
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_apply]
    rfl
  have hlim := GeneralGains.ae_tendsto_condLaw (fun n => measurable_samplePrefix n) hD hκ
    (fun n => by
      rw [hsq]
      exact integrable_finsetSum' _ fun i _ => hi i n) (R := ∑ i, R i) (fun n => by
      rw [hsq]
      filter_upwards [condExp_finsetSum (μ := P) (s := univ) (fun i _ => hi i n)
        (prefixFiltration E n), ae_all_iff.2 fun i => hR i n] with ω h1 h2
      refine h1.le.trans ?_
      rw [Finset.sum_apply]
      exact sum_le_sum fun i _ => h2 i)
    (N := fun ω => (multivariateGaussian 0 (c • S ω)).toProbabilityMeasure) fun u => ?_
  · filter_upwards [hpos, hlim] with ω h1 h2
    exact ⟨h1, h2⟩
  · have hΘu : ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q (fun y => ∑ i, u i * φ i y) n ω) atTop
        (𝓝 (∑ i, u i * Θ i ω)) := by
      filter_upwards [ae_all_iff.2 hΘ] with ω hω
      refine (tendsto_finsetSum _ fun i _ => (hω i).const_mul (u i)).congr fun n => ?_
      rw [forecast_sum hφ hC]
    filter_upwards [h.ae_tendsto_condExp_exp hb (hfm u) (hfC u) hΘu
      (hS'.mono fun ω hω => hquad ω hω u) 1, hpos] with ω h1 h2
    have h3 : charFun ((multivariateGaussian 0 (c • S ω)).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ ι)) u =
          (Real.exp (-(1 ^ 2 / 2 * (c * (u ⬝ᵥ S ω *ᵥ u)))) : ℂ) := by
      change charFun (multivariateGaussian 0 (c • S ω)) u = _
      rw [charFun_multivariateGaussian (h2.smul hb.nonneg), Complex.ofReal_exp, inner_zero_right,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h3]
    have h4 (n : ℕ) : (fun ω => Complex.exp (⟪scaledErrors Q b φ Θ n ω, u⟫_ℝ * Complex.I)) =
        fun ω => Complex.exp (((1 * (b n * (∑ i, u i * Θ i ω -
          forecast Q (fun y => ∑ i, u i * φ i y) n ω)) : ℝ) : ℂ) * Complex.I) := by
      funext ω
      congr 3
      rw [PiLp.inner_apply, forecast_sum hφ hC, one_mul, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, scaledErrors]
      ring
    simp only [h4]
    exact h1

end GainRecursion

end CovarianceLoss.GeneralGains
