import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.SpectralCollapse.StepAsymptotics
import CovarianceLoss.SpectralCollapse.StepContinuation















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

namespace StepWeights

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (n : ℕ) (x : Fin n → E) {f : E → ℝ} {B : ℝ}

theorem abs_integral_le_of_bound {q : Measure E} [IsProbabilityMeasure q] (hB : ∀ z, |f z| ≤ B) :
    |∫ z, f z ∂q| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := q) (f := f) (C := B)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem featureVariance_real_eq (q : Measure E) (f : E → ℝ) :
    featureVariance q f = ∫ z, f z ^ 2 ∂q - (∫ z, f z ∂q) ^ 2 := by
  simp only [featureVariance, Real.norm_eq_abs, sq_abs]

theorem featureVariance_mem_of_bound {q : Measure E} [IsProbabilityMeasure q] (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) : 0 ≤ featureVariance q f ∧ featureVariance q f ≤ B ^ 2 := by
  have hi : MemLp f 2 q := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
  constructor
  · rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  · rw [featureVariance_real_eq]
    have h1 := abs_integral_le_of_bound (q := q) (f := fun z => f z ^ 2) (B := B ^ 2) fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
    linarith [le_of_abs_le h1, sq_nonneg (∫ z, f z ∂q)]

theorem abs_meanPath_le (hB : ∀ z, |f z| ≤ B) (k : ℕ) (y : ℕ → E) :
    |w.meanPath Q₀ f n x k y| ≤ B :=
  abs_integral_le_of_bound hB

 
noncomputable def varPath (f : E → ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) : ℝ :=
  featureVariance (w.forecast Q₀ n x k y) f

theorem varPath_mem (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (k : ℕ) (y : ℕ → E) :
    0 ≤ w.varPath Q₀ f n x k y ∧ w.varPath Q₀ f n x k y ≤ B ^ 2 :=
  featureVariance_mem_of_bound hf hB

omit [IsProbabilityMeasure Q₀] in
theorem stronglyMeasurable_varPath (hf : Measurable f) (k : ℕ) :
    StronglyMeasurable[futureFiltration E x k] (w.varPath Q₀ f n x k) := by
  have hw : Measurable[futureFiltration E x k] (withStart x k : (ℕ → E) → _) :=
    Measurable.of_comap_le le_rfl
  have h1 : StronglyMeasurable fun z : History (Fin n → E) E k =>
      ∫ e, ‖f e‖ ^ 2 ∂(w.future Q₀ n k z) - ‖∫ e, f e ∂(w.future Q₀ n k z)‖ ^ 2 :=
    ((hf.stronglyMeasurable.norm.pow 2).integral_kernel (κ := w.future Q₀ n k)).sub
      ((hf.stronglyMeasurable.integral_kernel (κ := w.future Q₀ n k)).norm.pow 2)
  exact h1.comp_measurable hw

theorem memLp_of_bound {q : Measure E} [IsProbabilityMeasure q] (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) : MemLp f 2 q :=
  MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)

 
theorem integral_abs_meanPath_sub_le (hs : Summable fun k => w (n + k) ^ 2) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (k : ℕ) :
    ∫ y, |w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)| ∂(w.continuationLaw Q₀ n x) ≤
      B * √(w.tailSum n) := by
  have hi : MemLp f 2 (w.opinion Q₀ n x) := memLp_of_bound hf hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have h1 : MemLp (fun y => w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) 2
      (w.continuationLaw Q₀ n x) := (w.memLp_meanPath Q₀ n x hi k).sub (memLp_const _)
  have h2 := w.integral_meanPath_sub_sq Q₀ n x hf.stronglyMeasurable hi k
  simp only [Real.norm_eq_abs, sq_abs] at h2
  obtain ⟨h3, h4⟩ := featureVariance_mem_of_bound (q := w.opinion Q₀ n x) hf hB
  have h5 : 1 - ∏ j ∈ range k, (1 - w (n + j) ^ 2) ≤ w.tailSum n :=
    (w.one_sub_prod_le_sum n k).trans (hs.sum_le_tsum _ fun _ _ => sq_nonneg _)
  refine (integral_abs_le_sqrt h1 (A := B ^ 2 * w.tailSum n) ?_).trans (le_of_eq ?_)
  · rw [h2, mul_comm (B ^ 2)]
    exact mul_le_mul h5 h4 h3 (w.tailSum_nonneg n)
  · rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0]

 
theorem integral_abs_varPath_sub_le (hs : Summable fun k => w (n + k) ^ 2) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (k : ℕ) :
    ∫ y, |w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f|
      ∂(w.continuationLaw Q₀ n x) ≤ 3 * B ^ 2 * √(w.tailSum n) := by
  have hB2 (z : E) : |f z ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  have h1 := w.integral_abs_meanPath_sub_le Q₀ n x hs hf hB k
  have h2 := w.integral_abs_meanPath_sub_le Q₀ n x hs (hf.pow_const 2) hB2 k
  set c := ∫ z, f z ∂(w.opinion Q₀ n x) with hc
  set d := ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x) with hd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have hi1 : Integrable (fun y => |w.meanPath Q₀ f n x k y - c|) (w.continuationLaw Q₀ n x) :=
    (((w.memLp_meanPath Q₀ n x (memLp_of_bound hf hB) k).sub
      (memLp_const c)).integrable one_le_two).abs
  have hi2 : Integrable (fun y => |w.meanPath Q₀ (fun z => f z ^ 2) n x k y - d|)
      (w.continuationLaw Q₀ n x) :=
    (((w.memLp_meanPath Q₀ n x (memLp_of_bound (hf.pow_const 2) hB2) k).sub
      (memLp_const d)).integrable one_le_two).abs
  have h3 (y : ℕ → E) : |w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f| ≤
      |w.meanPath Q₀ (fun z => f z ^ 2) n x k y - d| + 2 * B * |w.meanPath Q₀ f n x k y - c| := by
    have h4 : w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f =
        (w.meanPath Q₀ (fun z => f z ^ 2) n x k y - d) -
          (w.meanPath Q₀ f n x k y + c) * (w.meanPath Q₀ f n x k y - c) := by
      rw [varPath, featureVariance_real_eq, featureVariance_real_eq, meanPath, meanPath, hc, hd]
      ring
    have h5 : |w.meanPath Q₀ f n x k y + c| ≤ 2 * B := by
      have h6 := w.abs_meanPath_le Q₀ n x hB k y
      have h7 : |c| ≤ B := abs_integral_le_of_bound hB
      linarith [abs_add_le (w.meanPath Q₀ f n x k y) c]
    rw [h4]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi2.add (hi1.const_mul (2 * B))) (ae_of_all _ h3)).trans ?_
  rw [integral_add' hi2 (hi1.const_mul (2 * B)), integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * B)]

section Row

variable {m : ℝ}



theorem martingaleRow (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hm : ∀ k, w (n + k) ≤ m)
    (hT : 0 < w.tailSum n) (K : ℕ) :
    MartingaleRow (w.continuationLaw Q₀ n x) (futureFiltration E x)
      (fun k y => (√(w.tailSum n))⁻¹ * (w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)))
      (fun k y => w (n + k) ^ 2 / w.tailSum n * w.varPath Q₀ f n x k y)
      ((√(w.tailSum n))⁻¹ * (m * (2 * B))) K := by
  have hi : MemLp f 2 (w.opinion Q₀ n x) := memLp_of_bound hf hB
  have hM := w.martingale_meanPath Q₀ n x hf.stronglyMeasurable hi
  have hr : 0 < √(w.tailSum n) := Real.sqrt_pos.2 hT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have hinc (k : ℕ) : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      (√(w.tailSum n))⁻¹ * (w.meanPath Q₀ f n x (k + 1) y - ∫ z, f z ∂(w.opinion Q₀ n x)) -
        (√(w.tailSum n))⁻¹ * (w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) =
      (√(w.tailSum n))⁻¹ * (w (n + k) * (f (y k) - w.meanPath Q₀ f n x k y)) := by
    filter_upwards [w.meanPath_succ Q₀ n x hf.stronglyMeasurable hi k] with y hy
    rw [hy, smul_eq_mul]
    ring
  refine ⟨ae_of_all _ fun y => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_,
    fun k _ => ?_⟩
  · rw [meanPath_zero, sub_self, mul_zero]
  · exact ((hM.stronglyMeasurable k).sub stronglyMeasurable_const).const_mul _
  · exact (w.stronglyMeasurable_varPath Q₀ n x hf k).const_mul _
  · filter_upwards [hinc k] with y hy
    rw [hy, abs_mul, abs_of_pos (inv_pos.2 hr), abs_mul, abs_of_nonneg (w.nonneg _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hm k) ?_ (abs_nonneg _)
      ((w.nonneg _).trans (hm k))) (inv_pos.2 hr).le
    linarith [abs_sub (f (y k)) (w.meanPath Q₀ f n x k y), hB (y k), w.abs_meanPath_le Q₀ n x hB k y]
  · have h1 : (fun y => (√(w.tailSum n))⁻¹ *
        (w.meanPath Q₀ f n x (k + 1) y - ∫ z, f z ∂(w.opinion Q₀ n x)) -
          (√(w.tailSum n))⁻¹ * (w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x))) =
        (√(w.tailSum n))⁻¹ • (w.meanPath Q₀ f n x (k + 1) - w.meanPath Q₀ f n x k) := by
      funext y
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [h1]
    have h2 := condExp_smul (μ := w.continuationLaw Q₀ n x) (√(w.tailSum n))⁻¹
      (w.meanPath Q₀ f n x (k + 1) - w.meanPath Q₀ f n x k) (futureFiltration E x k)
    have h3 := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (futureFiltration E x k)
    have h4 := hM.condExp_ae_eq k.le_succ
    have h5 := condExp_of_stronglyMeasurable ((futureFiltration E x).le k)
      (hM.stronglyMeasurable k) (hM.integrable k)
    filter_upwards [h2, h3, h4] with y h6 h7 h8
    rw [h6, Pi.smul_apply, h7, Pi.sub_apply, h8, h5, sub_self, smul_zero]
    rfl
  · obtain ⟨h1, -⟩ := w.integral_innovation_sq Q₀ n x hf.stronglyMeasurable hi k
    have hG : StronglyMeasurable fun p : History (Fin n → E) E k × E =>
        w (n + k) ^ 2 / w.tailSum n * (f p.2 - ∫ z, f z ∂(w.future Q₀ n k p.1)) ^ 2 :=
      ((w.stronglyMeasurable_next Q₀ n hf.stronglyMeasurable k).pow 2).const_mul _
    have hint : Integrable (fun y => w (n + k) ^ 2 / w.tailSum n *
        (f (y k) - w.meanPath Q₀ f n x k y) ^ 2) (w.continuationLaw Q₀ n x) :=
      h1.integrable_sq.const_mul _
    have h2 := condExp_next (w.future Q₀ n) x k hG hint
    have h3 : (fun y => ((√(w.tailSum n))⁻¹ *
        (w.meanPath Q₀ f n x (k + 1) y - ∫ z, f z ∂(w.opinion Q₀ n x)) -
          (√(w.tailSum n))⁻¹ * (w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x))) ^ 2)
        =ᵐ[w.continuationLaw Q₀ n x] fun y => w (n + k) ^ 2 / w.tailSum n *
          (f (y k) - w.meanPath Q₀ f n x k y) ^ 2 := by
      filter_upwards [hinc k] with y hy
      rw [hy, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hT.le]
      ring
    refine (condExp_congr_ae h3).trans (h2.trans ?_)
    filter_upwards [w.ae_memLp_forecast Q₀ n x hf.stronglyMeasurable hi k] with y hy
    change ∫ e, w (n + k) ^ 2 / w.tailSum n * (f e - w.meanPath Q₀ f n x k y) ^ 2
      ∂(w.forecast Q₀ n x k y) = _
    rw [integral_const_mul, varPath, featureVariance_eq hy]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl

 
theorem sum_varPath_le (hs : Summable fun k => w (n + k) ^ 2) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hT : 0 < w.tailSum n) (K : ℕ) (y : ℕ → E) :
    ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * w.varPath Q₀ f n x j y ≤ B ^ 2 := by
  have h1 : ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n ≤ 1 := by
    rw [← sum_div, div_le_one hT]
    exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _
  calc ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * w.varPath Q₀ f n x j y ≤
        ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * B ^ 2 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (w.varPath_mem Q₀ n x hf hB j y).2
          (div_nonneg (sq_nonneg _) hT.le)
    _ = (∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n) * B ^ 2 := by rw [sum_mul]
    _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
    _ = B ^ 2 := one_mul _

 
theorem integral_abs_sum_varPath_sub_le (hs : Summable fun k => w (n + k) ^ 2) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hT : 0 < w.tailSum n) {u : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B ^ 2) (K : ℕ) :
    ∫ y, |∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * w.varPath Q₀ f n x j y - u|
        ∂(w.continuationLaw Q₀ n x) ≤
      3 * B ^ 2 * √(w.tailSum n) + |featureVariance (w.opinion Q₀ n x) f - u| +
        B ^ 2 * (1 - (∑ j ∈ range K, w (n + j) ^ 2) / w.tailSum n) := by
  set V := featureVariance (w.opinion Q₀ n x) f with hV
  set A := (∑ j ∈ range K, w (n + j) ^ 2) / w.tailSum n with hA
  have hA' : A = ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n := by rw [hA, sum_div]
  have hA0 : 0 ≤ A := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hT.le
  have hA1 : A ≤ 1 := (div_le_one hT).2 (hs.sum_le_tsum _ fun _ _ => sq_nonneg _)
  have hvm (j : ℕ) : AEStronglyMeasurable (w.varPath Q₀ f n x j) (w.continuationLaw Q₀ n x) :=
    ((w.stronglyMeasurable_varPath Q₀ n x hf j).mono ((futureFiltration E x).le j)
      ).aestronglyMeasurable
  have hint (j : ℕ) : Integrable (fun y => |w.varPath Q₀ f n x j y - V|)
      (w.continuationLaw Q₀ n x) := by
    refine (Integrable.sub (Integrable.of_bound (hvm j) (B ^ 2) (ae_of_all _ fun y => ?_))
      (integrable_const V)).abs
    rw [Real.norm_eq_abs, abs_of_nonneg (w.varPath_mem Q₀ n x hf hB j y).1]
    exact (w.varPath_mem Q₀ n x hf hB j y).2
  have h1 (y : ℕ → E) : |∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * w.varPath Q₀ f n x j y - u| ≤
      ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * |w.varPath Q₀ f n x j y - V| +
        (|V - u| + B ^ 2 * (1 - A)) := by
    have h2 : ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * w.varPath Q₀ f n x j y - u =
        ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * (w.varPath Q₀ f n x j y - V) +
          (A * (V - u) - (1 - A) * u) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, ← hA']
      ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hT.le)]
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hA0]
        exact mul_le_of_le_one_left (abs_nonneg _) hA1
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hA1), abs_of_nonneg hu0, mul_comm]
        exact mul_le_mul_of_nonneg_right huB (sub_nonneg.2 hA1)
  have h3 : Integrable (fun y => ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n *
      |w.varPath Q₀ f n x j y - V|) (w.continuationLaw Q₀ n x) :=
    integrable_finsetSum _ fun j _ => (hint j).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (h3.add (integrable_const _)) (ae_of_all _ h1)).trans ?_
  rw [integral_add' h3 (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun j _ => (hint j).const_mul _, add_assoc]
  refine add_le_add ?_ le_rfl
  simp_rw [integral_const_mul]
  have hD : 0 ≤ 3 * B ^ 2 * √(w.tailSum n) := by positivity
  calc ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n *
        ∫ y, |w.varPath Q₀ f n x j y - V| ∂(w.continuationLaw Q₀ n x) ≤
        ∑ j ∈ range K, w (n + j) ^ 2 / w.tailSum n * (3 * B ^ 2 * √(w.tailSum n)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (w.integral_abs_varPath_sub_le Q₀ n x hs hf hB j) (div_nonneg (sq_nonneg _) hT.le)
    _ = A * (3 * B ^ 2 * √(w.tailSum n)) := by rw [← sum_mul, hA']
    _ ≤ 1 * (3 * B ^ 2 * √(w.tailSum n)) := mul_le_mul_of_nonneg_right hA1 hD
    _ = _ := one_mul _



noncomputable def stepError (t B T b δ : ℝ) : ℝ :=
  Real.exp (t ^ 2 / 2 * B ^ 2) * ((4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * B ^ 2 +
    t ^ 2 / 2 * (3 * B ^ 2 * √T + δ))



theorem norm_integral_cexp_terminal_sub_le (hs : Summable fun k => w (n + k) ^ 2)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hm : ∀ k, w (n + k) ≤ m) (hT : 0 < w.tailSum n)
    {Θ : (ℕ → E) → ℝ} (hΘ : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ f n x k y) atTop (𝓝 (Θ y)))
    {u : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B ^ 2) (t : ℝ) :
    ‖∫ y, Complex.exp ((t * ((√(w.tailSum n))⁻¹ *
          (Θ y - ∫ z, f z ∂(w.opinion Q₀ n x))) : ℝ) * Complex.I) ∂(w.continuationLaw Q₀ n x) -
        (Real.exp (-(t ^ 2 / 2 * u)) : ℂ)‖ ≤
      stepError t B (w.tailSum n) ((√(w.tailSum n))⁻¹ * (m * (2 * B)))
        |featureVariance (w.opinion Q₀ n x) f - u| := by
  set μ := w.continuationLaw Q₀ n x
  set c := ∫ z, f z ∂(w.opinion Q₀ n x) with hc
  set r := (√(w.tailSum n))⁻¹ with hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have hm0 : 0 ≤ m := (w.nonneg _).trans (hm 0)
  have hcont : Continuous fun z : ℝ => Complex.exp ((t * (r * (z - c)) : ℝ) * Complex.I) := by
    fun_prop
  have h1 : Tendsto (fun K : ℕ => ∫ y, Complex.exp
      ((t * (r * (w.meanPath Q₀ f n x K y - c)) : ℝ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ y, Complex.exp ((t * (r * (Θ y - c)) : ℝ) * Complex.I) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K => ?_)
      (integrable_const 1) (fun K => ae_of_all _ fun y => ?_) ?_
    · exact hcont.comp_aestronglyMeasurable
        (w.memLp_meanPath Q₀ n x (memLp_of_bound hf hB) K).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hΘ] with y hy
      exact (hcont.tendsto _).comp hy
  have h2 : Tendsto (fun K : ℕ => (∑ j ∈ range K, w (n + j) ^ 2) / w.tailSum n) atTop (𝓝 1) := by
    have h3 := hs.hasSum.tendsto_sum_nat.div_const (w.tailSum n)
    rwa [show ∑' k, w (n + k) ^ 2 = w.tailSum n from rfl, div_self hT.ne'] at h3
  have h3 : Tendsto (fun K : ℕ => Real.exp (t ^ 2 / 2 * B ^ 2) *
      ((4 * |t| ^ 3 * (r * (m * (2 * B))) + t ^ 4 * (r * (m * (2 * B))) ^ 2 / 4) * B ^ 2 +
        t ^ 2 / 2 * (3 * B ^ 2 * √(w.tailSum n) + |featureVariance (w.opinion Q₀ n x) f - u| +
          B ^ 2 * (1 - (∑ j ∈ range K, w (n + j) ^ 2) / w.tailSum n)))) atTop
      (𝓝 (stepError t B (w.tailSum n) (r * (m * (2 * B)))
        |featureVariance (w.opinion Q₀ n x) f - u|)) := by
    have h4 := ((((h2.const_sub 1).const_mul (B ^ 2)).const_add
      (3 * B ^ 2 * √(w.tailSum n) + |featureVariance (w.opinion Q₀ n x) f - u|)).const_mul
        (t ^ 2 / 2)).const_add
          ((4 * |t| ^ 3 * (r * (m * (2 * B))) + t ^ 4 * (r * (m * (2 * B))) ^ 2 / 4) * B ^ 2)
    have h5 := h4.const_mul (Real.exp (t ^ 2 / 2 * B ^ 2))
    rwa [sub_self, mul_zero, add_zero] at h5
  refine le_of_tendsto_of_tendsto' (h1.sub_const _).norm h3 fun K => ?_
  have h4 := (w.martingaleRow Q₀ n x hf hB hm hT K).norm_integral_cexp_sub_le (by positivity)
    (M := B ^ 2) (ae_of_all _ fun y => w.sum_varPath_le Q₀ n x hs hf hB hT K y) hu0 huB t
  refine h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left
    (w.integral_abs_sum_varPath_sub_le Q₀ n x hs hf hB hT hu0 huB K) (by positivity)

end Row

end StepWeights

end CovarianceLoss.SpectralCollapse
