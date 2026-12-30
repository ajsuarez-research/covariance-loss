import CovarianceLoss.GaussianInterval.CrimaldiTheorem
import CovarianceLoss.SpectralCollapse.WorkingPathLimit













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open scoped ENNReal NNReal Topology

universe u

 
theorem tendsto_eLpNorm_one_of_dominated {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {g W : Ω → ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hW : Integrable W μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ W ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => eLpNorm (F n - g) 1 μ) atTop (𝓝 0) := by
  have hg := aestronglyMeasurable_of_tendsto_ae atTop hF hlim
  have h1 := tendsto_lintegral_norm_of_dominated_convergence hF hW.hasFiniteIntegral hb hlim
  refine h1.congr fun n => ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((hF n).sub hg)]
  refine lintegral_congr fun ω => ?_
  rw [Pi.sub_apply, ofReal_norm]

namespace StepPath

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (n : ℕ) (x : Fin n → E) {f : E → ℝ} {B C τ : ℝ}

 
theorem summable_increment_sq (hC : ∀ i, w i ≤ C / (i + 1)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (y : ℕ → E) :
    Summable fun k => (w.meanPath Q₀ f n x k y - w.meanPath Q₀ f n x (k + 1) y) ^ 2 := by
  have hC0 : 0 ≤ C := by simpa using (w.nonneg 0).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (StepWeights.abs_integral_le_of_bound (q := Q₀) hB)
  have h1 : Summable fun k : ℕ => (C * (2 * B)) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine h1.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  have h2 : |w.meanPath Q₀ f n x k y - w.meanPath Q₀ f n x (k + 1) y| ≤
      C * (2 * B) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    rw [abs_sub_comm, w.meanPath_succ_of_bound Q₀ n x hf hB, abs_mul, abs_of_nonneg (w.nonneg _)]
    have h3 : |f (y k) - w.meanPath Q₀ f n x k y| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hB (y k), w.abs_meanPath_le Q₀ n x hB k y])
    have h4 : w (n + k) ≤ C * (1 / ((k + 1 : ℕ) : ℝ)) := by
      refine (hC _).trans ?_
      rw [mul_one_div]
      refine div_le_div_of_nonneg_left hC0 (by positivity) ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc w (n + k) * |f (y k) - w.meanPath Q₀ f n x k y|
        ≤ C * (1 / ((k + 1 : ℕ) : ℝ)) * (2 * B) :=
          mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
      _ = C * (2 * B) * (1 / ((k + 1 : ℕ) : ℝ)) := by ring
  rw [← sq_abs, ← one_div_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

 
theorem mul_tsum_ofReal_eq (hC : ∀ i, w i ≤ C / (i + 1)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (y : ℕ → E) (r K : ℕ) :
    (r : ℝ≥0∞) * ∑' k, ENNReal.ofReal
        ((w.meanPath Q₀ f n x (K + k) y - w.meanPath Q₀ f n x (K + k + 1) y) ^ 2) =
      ENNReal.ofReal ((r : ℝ) * ∑' k,
        (w.meanPath Q₀ f n x (K + k + 1) y - w.meanPath Q₀ f n x (K + k) y) ^ 2) := by
  have h1 : Summable fun k =>
      (w.meanPath Q₀ f n x (K + k) y - w.meanPath Q₀ f n x (K + k + 1) y) ^ 2 :=
    ((summable_nat_add_iff K).2 (summable_increment_sq w Q₀ n x hC hf hB y)).congr fun k => by
      rw [add_comm k K]
  have h2 : ∑' k, (w.meanPath Q₀ f n x (K + k + 1) y - w.meanPath Q₀ f n x (K + k) y) ^ 2 =
      ∑' k, (w.meanPath Q₀ f n x (K + k) y - w.meanPath Q₀ f n x (K + k + 1) y) ^ 2 :=
    tsum_congr fun k => by ring
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_natCast, h2,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1]

section Limits

variable {θ V : (ℕ → E) → ℝ}

 
theorem tendsto_eLpNorm_meanPath (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hθ : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ f n x k y) atTop (𝓝 (θ y))) :
    Integrable θ (w.continuationLaw Q₀ n x) ∧ Tendsto (fun k =>
      eLpNorm (w.meanPath Q₀ f n x k - θ) 1 (w.continuationLaw Q₀ n x)) atTop (𝓝 0) := by
  have h1 (k : ℕ) :=
    (w.memLp_meanPath Q₀ n x (StepWeights.memLp_of_bound hf hB) k).aestronglyMeasurable
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop h1 hθ) B ?_, ?_⟩
  · filter_upwards [hθ] with y hy
    exact le_of_tendsto' hy.norm fun k => w.abs_meanPath_le Q₀ n x hB k y
  · exact tendsto_eLpNorm_one_of_dominated h1 (integrable_const B)
      (fun k => ae_of_all _ fun y => w.abs_meanPath_le Q₀ n x hB k y) hθ






theorem convergesConditionally_workingPath (x : Fin 0 → E) (hC : ∀ i, w i ≤ C / (i + 1))
    (hτ0 : 0 ≤ τ) (hτ : Tendsto (fun m : ℕ => (m : ℝ) * w.tailSum m) atTop (𝓝 τ))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hθ : ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun k => w.meanPath Q₀ f 0 x k y) atTop (𝓝 (θ y)))
    (hV : ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun k => w.varPath Q₀ f 0 x k y) atTop (𝓝 (V y))) :
    ConvergesConditionally (w.continuationLaw Q₀ 0 x) (fun k => futureFiltration E x k)
      (fun (k : ℕ) y => √(k : ℝ) * (w.meanPath Q₀ f 0 x k y - θ y))
        (randomNormal 0 fun y => τ * V y) := by
  have hrv := w.realized_variation Q₀ 0 x hC hτ hf hB
  obtain ⟨hθi, hθ1⟩ := tendsto_eLpNorm_meanPath w Q₀ 0 x hf hB hθ
  refine crimaldi_martingale
    (w.martingale_meanPath Q₀ 0 x hf.stronglyMeasurable (StepWeights.memLp_of_bound hf hB)) hθi hθ1
      ?_ ?_ ?_
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * B * C)) ?_
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2 * B * C)) ?_).trans (by simp)
    filter_upwards [hrv] with y ⟨_, _, _, _, h1⟩
    refine iSup_le fun k => ENNReal.ofReal_le_ofReal (le_trans ?_ (h1 k))
    rw [abs_sub_comm]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
    push_cast
    linarith
  · filter_upwards [hV] with y hy
    exact mul_nonneg hτ0 (ge_of_tendsto' hy fun k => (w.varPath_mem Q₀ 0 x hf hB k y).1)
  · filter_upwards [hrv, hV] with y ⟨V', h1, _, h2, _⟩ h3
    rw [tendsto_nhds_unique h1 h3] at h2
    simp only [mul_tsum_ofReal_eq w Q₀ 0 x hC hf hB]
    refine (ENNReal.tendsto_ofReal h2).congr fun K => ?_
    rw [zero_add]



theorem convergesConditionally_continuation (hC : ∀ i, w i ≤ C / (i + 1)) (hτ0 : 0 ≤ τ)
    (hτ : Tendsto (fun m : ℕ => (m : ℝ) * w.tailSum m) atTop (𝓝 τ))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hθ : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ f n x k y) atTop (𝓝 (θ y)))
    (hV : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.varPath Q₀ f n x k y) atTop (𝓝 (V y))) :
    ConvergesConditionally (w.continuationLaw Q₀ n x) (fun k => futureFiltration E x k)
      (fun k y => √((n + k : ℕ) : ℝ) * (w.meanPath Q₀ f n x k y - θ y))
        (randomNormal 0 fun y => τ * V y) := by
  have hrv := w.realized_variation Q₀ n x hC hτ hf hB
  obtain ⟨hθi, hθ1⟩ := tendsto_eLpNorm_meanPath w Q₀ n x hf hB hθ
  have hC0 : 0 ≤ C := by simpa using (w.nonneg 0).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (StepWeights.abs_integral_le_of_bound (q := Q₀) hB)
  have hbd (k j : ℕ) (y : ℕ → E) : |√((n + k : ℕ) : ℝ) *
      (w.meanPath Q₀ f n x (k + j) y - w.meanPath Q₀ f n x (k + j + 1) y)| ≤
        C * (2 * B) / √((n + k + 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (n + k + 1 : ℕ) := by positivity
    have h2 : |w.meanPath Q₀ f n x (k + j) y - w.meanPath Q₀ f n x (k + j + 1) y| ≤
        C / (n + k + 1 : ℕ) * (2 * B) := by
      rw [abs_sub_comm, w.meanPath_succ_of_bound Q₀ n x hf hB, abs_mul, abs_of_nonneg (w.nonneg _)]
      refine mul_le_mul ((hC _).trans (div_le_div_of_nonneg_left hC0 h1 ?_)) ?_ (abs_nonneg _)
        (by positivity)
      · push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      · exact (abs_sub _ _).trans
          (by linarith [hB (y (k + j)), w.abs_meanPath_le Q₀ n x hB (k + j) y])
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ (Real.sqrt_pos.2 h1)]
    have h3 : √((n + k : ℕ) : ℝ) * √((n + k + 1 : ℕ) : ℝ) ≤ (n + k + 1 : ℕ) := by
      refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)).trans
        (le_of_eq (Real.mul_self_sqrt h1.le))
      push_cast
      linarith
    calc √((n + k : ℕ) : ℝ) *
          |w.meanPath Q₀ f n x (k + j) y - w.meanPath Q₀ f n x (k + j + 1) y| *
            √((n + k + 1 : ℕ) : ℝ)
        = √((n + k : ℕ) : ℝ) * √((n + k + 1 : ℕ) : ℝ) *
          |w.meanPath Q₀ f n x (k + j) y - w.meanPath Q₀ f n x (k + j + 1) y| := by ring
      _ ≤ (n + k + 1 : ℕ) * (C / (n + k + 1 : ℕ) * (2 * B)) :=
          mul_le_mul h3 h2 (abs_nonneg _) h1.le
      _ = C * (2 * B) := by field_simp
  have hlim : Tendsto (fun k : ℕ => C * (2 * B) / √((n + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => ?_) tendsto_id)))
    change k ≤ n + k + 1
    lia
  refine convergesConditionally_martingale_tail (W := fun _ => C * (2 * B))
    (w.martingale_meanPath Q₀ n x hf.stronglyMeasurable (StepWeights.memLp_of_bound hf hB)) hθi hθ1
    (integrable_const _) ?_ ?_ ?_ ?_
  · refine ae_of_all _ fun y k j => (hbd k j y).trans (div_le_self (by positivity) ?_)
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.le_add_left 1 (n + k)
  · refine ae_of_all _ fun y => squeeze_zero (fun k => Real.iSup_nonneg fun j => abs_nonneg _)
      (fun k => ciSup_le fun j => hbd k j y) hlim
  · filter_upwards [hV] with y hy
    exact mul_nonneg hτ0 (ge_of_tendsto' hy fun k => (w.varPath_mem Q₀ n x hf hB k y).1)
  · filter_upwards [hrv, hV] with y ⟨V', h1, _, h2, _⟩ h3
    rw [tendsto_nhds_unique h1 h3] at h2
    refine (ENNReal.tendsto_ofReal h2).congr fun K => ?_
    rw [← mul_tsum_ofReal_eq w Q₀ n x hC hf hB, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]

end Limits



theorem exists_limits (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ∃ θ V : (ℕ → E) → ℝ,
      (∀ᵐ y ∂(w.continuationLaw Q₀ n x),
        Tendsto (fun k => w.meanPath Q₀ f n x k y) atTop (𝓝 (θ y))) ∧
      ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
        Tendsto (fun k => w.varPath Q₀ f n x k y) atTop (𝓝 (V y)) := by
  obtain ⟨θ, -, -, h1, -⟩ :=
    w.exists_terminal Q₀ n x hf.stronglyMeasurable (StepWeights.memLp_of_bound hf hB)
  refine ⟨θ, fun y => limsup (fun k => w.varPath Q₀ f n x k y) atTop, h1, ?_⟩
  filter_upwards [w.ae_exists_limit_varPath Q₀ n x hf hB] with y ⟨V, hV⟩
  rwa [hV.limsup_eq]




theorem freeze_convergesConditionally {a : ℝ} (ha : 0 < a) (x : Fin 0 → E) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) {θ V : (ℕ → E) → ℝ}
    (hθ : ∀ᵐ y ∂((StepWeights.ofRefresh ha.le freeze freeze_nonneg
      freeze_le_one).continuationLaw Q₀ 0 x), Tendsto (fun k => (StepWeights.ofRefresh ha.le freeze
        freeze_nonneg freeze_le_one).meanPath Q₀ f 0 x k y) atTop (𝓝 (θ y)))
    (hV : ∀ᵐ y ∂((StepWeights.ofRefresh ha.le freeze freeze_nonneg
      freeze_le_one).continuationLaw Q₀ 0 x), Tendsto (fun k => (StepWeights.ofRefresh ha.le freeze
        freeze_nonneg freeze_le_one).varPath Q₀ f 0 x k y) atTop (𝓝 (V y))) :
    ConvergesConditionally ((StepWeights.ofRefresh ha.le freeze freeze_nonneg
      freeze_le_one).continuationLaw Q₀ 0 x) (fun k => futureFiltration E x k)
        (fun (k : ℕ) y => √(k : ℝ) * ((StepWeights.ofRefresh ha.le freeze freeze_nonneg
          freeze_le_one).meanPath Q₀ f 0 x k y - θ y)) (randomNormal 0 V) := by
  have h1 := convergesConditionally_workingPath _ Q₀ x
    (ofRefresh_le_harmonic ha.le freeze_nonneg freeze_le_one) zero_le_one
      (StepWeights.tendsto_freeze_tailSum ha) hf hB hθ hV
  simpa only [one_mul] using h1

end StepPath

end CovarianceLoss.GaussianInterval
