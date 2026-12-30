import CovarianceLoss.SpectralCollapse.FreezeSchedule
import CovarianceLoss.SpectralCollapse.StepLimit














namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Deterministic

 
theorem tendsto_mul_tsum_tail {c : ℕ → ℝ} (hc : Summable c) {S : ℝ}
    (hS : Tendsto (fun K => ∑ k ∈ range K, ((k : ℝ) + 1) * c k) atTop (𝓝 S)) :
    Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, c (K + k)) atTop (𝓝 0) := by
  set R : ℕ → ℝ := fun j => ∑ k ∈ range j, ((k : ℝ) + 1) * c k - S with hR
  have hR0 : Tendsto R atTop (𝓝 0) := by simpa using hS.sub_const S
  have hstep (j : ℕ) : c j = (R (j + 1) - R j) / (j + 1) := by
    have h1 : (j + 1 : ℝ) ≠ 0 := by positivity
    simp only [hR, sum_range_succ]
    field_simp
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hR0 (ε / 4) (by positivity)
  refine ⟨N, fun K hK => ?_⟩
  have hb (j : ℕ) (hj : K ≤ j) : |R j| ≤ ε / 4 := by
    have h1 := hN j (hK.trans hj)
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le
  have hG (L : ℕ) : |∑ k ∈ range L, c (K + k) - R (K + L) / (K + L + 1)| ≤
      ε / 4 * (2 / (K + 1) - 1 / (K + L + 1)) := by
    induction L with
    | zero =>
      have h1 : (0 : ℝ) < K + 1 := by positivity
      have h2 : (2 : ℝ) / (K + 1) - 1 / (K + 1) = 1 / (K + 1) := by ring
      simp only [range_zero, sum_empty, Nat.cast_zero, add_zero, zero_sub, abs_neg]
      rw [h2, abs_div, abs_of_pos h1, mul_one_div]
      exact div_le_div_of_nonneg_right (hb K le_rfl) h1.le
    | succ L ih =>
      have h1 : (0 : ℝ) < K + L + 1 := by positivity
      have h2 : (0 : ℝ) < K + L + 2 := by positivity
      have h3 : 0 ≤ 1 / (K + L + 1 : ℝ) - 1 / (K + L + 2) :=
        sub_nonneg.2 (one_div_le_one_div_of_le h1 (by linarith))
      have h4 : ∑ k ∈ range (L + 1), c (K + k) - R (K + (L + 1)) / (K + (L + 1 : ℕ) + 1) =
          (∑ k ∈ range L, c (K + k) - R (K + L) / (K + L + 1)) +
            R (K + (L + 1)) * (1 / (K + L + 1) - 1 / (K + L + 2)) := by
        rw [sum_range_succ, hstep (K + L), ← add_assoc K L 1]
        push_cast
        rw [show (K + (L + 1) + 1 : ℝ) = K + L + 2 by ring]
        field_simp
        ring
      rw [h4]
      refine (abs_add_le _ _).trans ((add_le_add ih (le_of_eq (abs_mul _ _))).trans ?_)
      rw [abs_of_nonneg h3]
      have h5 := mul_le_mul_of_nonneg_right (hb (K + (L + 1)) (by lia)) h3
      push_cast
      rw [show (K + (L + 1) + 1 : ℝ) = K + L + 2 by ring]
      linarith
  have hA (L : ℕ) : |∑ k ∈ range L, c (K + k)| ≤ ε / 2 / (K + 1) := by
    have h1 : (0 : ℝ) < K + L + 1 := by positivity
    have h2 : |R (K + L) / (K + L + 1)| ≤ ε / 4 * (1 / (K + L + 1)) := by
      rw [abs_div, abs_of_pos h1, mul_one_div]
      exact div_le_div_of_nonneg_right (hb _ (by lia)) h1.le
    have h3 := abs_add_le (∑ k ∈ range L, c (K + k) - R (K + L) / (K + L + 1))
      (R (K + L) / (K + L + 1))
    rw [sub_add_cancel] at h3
    have h4 : ε / 2 / (K + 1) = ε / 4 * (2 / (K + 1)) := by ring
    rw [h4]
    linarith [hG L]
  have hs : Summable fun k => c (K + k) :=
    ((summable_nat_add_iff K).2 hc).congr fun k => by rw [add_comm]
  have hlim : |∑' k, c (K + k)| ≤ ε / 2 / (K + 1) :=
    le_of_tendsto' hs.hasSum.tendsto_sum_nat.abs hA
  rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast]
  have h1 : (0 : ℝ) < K + 1 := by positivity
  calc (K : ℝ) * |∑' k, c (K + k)| ≤ K * (ε / 2 / (K + 1)) := by gcongr
    _ = ε / 2 * (K / (K + 1)) := by ring
    _ ≤ ε / 2 * 1 := by
      refine mul_le_mul_of_nonneg_left ((div_le_one h1).2 (by linarith)) (by positivity)
    _ < ε := by linarith

 
theorem tendsto_mul_tsum_weighted {p V : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp : Summable p) {τ L : ℝ}
    (hτ : Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, p (K + k)) atTop (𝓝 τ))
    (hV : Tendsto V atTop (𝓝 L)) :
    Summable (fun k => p k * V k) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, p (K + k) * V (K + k)) atTop (𝓝 (τ * L)) := by
  have hs : Summable fun k => p k * V k := by
    refine summable_of_isBigO_nat hp ?_
    simpa using (Asymptotics.isBigO_refl p atTop).mul (hV.isBigO_one ℝ)
  have hshift {c : ℕ → ℝ} (hc : Summable c) (K : ℕ) : Summable fun k => c (K + k) :=
    ((summable_nat_add_iff K).2 hc).congr fun k => by rw [add_comm]
  refine ⟨hs, ?_⟩
  have hdiff : Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, p (K + k) * (V (K + k) - L)) atTop
      (𝓝 0) := by
    have hτ0 : 0 ≤ τ := ge_of_tendsto' hτ fun K =>
      mul_nonneg K.cast_nonneg (tsum_nonneg fun _ => hp0 _)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hV (ε / (2 * (τ + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hτ.eventually_le_const (lt_add_one τ))
    refine ⟨max N₁ N₂, fun K hK => ?_⟩
    have h1 (k : ℕ) : |p (K + k) * (V (K + k) - L)| ≤ ε / (2 * (τ + 1)) * p (K + k) := by
      have h2 := hN₁ (K + k) (by have := (le_max_left N₁ N₂).trans hK; lia)
      rw [Real.dist_eq] at h2
      rw [abs_mul, abs_of_nonneg (hp0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right h2.le (hp0 _)
    have h3 : |∑' k, p (K + k) * (V (K + k) - L)| ≤ ε / (2 * (τ + 1)) * ∑' k, p (K + k) := by
      rw [← tsum_mul_left]
      have h4 : Summable fun k => ε / (2 * (τ + 1)) * p (K + k) := (hshift hp K).mul_left _
      have h5 := norm_tsum_le_tsum_norm (f := fun k => p (K + k) * (V (K + k) - L))
        (h4.of_nonneg_of_le (fun _ => norm_nonneg _) h1)
      exact h5.trans ((h4.of_nonneg_of_le (fun _ => norm_nonneg _) h1).tsum_le_tsum h1 h4)
    rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast]
    calc (K : ℝ) * |∑' k, p (K + k) * (V (K + k) - L)|
        ≤ K * (ε / (2 * (τ + 1)) * ∑' k, p (K + k)) := by gcongr
      _ = ε / (2 * (τ + 1)) * (K * ∑' k, p (K + k)) := by ring
      _ ≤ ε / (2 * (τ + 1)) * (τ + 1) :=
          mul_le_mul_of_nonneg_left (hN₂ K ((le_max_right _ _).trans hK)) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have h1 := hdiff.add (hτ.mul_const L)
  rw [zero_add] at h1
  refine h1.congr fun K => ?_
  have h2 : ∑' k, p (K + k) * (V (K + k) - L) =
      ∑' k, p (K + k) * V (K + k) - (∑' k, p (K + k)) * L := by
    rw [← tsum_mul_right, ← (hshift hs K).tsum_sub ((hshift hp K).mul_right L)]
    exact tsum_congr fun k => by ring
  rw [h2]
  ring

end Deterministic

namespace StepWeights

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (n : ℕ) (x : Fin n → E) {f : E → ℝ} {B : ℝ}

 
theorem meanPath_succ_of_bound (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (k : ℕ) (y : ℕ → E) :
    w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y =
      w (n + k) * (f (y k) - w.meanPath Q₀ f n x k y) := by
  rw [meanPath, forecast_succ, integral_mixDirac (w.nonneg _) (w.le_one _) hf.stronglyMeasurable
    ((memLp_of_bound hf hB).integrable one_le_two), meanPath, smul_eq_mul, smul_eq_mul]
  ring

 
theorem condExp_innovation_sq (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (k : ℕ) :
    (w.continuationLaw Q₀ n x)[fun y => (f (y k) - w.meanPath Q₀ f n x k y) ^ 2 -
      w.varPath Q₀ f n x k y | futureFiltration E x k] =ᵐ[w.continuationLaw Q₀ n x] 0 := by
  have hG : StronglyMeasurable fun p : History (Fin n → E) E k × E =>
      (f p.2 - ∫ z, f z ∂(w.future Q₀ n k p.1)) ^ 2 -
        featureVariance (w.future Q₀ n k p.1) f := by
    refine ((w.stronglyMeasurable_next Q₀ n hf.stronglyMeasurable k).pow 2).sub ?_
    have h1 : StronglyMeasurable fun z : History (Fin n → E) E k =>
        ∫ e, ‖f e‖ ^ 2 ∂(w.future Q₀ n k z) - ‖∫ e, f e ∂(w.future Q₀ n k z)‖ ^ 2 :=
      ((hf.stronglyMeasurable.norm.pow 2).integral_kernel (κ := w.future Q₀ n k)).sub
        ((hf.stronglyMeasurable.integral_kernel (κ := w.future Q₀ n k)).norm.pow 2)
    exact h1.comp_measurable measurable_fst
  have hbound (p : History (Fin n → E) E k × E) :
      ‖(f p.2 - ∫ z, f z ∂(w.future Q₀ n k p.1)) ^ 2 - featureVariance (w.future Q₀ n k p.1) f‖ ≤
        (2 * B) ^ 2 + B ^ 2 := by
    have h1 : |f p.2 - ∫ z, f z ∂(w.future Q₀ n k p.1)| ≤ 2 * B :=
      (abs_sub _ _).trans (by
        linarith [hB p.2, abs_integral_le_of_bound (q := w.future Q₀ n k p.1) hB])
    have h2 := featureVariance_mem_of_bound (q := w.future Q₀ n k p.1) hf hB
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [Real.norm_eq_abs, abs_of_nonneg h2.1]
      exact h2.2
  have hi : Integrable (fun y : ℕ → E => (f (y k) - w.meanPath Q₀ f n x k y) ^ 2 -
      w.varPath Q₀ f n x k y) (w.continuationLaw Q₀ n x) :=
    Integrable.of_bound (hG.comp_measurable
      ((measurable_withStart x k).prodMk (measurable_pi_apply k))).aestronglyMeasurable
        ((2 * B) ^ 2 + B ^ 2) (ae_of_all _ fun y => hbound (withStart x k y, y k))
  refine (condExp_next (w.future Q₀ n) x k hG hi).trans (ae_of_all _ fun y => ?_)
  change ∫ e, ((f e - w.meanPath Q₀ f n x k y) ^ 2 - featureVariance (w.forecast Q₀ n x k y) f)
    ∂(w.forecast Q₀ n x k y) = 0
  have hm : MemLp f 2 (w.forecast Q₀ n x k y) := memLp_of_bound hf hB
  have h1 : Integrable (fun e => (f e - w.meanPath Q₀ f n x k y) ^ 2) (w.forecast Q₀ n x k y) :=
    (hm.sub (memLp_const _)).integrable_sq
  rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
    featureVariance_eq hm, meanPath]
  simp only [Real.norm_eq_abs, sq_abs, sub_self]

 
theorem ae_exists_limit_varPath (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ V : ℝ,
      Tendsto (fun k => w.varPath Q₀ f n x k y) atTop (𝓝 V) := by
  have hB2 (z : E) : |f z ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  obtain ⟨Θ₁, -, -, h1, -⟩ := w.exists_terminal Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB)
  obtain ⟨Θ₂, -, -, h2, -⟩ := w.exists_terminal Q₀ n x (hf.pow_const 2).stronglyMeasurable
    (memLp_of_bound (hf.pow_const 2) hB2)
  filter_upwards [h1, h2] with y hy1 hy2
  refine ⟨Θ₂ y - Θ₁ y ^ 2, (hy2.sub (hy1.pow 2)).congr fun k => ?_⟩
  rw [varPath, featureVariance_real_eq, meanPath, meanPath]

variable {C : ℝ}



noncomputable def compensated (f : E → ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) : ℝ :=
  ((k : ℝ) + 1) * ((w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y) ^ 2 -
    w (n + k) ^ 2 * w.varPath Q₀ f n x k y)

theorem compensated_eq (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (k : ℕ) (y : ℕ → E) :
    w.compensated Q₀ f n x k y = ((k : ℝ) + 1) * w (n + k) ^ 2 *
      ((f (y k) - w.meanPath Q₀ f n x k y) ^ 2 - w.varPath Q₀ f n x k y) := by
  rw [compensated, w.meanPath_succ_of_bound Q₀ n x hf hB]
  ring

theorem abs_compensated_le (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hC : ∀ i, w i ≤ C / (i + 1)) (k : ℕ) (y : ℕ → E) :
    |w.compensated Q₀ f n x k y| ≤ 5 * (C ^ 2 * B ^ 2) / (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hC0 : 0 ≤ C := by simpa using (w.nonneg 0).trans (hC 0)
  have h1 : w (n + k) ≤ C / (k + 1) := by
    refine (hC _).trans (div_le_div_of_nonneg_left hC0 hk ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : ((k : ℝ) + 1) * w (n + k) ^ 2 ≤ C ^ 2 / (k + 1) := by
    have h3 := pow_le_pow_left₀ (w.nonneg _) h1 2
    calc ((k : ℝ) + 1) * w (n + k) ^ 2 ≤ (k + 1) * (C / (k + 1)) ^ 2 := by gcongr
      _ = C ^ 2 / (k + 1) := by field_simp
  have h3 : |f (y k) - w.meanPath Q₀ f n x k y| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB (y k), w.abs_meanPath_le Q₀ n x hB k y])
  have h4 := w.varPath_mem Q₀ n x hf hB k y
  have h5 : |(f (y k) - w.meanPath Q₀ f n x k y) ^ 2 - w.varPath Q₀ f n x k y| ≤ 5 * B ^ 2 := by
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h6
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f (y k) - w.meanPath Q₀ f n x k y), sq_nonneg B]
  rw [w.compensated_eq Q₀ n x hf hB, abs_mul, abs_of_nonneg (mul_nonneg hk.le (sq_nonneg _))]
  calc ((k : ℝ) + 1) * w (n + k) ^ 2 *
        |(f (y k) - w.meanPath Q₀ f n x k y) ^ 2 - w.varPath Q₀ f n x k y|
      ≤ C ^ 2 / (k + 1) * (5 * B ^ 2) := mul_le_mul h2 h5 (abs_nonneg _) (by positivity)
    _ = 5 * (C ^ 2 * B ^ 2) / (k + 1) := by ring



theorem ae_exists_limit_compensated (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hC : ∀ i, w i ≤ C / (i + 1)) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ S : ℝ,
      Tendsto (fun K => ∑ k ∈ range K, w.compensated Q₀ f n x k y) atTop (𝓝 S) := by
  set μ := w.continuationLaw Q₀ n x with hμ
  set N : ℕ → (ℕ → E) → ℝ := fun K y => ∑ k ∈ range K, w.compensated Q₀ f n x k y with hN
  set D := 5 * (C ^ 2 * B ^ 2) with hD
  have hmart := w.martingale_meanPath Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB)
  have hξm (k : ℕ) : StronglyMeasurable[futureFiltration E x (k + 1)]
      (w.compensated Q₀ f n x k) := by
    have h1 := hmart.stronglyAdapted (k + 1)
    have h2 := (hmart.stronglyAdapted k).mono ((futureFiltration E x).mono k.le_succ)
    have h3 := (w.stronglyMeasurable_varPath Q₀ n x hf k).mono
      ((futureFiltration E x).mono k.le_succ)
    exact (((h1.sub h2).pow 2).sub (h3.const_mul _)).const_mul _
  have hξb (k : ℕ) (y : ℕ → E) : ‖w.compensated Q₀ f n x k y‖ ≤ D / (k + 1) := by
    rw [Real.norm_eq_abs]
    exact w.abs_compensated_le Q₀ n x hf hB hC k y
  have hξL (k : ℕ) (p : ℝ≥0∞) : MemLp (w.compensated Q₀ f n x k) p μ :=
    MemLp.of_bound ((hξm k).mono ((futureFiltration E x).le _)).aestronglyMeasurable (D / (k + 1))
      (ae_of_all _ (hξb k))
  have hNm (K : ℕ) : StronglyMeasurable[futureFiltration E x K] (N K) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
    exact (hξm k).mono ((futureFiltration E x).mono (Nat.succ_le_of_lt (mem_range.1 hk)))
  have hNL (K : ℕ) : MemLp (N K) 2 μ := memLp_finsetSum _ fun k _ => hξL k 2
  have hsub (K : ℕ) : N (K + 1) - N K = w.compensated Q₀ f n x K := by
    funext y
    simp only [hN, Pi.sub_apply, sum_range_succ, add_sub_cancel_left]
  have hNM : Martingale N (futureFiltration E x) μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hNm (fun K => (hNL K).integrable one_le_two)
      fun K => ?_
    have h1 : N (K + 1) - N K = (((K : ℝ) + 1) * w (n + K) ^ 2) • fun y =>
        (f (y K) - w.meanPath Q₀ f n x K y) ^ 2 - w.varPath Q₀ f n x K y := by
      rw [hsub]
      funext y
      rw [w.compensated_eq Q₀ n x hf hB, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [w.condExp_innovation_sq Q₀ n x hf hB K] with y hy
    rw [Pi.smul_apply, hy, Pi.zero_apply, smul_zero]
  have hsum : Summable fun k : ℕ => (D / ((k : ℝ) + 1)) ^ 2 := by
    have h1 := ((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left (D ^ 2)
    refine h1.congr fun k => ?_
    push_cast
    rw [div_pow, mul_one_div]
  have hbound (K : ℕ) : ∫ y, ‖N K y‖ ^ 2 ∂μ ≤ ∑ k ∈ range K, (D / ((k : ℝ) + 1)) ^ 2 := by
    induction K with
    | zero => simp [hN]
    | succ K ih =>
      have h1 := integral_norm_sq_sub_of_le hNM hNL K.le_succ
      have h2 : ∫ y, ‖N (K + 1) y - N K y‖ ^ 2 ∂μ ≤ (D / ((K : ℝ) + 1)) ^ 2 := by
        have h3 (y : ℕ → E) : ‖N (K + 1) y - N K y‖ ^ 2 ≤ (D / ((K : ℝ) + 1)) ^ 2 := by
          have h4 := congrFun (hsub K) y
          rw [Pi.sub_apply] at h4
          rw [h4]
          exact pow_le_pow_left₀ (norm_nonneg _) (hξb K y) 2
        have h5 := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun y => sq_nonneg _)
          (integrable_const ((D / ((K : ℝ) + 1)) ^ 2)) (ae_of_all _ h3)
        rwa [integral_const, probReal_univ, one_smul] at h5
      rw [sum_range_succ]
      linarith
  obtain ⟨T, -, -, hT, -⟩ := exists_limit_of_integral_norm_sq_le hNM hNL
    (C := ∑' k : ℕ, (D / ((k : ℝ) + 1)) ^ 2)
    fun K => (hbound K).trans (hsum.sum_le_tsum _ fun _ _ => sq_nonneg _)
  filter_upwards [hT] with y hy
  exact ⟨T y, hy⟩





theorem realized_variation (hC : ∀ i, w i ≤ C / (i + 1)) {τ : ℝ}
    (hτ : Tendsto (fun m : ℕ => (m : ℝ) * w.tailSum m) atTop (𝓝 τ)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ V : ℝ,
      Tendsto (fun k => w.varPath Q₀ f n x k y) atTop (𝓝 V) ∧
      Tendsto (fun K : ℕ => ((n + K : ℕ) : ℝ) *
        ∑' k, w (n + (K + k)) ^ 2 * w.varPath Q₀ f n x (K + k) y) atTop (𝓝 (τ * V)) ∧
      Tendsto (fun K : ℕ => ((n + K : ℕ) : ℝ) * ∑' k,
        (w.meanPath Q₀ f n x (K + k + 1) y - w.meanPath Q₀ f n x (K + k) y) ^ 2) atTop
          (𝓝 (τ * V)) ∧
      ∀ k : ℕ, √(n + k + 1) * |w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y| ≤
        2 * B * C := by
  have hC0 : 0 ≤ C := by simpa using (w.nonneg 0).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have hs : Summable fun k => w (n + k) ^ 2 := by
    have h1 : Summable fun k => w k ^ 2 := by
      refine (summable_nat_add_iff 1).1 ((tailSum_le_of_harmonic hC one_pos).1.congr fun k => ?_)
      rw [add_comm]
    exact ((summable_nat_add_iff n).2 h1).congr fun k => by rw [add_comm]
  have hnt : Tendsto (fun K : ℕ => n + K) atTop atTop :=
    tendsto_atTop_mono (fun K => Nat.le_add_left K n) tendsto_id
  have hratio : Tendsto (fun K : ℕ => (K : ℝ) / ((n + K : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).comp hnt
    have h2 := h1.const_sub 1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h3 : ((n + K : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Function.comp_apply, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
    push_cast
    ring
  have hK : Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, w (n + (K + k)) ^ 2) atTop (𝓝 τ) := by
    have h1 := hratio.mul (hτ.comp hnt)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h3 : ((n + K : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ h3, tailSum]
    simp only [add_assoc]
  have hback {g : ℕ → ℝ} {L : ℝ} (hg : Tendsto (fun K : ℕ => (K : ℝ) * g K) atTop (𝓝 L)) :
      Tendsto (fun K : ℕ => ((n + K : ℕ) : ℝ) * g K) atTop (𝓝 L) := by
    have h1 := (hratio.inv₀ one_ne_zero).mul hg
    rw [inv_one, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h3 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [inv_div, ← mul_assoc, div_mul_cancel₀ _ h3]
  filter_upwards [w.ae_exists_limit_varPath Q₀ n x hf hB,
    w.ae_exists_limit_compensated Q₀ n x hf hB hC] with y ⟨V, hV⟩ ⟨S, hS⟩
  obtain ⟨hs1, hpred⟩ := tendsto_mul_tsum_weighted (p := fun k => w (n + k) ^ 2)
    (fun _ => sq_nonneg _) hs hK hV
  have hincr (k : ℕ) : |w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y| ≤
      w (n + k) * (2 * B) := by
    rw [w.meanPath_succ_of_bound Q₀ n x hf hB, abs_mul, abs_of_nonneg (w.nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (w.nonneg _)
    exact (abs_sub _ _).trans (by linarith [hB (y k), w.abs_meanPath_le Q₀ n x hB k y])
  have hs2 : Summable fun k =>
      (w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y) ^ 2 := by
    refine (hs.mul_right ((2 * B) ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hincr k) 2
  have hcomp := tendsto_mul_tsum_tail (hs2.sub hs1) hS
  refine ⟨V, hV, hback hpred, ?_, fun k => ?_⟩
  · refine hback ?_
    have h1 := hcomp.add hpred
    rw [zero_add] at h1
    refine h1.congr fun K => ?_
    have h2 : Summable fun k =>
        (w.meanPath Q₀ f n x (K + k + 1) y - w.meanPath Q₀ f n x (K + k) y) ^ 2 :=
      ((summable_nat_add_iff K).2 hs2).congr fun k => by rw [add_comm k K]
    have h3 : Summable fun k => w (n + (K + k)) ^ 2 * w.varPath Q₀ f n x (K + k) y :=
      ((summable_nat_add_iff K).2 hs1).congr fun k => by rw [add_comm k K]
    rw [h2.tsum_sub h3]
    ring
  · have h1 : (0 : ℝ) < n + k + 1 := by positivity
    have h2 : √(n + k + 1 : ℝ) ≤ n + k + 1 := by
      refine Real.sqrt_le_iff.2 ⟨h1.le, ?_⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    have h3 := hC (n + k)
    push_cast at h3
    calc √(n + k + 1) * |w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y|
        ≤ (n + k + 1) * (C / (n + k + 1) * (2 * B)) :=
          mul_le_mul h2 ((hincr k).trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
            (abs_nonneg _) h1.le
      _ = 2 * B * C := by field_simp

end StepWeights

end CovarianceLoss.SpectralCollapse
