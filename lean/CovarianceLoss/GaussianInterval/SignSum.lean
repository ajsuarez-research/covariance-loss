import CovarianceLoss.NormalCompletion.SignExtension
import CovarianceLoss.SharpMartingale
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.NormalCompletion

section Independent

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}



theorem integral_sum_moments_of_signs (hX : iIndepFun X μ) (hm : ∀ k, AEMeasurable (X k) μ)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |X k ω| = b k) (h0 : ∀ k, ∫ ω, X k ω ∂μ = 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ range m, X k ω) ^ 2 ∂μ = ∑ k ∈ range m, b k ^ 2 ∧
      ∫ ω, (∑ k ∈ range m, X k ω) ^ 4 ∂μ =
        3 * (∑ k ∈ range m, b k ^ 2) ^ 2 - 2 * ∑ k ∈ range m, b k ^ 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ, S = fun ω => ∑ k ∈ range m, X k ω := ⟨_, rfl⟩
    have hSm : AEStronglyMeasurable S μ := by
      rw [hS]
      exact (Finset.aemeasurable_fun_sum _ fun k _ => hm k).aestronglyMeasurable
    have hSb : ∀ᵐ ω ∂μ, |S ω| ≤ ∑ k ∈ range m, b k := by
      filter_upwards [ae_all_iff.2 hb] with ω hω
      rw [hS]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => (hω k).le)
    have hp (r : ℕ) : Integrable (fun ω => S ω ^ r) μ := by
      refine Integrable.of_bound (hSm.pow r) ((∑ k ∈ range m, b k) ^ r) ?_
      filter_upwards [hSb] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω r
    have hXi : Integrable (X m) μ :=
      Integrable.of_bound (hm m).aestronglyMeasurable (b m) ((hb m).mono fun ω hω => hω.le)
    have hind : IndepFun S (X m) μ := by
      have h := hX.indepFun_finsetSum_of_notMem₀ hm (s := range m) (i := m) (by simp)
      rw [hS]
      convert h using 1
      ext ω
      simp
    have hmix {f : ℝ → ℝ} (hf : Measurable f) : ∫ ω, f (S ω) * X m ω ∂μ = 0 := by
      have h := (hind.comp hf measurable_id).integral_fun_mul_eq_mul_integral
        (hf.comp_aemeasurable hSm.aemeasurable).aestronglyMeasurable (hm m).aestronglyMeasurable
      simp only [Function.comp_apply, id_eq, h0, mul_zero] at h
      exact h
    have hint {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (S ω)) μ) :
        Integrable (fun ω => f (S ω) * X m ω) μ :=
      (hind.comp hf measurable_id).integrable_mul hi hXi
    have hsq : ∀ᵐ ω ∂μ, X m ω ^ 2 = b m ^ 2 := (hb m).mono fun ω hω => by rw [← hω, sq_abs]
    have hs (ω : Ω) : ∑ k ∈ range (m + 1), X k ω = S ω + X m ω := by
      rw [sum_range_succ, hS]
    have hf₁ : Measurable fun s : ℝ => 2 * s := by fun_prop
    have hf₂ : Measurable fun s : ℝ => 4 * s ^ 3 + 4 * b m ^ 2 * s := by fun_prop
    have h₁ : Integrable S μ := by simpa using hp 1
    have hi₂ : Integrable (fun ω => 4 * S ω ^ 3 + 4 * b m ^ 2 * S ω) μ :=
      Integrable.fun_add ((hp 3).const_mul 4) (h₁.const_mul (4 * b m ^ 2))
    have hA := hint hf₁ (h₁.const_mul 2)
    have hB := hint hf₂ hi₂
    have hC := (hp 2).const_mul (6 * b m ^ 2)
    obtain ⟨ih₂, ih₄⟩ := ih
    have ih₂' : ∫ ω, S ω ^ 2 ∂μ = ∑ k ∈ range m, b k ^ 2 := by rw [hS]; exact ih₂
    have ih₄' : ∫ ω, S ω ^ 4 ∂μ =
        3 * (∑ k ∈ range m, b k ^ 2) ^ 2 - 2 * ∑ k ∈ range m, b k ^ 4 := by rw [hS]; exact ih₄
    simp only [hs, sum_range_succ]
    constructor
    · have h1 : ∀ᵐ ω ∂μ, (S ω + X m ω) ^ 2 = S ω ^ 2 + 2 * S ω * X m ω + b m ^ 2 := by
        filter_upwards [hsq] with ω hω
        rw [← hω]
        ring
      rw [integral_congr_ae h1, integral_add (Integrable.fun_add (hp 2) hA) (integrable_const _),
        integral_add (hp 2) hA, hmix hf₁, ih₂', integral_const, probReal_univ, one_smul, add_zero]
    · have h1 : ∀ᵐ ω ∂μ, (S ω + X m ω) ^ 4 =
          S ω ^ 4 + 6 * b m ^ 2 * S ω ^ 2 + (4 * S ω ^ 3 + 4 * b m ^ 2 * S ω) * X m ω +
            b m ^ 4 := by
        filter_upwards [hsq] with ω hω
        have h2 : b m ^ 4 = X m ω ^ 4 := by
          rw [show b m ^ 4 = (b m ^ 2) ^ 2 by ring, ← hω]
          ring
        rw [h2, ← hω]
        ring
      rw [integral_congr_ae h1, integral_add (Integrable.fun_add (Integrable.fun_add (hp 4) hC) hB)
          (integrable_const _), integral_add (Integrable.fun_add (hp 4) hC) hB,
        integral_add (hp 4) hC, integral_const_mul, hmix hf₂, ih₂', ih₄', integral_const,
        probReal_univ, one_smul]
      ring

 
theorem integral_sum_fourth_of_signs (hX : iIndepFun X μ) (hm : ∀ k, AEMeasurable (X k) μ)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |X k ω| = b k) (h0 : ∀ k, ∫ ω, X k ω ∂μ = 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ range m, X k ω) ^ 4 ∂μ =
      3 * (∑ k ∈ range m, b k ^ 2) ^ 2 - 2 * ∑ k ∈ range m, b k ^ 4 :=
  (integral_sum_moments_of_signs hX hm hb h0 m).2

end Independent

section Coins

variable {b : ℕ → ℝ}

 
noncomputable def signSum (b : ℕ → ℝ) (m : ℕ) (y : ℕ → Bool) : ℝ :=
  ∑ k ∈ range m, b k * coinSign (y k)

theorem signSum_succ_sub (b : ℕ → ℝ) (m : ℕ) (y : ℕ → Bool) :
    signSum b (m + 1) y - signSum b m y = b m * coinSign (y m) := by
  rw [signSum, signSum, sum_range_succ, add_sub_cancel_left]

 
theorem boundedMartingale_signSum (hb : ∀ k, 0 ≤ b k) :
    BoundedMartingale coins (prefixFiltration Bool) (signSum b) b where
  start := ae_of_all _ fun y => by simp [signSum]
  adapted m := by
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
    have h1 : Measurable[prefixFiltration Bool m] fun y : ℕ → Bool => y k :=
      measurable_snd.comp (measurable_prefix_next (mem_range.1 hk))
    exact ((measurable_coinSign.comp h1).const_mul (b k)).stronglyMeasurable
  bound m := ae_of_all _ fun y => by
    rw [signSum_succ_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_coinSign, mul_one,
      abs_of_nonneg (hb m)]
  centred m := by
    simp only [signSum_succ_sub]
    refine (condExp_smul (b m) (fun y : ℕ → Bool => coinSign (y m)) _).trans ?_
    filter_upwards [condExp_coinSign m] with y hy
    rw [Pi.smul_apply, hy, Pi.zero_apply, smul_zero]



theorem integral_signSum_fourth (hb : ∀ k, 0 ≤ b k) (m : ℕ) :
    ∫ y, ‖signSum b m y‖ ^ 4 ∂coins =
      3 * (∑ k ∈ range m, b k ^ 2) ^ 2 - 2 * ∑ k ∈ range m, b k ^ 4 := by
  have hind : iIndepFun (fun k (y : ℕ → Bool) => b k * coinSign (y k)) coins :=
    iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun k c => b k * coinSign c)
      fun k => measurable_coinSign.const_mul (b k)
  have h := integral_sum_fourth_of_signs hind
    (fun k => ((measurable_coinSign.comp (measurable_pi_apply k)).const_mul (b k)).aemeasurable)
    (fun k => ae_of_all _ fun y => by rw [abs_mul, abs_coinSign, mul_one, abs_of_nonneg (hb k)])
    (fun k => by
      have h1 : ∫ y, coinSign (y k) ∂coins = 0 := by
        have h2 := integral_map (μ := coins) (φ := fun y : ℕ → Bool => y k) (f := coinSign)
          (measurable_pi_apply k).aemeasurable
          measurable_coinSign.stronglyMeasurable.aestronglyMeasurable
        rw [← h2, coins, Measure.infinitePi_map_eval, integral_coinSign]
      rw [integral_const_mul, h1, mul_zero]) m
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [signSum, Real.norm_eq_abs]
  exact Even.pow_abs (by decide) _

end Coins

end CovarianceLoss.GaussianInterval
