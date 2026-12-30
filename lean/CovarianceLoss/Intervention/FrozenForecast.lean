import CovarianceLoss.GaussianInterval.FreezeRule
import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.GaussianInterval.SubsequentialLimit












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset JointPath
open scoped ENNReal Topology

universe u

 
theorem sum_range_inv_mul {s : ℝ} (hs : 0 ≤ s) (K : ℕ) :
    ∑ k ∈ range K, 1 / ((s + k + 1) * (s + k + 2)) = 1 / (s + 1) - 1 / (s + K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    field_simp
    ring

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {n K : ℕ} {x : Fin n → E}



def FrozenFor (n K : ℕ) (x : Fin n → E) : Prop :=
  ∀ k < K, ∀ (z : Fin k → E) (y : E),
    R.smoothing (n + k) (Fin.append x z, y) = R.opinion (n + k) (Fin.append x z)

variable {R}

 
theorem FrozenFor.opinion_eq (h : R.FrozenFor n K x) (ha : 0 ≤ a) :
    ∀ k ≤ K, ∀ z : Fin k → E, R.opinion (n + k) (Fin.append x z) = R.opinion n x
  | 0, _, z => by
    rw [Subsingleton.elim z Fin.elim0, Fin.append_elim0]
    rfl
  | k + 1, hk, z => by
    have h0 : (0 : ℝ) ≤ (a + (n + k : ℕ) + 1)⁻¹ := by positivity
    have h1 : (a + (n + k : ℕ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
    have h2 := R.update (n + k) (Fin.append x (Fin.init z)) (z (Fin.last k))
    rw [h k hk, ofReal_smul_add_ofReal_smul h0 h1, ← Fin.append_snoc, Fin.snoc_init_self] at h2
    exact h2.trans (FrozenFor.opinion_eq h ha k (Nat.le_of_succ_le hk) _)

variable [StandardBorelSpace E] [Nonempty E] {f : E → ℝ} {B : ℝ}



theorem FrozenFor.integral_sq_terminalLaw_le (h : R.FrozenFor n K x) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∫ z, (z - ∫ y, f y ∂(R.opinion n x)) ^ 2 ∂(R.terminalLaw f n x) ≤
      Var[f; R.opinion n x] / (a + n + K + 1) := by
  have hs : 0 < a + n := by positivity
  have hH := (R.harmonicSteps n).harmonicPath hs.le hf hB x
  have hsum := hH.hasSum_loss hs hH.ae_tendsto_limsup
  rw [R.future_zero] at hsum
  have hvar : ∫ y, f y ^ 2 ∂(R.opinion n x) - (∫ y, f y ∂(R.opinion n x)) ^ 2 =
      Var[f; R.opinion n x] := by
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    rfl
  rw [hvar] at hsum
  have hD (k : ℕ) (hk : k < K) (ω : ℕ → E) :
      pathStepLoss (R.future n) (R.futureSmoothing n) f x k ω = Var[f; R.opinion n x] := by
    have h1 (y : E) : R.futureSmoothing n k (withStart x k ω, y) = R.opinion n x :=
      (h k hk (withStart x k ω).2 y).trans (h.opinion_eq ha.le k hk.le _)
    simp only [pathStepLoss, h1, integral_const, probReal_univ, one_smul]
  have hle := sum_le_hasSum (range K) (fun k _ => div_nonneg
    (integral_nonneg_of_ae (hH.loss_nonneg k)) (by positivity)) hsum
  have hs2 : ∑ k ∈ range K, (∫ ω, pathStepLoss (R.future n) (R.futureSmoothing n) f x k ω
      ∂(continuation (R.future n) x)) / ((a + n + k + 1) * (a + n + k + 2)) =
      Var[f; R.opinion n x] * (1 / (a + n + 1) - 1 / (a + n + K + 1)) := by
    rw [← sum_range_inv_mul hs.le, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    simp only [hD k (mem_range.1 hk), integral_const, probReal_univ, one_smul]
    ring
  rw [hs2] at hle
  rw [R.terminalLaw_apply hf, integral_map (measurable_pathTerminal_right _ hf x).aemeasurable
    (by fun_prop)]
  have h3 : ∫ ω, (pathTerminal (R.future n) f x ω - ∫ y, f y ∂(R.opinion n x)) ^ 2
      ∂(continuation (R.future n) x) ≤ Var[f; R.opinion n x] / (a + n + 1) -
        Var[f; R.opinion n x] * (1 / (a + n + 1) - 1 / (a + n + K + 1)) := by
    have h4 := hle
    simp only [pathTerminal] at h4 ⊢
    linarith
  refine h3.trans (le_of_eq ?_)
  ring




theorem sqrt_mul_abs_lawQuantile_sub_le_of_moment (R : HarmonicRule E a) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) {C : ℝ}
    (hC0 : 0 < C) (hC : ∫ z, (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.terminalLaw f n x) ≤ C)
    {p β : ℝ} (hβ : 0 < β) (h1 : β ≤ p) (h2 : β ≤ 1 - p) :
    √n * |lawQuantile (R.terminalLaw f n x) p - ∫ y, f y ∂(R.opinion n x)| ≤ √(C / β) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hker : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hprob : IsProbabilityMeasure (centredErrorLaw (R.terminalLaw f) n x) := by
    rw [centredErrorLaw]
    infer_instance
  have hmoment : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(centredErrorLaw (R.terminalLaw f) n x) ≤
      ENNReal.ofReal C := by
    rw [lintegral_sq_centredErrorLaw
      (fourth_moment_le_of_terminalBounds (R.terminalBounds ha hf hB)),
      R.integral_terminalLaw ha hf hB]
    exact ENNReal.ofReal_le_ofReal hC
  have h3 : C / √(C / β) ^ 2 = β := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h4 := abs_lawQuantile_le hC0.le hmoment (Real.sqrt_pos.2 (div_pos hC0 hβ)) hp
    (h3.le.trans h1) (h3.le.trans h2)
  rw [centredErrorLaw, lawQuantile_rescale _ hsn _ hp, R.integral_terminalLaw ha hf hB, abs_mul,
    abs_of_pos hsn] at h4
  exact h4



theorem sqrt_mul_abs_sub_le_of_mem_equalTailed_of_moment (R : HarmonicRule E a) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) {C : ℝ}
    (hC0 : 0 < C) (hC : ∫ z, (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.terminalLaw f n x) ≤ C)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {y : ℝ} (hy : y ∈ equalTailed (R.terminalLaw f n x) α) :
    √n * |y - ∫ z, f z ∂(R.opinion n x)| ≤ √(C / (α / 2)) := by
  have h1 := sqrt_mul_abs_lawQuantile_sub_le_of_moment R ha hf hB hn x hC0 hC (half_pos hα.1) le_rfl
    (by linarith [hα.2] : α / 2 ≤ 1 - α / 2)
  have h2 := sqrt_mul_abs_lawQuantile_sub_le_of_moment R ha hf hB hn x hC0 hC (half_pos hα.1)
    (by linarith [hα.2] : α / 2 ≤ 1 - α / 2) (by linarith)
  have h3 : |y - ∫ z, f z ∂(R.opinion n x)| ≤
      max |lawQuantile (R.terminalLaw f n x) (α / 2) - ∫ z, f z ∂(R.opinion n x)|
        |lawQuantile (R.terminalLaw f n x) (1 - α / 2) - ∫ z, f z ∂(R.opinion n x)| :=
    abs_le_max_abs_abs (sub_le_sub_right hy.1 _) (sub_le_sub_right hy.2 _)
  refine (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans ?_
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact max_le h1 h2

end HarmonicRule

end CovarianceLoss.GaussianInterval
