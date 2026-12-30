import CovarianceLoss.EmpiricalContinuation
import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.Intervention.PolicyRule












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section OneStep

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {c : ℝ}

 
theorem norm_sq_sub_norm_mix_sq_le (h0 : 0 ≤ c) (h1 : c ≤ 1) (Y Z : H) :
    ‖Y‖ ^ 2 - ‖(1 - c) • Y + c • Z‖ ^ 2 ≤ c * (3 * ‖Y‖ ^ 2 + ‖Z‖ ^ 2) := by
  have h2 := norm_add_sq_real Y Z
  have h3 := sq_nonneg ‖Y + Z‖
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  have h4 : 0 ≤ c * (1 - c) := mul_nonneg h0 (sub_nonneg.2 h1)
  nlinarith [mul_nonneg h4 h3, mul_nonneg (mul_nonneg h0 h0) (sq_nonneg ‖Y‖),
    mul_nonneg (mul_nonneg h0 h0) (sq_nonneg ‖Z‖)]

variable [CompleteSpace H]




theorem kernelLoss_mixture_le (hsm : StronglyMeasurable Φ) (hΦ : MemLp Φ 2 q) (h0 : 0 ≤ c)
    (h1 : c ≤ 1) {M K : Kernel E E} [IsMarkovKernel M] [IsMarkovKernel K] (hM : M ∘ₘ q = q)
    (hK : ∀ y, K y = ENNReal.ofReal (1 - c) • Measure.dirac y + ENNReal.ofReal c • M y) :
    kernelLoss q K Φ ≤ 4 * c * featureVariance q Φ := by
  have hKq : K ∘ₘ q = q := comp_eq_of_mixture M h0 h1 hM hK
  have hi1 := hΦ.integrable one_le_two
  obtain ⟨hT, -, hT1, -, -⟩ := invariant_variance hKq hΦ
  obtain ⟨hS, -, hS1, hS2, -⟩ := invariant_variance hM hΦ
  set m := ∫ y, Φ y ∂q with hm
  have hT0 : ∫ x, ∫ y, Φ y ∂K x ∂q = m := invariant_average hKq hi1
  have hS0 : ∫ x, ∫ y, Φ y ∂M x ∂q = m := invariant_average hM hi1
  have hi : ∀ᵐ x ∂q, Integrable Φ (M x) :=
    Measure.ae_integrable_of_integrable_comp (by rwa [hM])
  have hTS : ∀ᵐ x ∂q, (∫ y, Φ y ∂K x) - m =
      (1 - c) • (Φ x - m) + c • ((∫ y, Φ y ∂M x) - m) := by
    filter_upwards [hi] with x hx
    have h2 : Integrable Φ (Measure.dirac x) :=
      integrable_dirac' hsm eNorm_lt_top
    rw [hK x, integral_add_measure (h2.smul_measure ENNReal.ofReal_ne_top)
      (hx.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hsm, ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]
    module
  have hY : Integrable (fun x => ‖Φ x - m‖ ^ 2) q :=
    (hΦ.sub (memLp_const m)).norm.integrable_sq
  have hZ : Integrable (fun x => ‖(∫ y, Φ y ∂M x) - m‖ ^ 2) q :=
    (hS.sub (memLp_const m)).norm.integrable_sq
  have hW : Integrable (fun x => ‖(∫ y, Φ y ∂K x) - m‖ ^ 2) q :=
    (hT.sub (memLp_const m)).norm.integrable_sq
  have hVY : featureVariance q Φ = ∫ x, ‖Φ x - m‖ ^ 2 ∂q := featureVariance_eq hΦ
  have hVZ : featureVariance q (fun x => ∫ y, Φ y ∂M x) = ∫ x, ‖(∫ y, Φ y ∂M x) - m‖ ^ 2 ∂q := by
    rw [featureVariance_eq hS, hS0]
  have hVW : featureVariance q (fun x => ∫ y, Φ y ∂K x) = ∫ x, ‖(∫ y, Φ y ∂K x) - m‖ ^ 2 ∂q := by
    rw [featureVariance_eq hT, hT0]
  have h3 : ∫ x, (‖Φ x - m‖ ^ 2 - ‖(∫ y, Φ y ∂K x) - m‖ ^ 2) ∂q ≤
      ∫ x, c * (3 * ‖Φ x - m‖ ^ 2 + ‖(∫ y, Φ y ∂M x) - m‖ ^ 2) ∂q := by
    refine integral_mono_ae (hY.sub hW) (((hY.const_mul 3).add hZ).const_mul c) ?_
    filter_upwards [hTS] with x hx
    rw [hx]
    exact norm_sq_sub_norm_mix_sq_le h0 h1 _ _
  rw [integral_sub hY hW, ← hVY, ← hVW, integral_const_mul,
    integral_add (hY.const_mul 3) hZ, integral_const_mul, ← hVY, ← hVZ] at h3
  rw [hT1]
  have h4 : featureVariance q (fun x => ∫ y, Φ y ∂M x) ≤ featureVariance q Φ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 h0]

end OneStep

section Summation



theorem sum_div_le {v : ℕ → ℝ} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hv : ∀ K : ℕ, ∑ k ∈ range K, v k ≤ ε * (t + K)) (K : ℕ) :
    ∑ k ∈ range K, v k / ((t + k + 1) * (t + k + 2)) ≤ 2 * ε / (t + 1) := by
  have h : ∑ k ∈ range K, v k / ((t + k + 1) * (t + k + 2)) ≤
      (∑ k ∈ range K, v k - ε * (t + K)) / ((t + K + 1) * (t + K + 2)) +
        ε * (t / ((t + 1) * (t + 2)) + ((t + 1)⁻¹ - (t + K + 1)⁻¹)) := by
    induction K with
    | zero =>
      simp only [range_zero, sum_empty, Nat.cast_zero, add_zero]
      refine le_of_eq ?_
      ring
    | succ K ih =>
      have h1 : 0 < t + K + 1 := by positivity
      have h2 := hv (K + 1)
      rw [sum_range_succ] at h2 ⊢
      rw [sum_range_succ]
      push_cast at h2 ⊢
      set A := ∑ k ∈ range K, v k
      have h3 : (A + v K - ε * (t + (K + 1))) / ((t + K + 1) * (t + K + 2)) ≤
          (A + v K - ε * (t + (K + 1))) / ((t + (K + 1) + 1) * (t + (K + 1) + 2)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        refine mul_le_mul_of_nonpos_left ?_ (by linarith)
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith
      have h4 : (A - ε * (t + K)) / ((t + K + 1) * (t + K + 2)) +
          v K / ((t + K + 1) * (t + K + 2)) - ε * (t + K + 1)⁻¹ =
            (A + v K - ε * (t + (K + 1))) / ((t + K + 1) * (t + K + 2)) -
              ε * (t + (K + 1) + 1)⁻¹ := by
        have h5 : t + (K + 1) + 1 ≠ 0 := by positivity
        have h6 : t + (K : ℝ) + 2 ≠ 0 := by positivity
        have h7 : t + ((K : ℝ) + 1) + 1 = t + K + 2 := by ring
        rw [h7]
        field_simp
        ring
      linarith
  have h1 : (∑ k ∈ range K, v k - ε * (t + K)) / ((t + K + 1) * (t + K + 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hv K]) (by positivity)
  have h2 : t / ((t + 1) * (t + 2)) ≤ (t + 1)⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    linarith
  have h3 : 0 ≤ (t + K + 1)⁻¹ := by positivity
  calc _ ≤ _ := h
    _ ≤ 0 + ε * ((t + 1)⁻¹ + (t + 1)⁻¹) :=
      add_le_add h1 (mul_le_mul_of_nonneg_left (by linarith) hε)
    _ = 2 * ε / (t + 1) := by rw [div_eq_mul_inv]; ring

 
theorem summable_div_of_sum_le {v : ℕ → ℝ} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (h0 : ∀ k, 0 ≤ v k)
    (hv : ∀ K : ℕ, ∑ k ∈ range K, v k ≤ ε * (t + K)) :
    Summable (fun k : ℕ => v k / ((t + k + 1) * (t + k + 2))) ∧
      ∑' k : ℕ, v k / ((t + k + 1) * (t + k + 2)) ≤ 2 * ε / (t + 1) := by
  have h1 (k : ℕ) : 0 ≤ v k / ((t + k + 1) * (t + k + 2)) := div_nonneg (h0 k) (by positivity)
  exact ⟨summable_of_sum_range_le h1 (sum_div_le ht hε hv),
    Real.tsum_le_of_sum_range_le h1 (sum_div_le ht hε hv)⟩

 
theorem div_sq_le {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (k : ℕ) :
    v / (t + k + 1) ^ 2 ≤ 2 * (v / ((t + k + 1) * (t + k + 2))) := by
  have h1 : 0 < t + k + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (t + k + 1) * (t + k + 2) ≤ 2 * (t + k + 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hv]

end Summation

theorem stepDeficit_nonneg {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
    {B : ℝ} (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n k : ℕ)
    (z : History (Fin n → E) E k) : 0 ≤ R.stepDeficit Φ n k z :=
  integral_nonneg fun _ => featureVariance_nonneg hΦ hB _

namespace Mixture

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ}

theorem used_succ (n : ℕ) (x : Fin (n + 1) → E) :
    M.used (n + 1) x = M.used n (Fin.init x) + M.weight n (Fin.init x) := by
  rw [used, Fin.sum_univ_castSucc]
  rfl

 
def futureWeight (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) : ℝ :=
  M.weight (n + k) (Fin.append x fun i : Fin k => y i)

theorem futureWeight_nonneg (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    0 ≤ M.futureWeight n x k y :=
  M.weight_nonneg _ _

theorem futureWeight_le_one (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    M.futureWeight n x k y ≤ 1 :=
  M.weight_le_one _ _

theorem measurable_futureWeight (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable (M.futureWeight n x k) :=
  (M.measurable_weight (n + k)).comp ((measurable_fin_append n k).comp (measurable_withStart x k))

omit [MeasurableSpace E] in
 
theorem samplePrefix_joinedPath (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    samplePrefix (n + k) (joinedPath x y) = Fin.append x fun i : Fin k => y i := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simp [samplePrefix, joinedPath]
  · rw [Fin.append_right]
    simp [samplePrefix, joinedPath]

 
theorem used_joinedPath (n : ℕ) (x : Fin n → E) (y : ℕ → E) (K : ℕ) :
    M.used (n + K) (samplePrefix (n + K) (joinedPath x y)) =
      M.used n x + ∑ k ∈ range K, M.futureWeight n x k y := by
  have h : samplePrefix n (joinedPath x y) = x := by
    funext i
    simp [samplePrefix, joinedPath]
  rw [used_samplePrefix, sum_range_add, ← used_samplePrefix, h]
  simp only [futureWeight, samplePrefix_joinedPath]

theorem sum_futureWeight_le (hm : M.WithinBudget m) (n : ℕ) (x : Fin n → E) (y : ℕ → E) (K : ℕ) :
    ∑ k ∈ range K, M.futureWeight n x k y ≤ m (n + K) := by
  have h := hm (n + K) (samplePrefix (n + K) (joinedPath x y))
  rw [M.used_joinedPath] at h
  linarith [M.used_nonneg n x]

 
theorem sum_integral_futureWeight_le (hm : M.WithinBudget m) (n : ℕ) (x : Fin n → E) (K : ℕ) :
    ∑ k ∈ range K, ∫ y, M.futureWeight n x k y ∂(continuation (R.future n) x) ≤ m (n + K) := by
  have hi (k : ℕ) : Integrable (M.futureWeight n x k) (continuation (R.future n) x) :=
    Integrable.of_bound (M.measurable_futureWeight n x k).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (M.futureWeight_nonneg n x k y)]
        exact M.futureWeight_le_one n x k y)
  rw [← integral_finsetSum _ fun k _ => hi k]
  refine (integral_mono (integrable_finsetSum _ fun k _ => hi k) (integrable_const (m (n + K)))
    fun y => M.sum_futureWeight_le hm n x y K).trans ?_
  rw [integral_const, probReal_univ, one_smul]




theorem budget_future_le (ha : 0 ≤ a) (hm : M.WithinBudget m) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (ω : ℕ → E) :
    Summable (fun k : ℕ => M.weight (n + k) (samplePrefix (n + k) ω) /
      ((a + n + k + 1) * (a + n + k + 2))) ∧
    n * ∑' k : ℕ, M.weight (n + k) (samplePrefix (n + k) ω) /
      ((a + n + k + 1) * (a + n + k + 2)) ≤ 2 * ε := by
  have h1 (K : ℕ) : ∑ k ∈ range K, M.weight (n + k) (samplePrefix (n + k) ω) ≤
      ε * (a + n + K) := by
    have h2 := (hm (n + K) (samplePrefix (n + K) ω)).trans (h (n + K) (Nat.le_add_right n K))
    rw [used_samplePrefix, sum_range_add, ← used_samplePrefix, Nat.cast_add, ← add_assoc] at h2
    linarith [M.used_nonneg n (samplePrefix n ω)]
  have hs : 0 ≤ a + n := by positivity
  obtain ⟨h3, h4⟩ := summable_div_of_sum_le hs hε (fun k => M.weight_nonneg _ _) h1
  refine ⟨h3, (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith




theorem expected_future_le (ha : 0 ≤ a) (hm : M.WithinBudget m) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) :
    n * ∑' k : ℕ, (∫ y, M.futureWeight n x k y ∂(continuation (R.future n) x)) /
      (a + n + k + 1) ^ 2 ≤ 4 * ε := by
  set v : ℕ → ℝ := fun k => ∫ y, M.futureWeight n x k y ∂(continuation (R.future n) x) with hv
  have h0 (k : ℕ) : 0 ≤ v k := integral_nonneg fun y => M.futureWeight_nonneg n x k y
  have h1 (K : ℕ) : ∑ k ∈ range K, v k ≤ ε * (a + n + K) := by
    refine (M.sum_integral_futureWeight_le hm n x K).trans
      ((h (n + K) (Nat.le_add_right n K)).trans_eq ?_)
    rw [Nat.cast_add, ← add_assoc]
  have hs : 0 ≤ a + n := by positivity
  obtain ⟨h3, h4⟩ := summable_div_of_sum_le hs hε h0 h1
  have h5 (k : ℕ) := div_sq_le (h0 k) hs k
  have h6 : ∑' k : ℕ, v k / (a + n + k + 1) ^ 2 ≤ 2 * (2 * ε / (a + n + 1)) := by
    refine (Summable.tsum_le_tsum h5 (Summable.of_nonneg_of_le
      (fun k => div_nonneg (h0 k) (sq_nonneg _)) h5 (h3.mul_left 2)) (h3.mul_left 2)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h4 zero_le_two
  refine (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B : ℝ}

 
theorem stepDeficit_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n k : ℕ)
    (z : History (Fin n → E) E k) : R.stepDeficit Φ n k z ≤
      4 * B ^ 2 * M.weight (n + k) (Fin.append z.1 z.2) := by
  have h0 := M.weight_nonneg (n + k) (Fin.append z.1 z.2)
  have h1 := kernelLoss_mixture_le (q := R.opinion (n + k) (Fin.append z.1 z.2))
    (K := (R.smoothing (n + k)).sectR (Fin.append z.1 z.2))
    (M := (M.kernel (n + k)).sectR (Fin.append z.1 z.2)) hΦ (memLp_two_of_norm_le hΦ hB _) h0
    (M.weight_le_one _ _) (M.invariant _ _) fun y => by
      rw [Kernel.sectR_apply, Kernel.sectR_apply]
      exact M.smoothing_eq _ _ _
  have h2 := featureVariance_le hB (R.opinion (n + k) (Fin.append z.1 z.2))
  have h3 : R.stepDeficit Φ n k z = kernelLoss (R.opinion (n + k) (Fin.append z.1 z.2))
      ((R.smoothing (n + k)).sectR (Fin.append z.1 z.2)) Φ := rfl
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]




theorem featureLoss_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (h : ∀ j, n ≤ j → m j ≤ ε * (a + j))
    (x : Fin n → E) : R.featureLoss Φ n x ≤ 8 * B ^ 2 * ε := by
  set μ := continuation (R.future n) x with hμ
  set v : ℕ → ℝ := fun k => ∫ y, M.futureWeight n x k y ∂μ with hv
  set d : ℕ → ℝ := fun k => ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂μ with hd
  have h0 (k : ℕ) : 0 ≤ v k := integral_nonneg fun y => M.futureWeight_nonneg n x k y
  have hd0 (k : ℕ) : 0 ≤ d k := integral_nonneg fun y => stepDeficit_nonneg R hΦ hB n k _
  have hi (k : ℕ) : Integrable (M.futureWeight n x k) μ :=
    Integrable.of_bound (M.measurable_futureWeight n x k).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (M.futureWeight_nonneg n x k y)]
        exact M.futureWeight_le_one n x k y)
  have hdv (k : ℕ) : d k ≤ 4 * B ^ 2 * v k := by
    rw [hd, hv, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun y => stepDeficit_nonneg R hΦ hB n k _)
      ((hi k).const_mul _) (ae_of_all _ fun y => M.stepDeficit_le hΦ hB n k (withStart x k y))
  have h1 (K : ℕ) : ∑ k ∈ range K, v k ≤ ε * (a + n + K) := by
    refine (M.sum_integral_futureWeight_le hm n x K).trans
      ((h (n + K) (Nat.le_add_right n K)).trans_eq ?_)
    rw [Nat.cast_add, ← add_assoc]
  have hs : 0 ≤ a + n := by positivity
  obtain ⟨h3, h4⟩ := summable_div_of_sum_le hs hε h0 h1
  have h5 (k : ℕ) : d k / ((a + n + k + 1) * (a + n + k + 2)) ≤
      4 * B ^ 2 * (v k / ((a + n + k + 1) * (a + n + k + 2))) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hdv k) (by positivity)
  have h6 : ∑' k : ℕ, d k / ((a + n + k + 1) * (a + n + k + 2)) ≤
      4 * B ^ 2 * (2 * ε / (a + n + 1)) := by
    refine (Summable.tsum_le_tsum h5 (Summable.of_nonneg_of_le
      (fun k => div_nonneg (hd0 k) (by positivity)) h5 (h3.mul_left _)) (h3.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : R.featureLoss Φ n x = n * ∑' k : ℕ, d k / ((a + n + k + 1) * (a + n + k + 2)) := rfl
  have h8 : (n : ℝ) / (a + n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [h7]
  calc (n : ℝ) * ∑' k : ℕ, d k / ((a + n + k + 1) * (a + n + k + 2)) ≤
        n * (4 * B ^ 2 * (2 * ε / (a + n + 1))) :=
        mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg n)
    _ = 8 * B ^ 2 * ε * (n / (a + n + 1)) := by ring
    _ ≤ 8 * B ^ 2 * ε * 1 := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = 8 * B ^ 2 * ε := mul_one _

end Mixture

section Uniform

 
theorem eventually_budget_le {m : ℕ → ℝ} (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {a : ℝ}
    (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ j → m j ≤ ε * (a + j) := by
  have h : ∀ᶠ j : ℕ in atTop, m j ≤ ε * (a + j) := by
    filter_upwards [hm.eventually_le_const hε, eventually_gt_atTop 0] with j h1 h2
    rw [div_le_iff₀ (by exact_mod_cast h2)] at h1
    linarith [mul_nonneg hε.le ha]
  exact eventually_forall_ge_atTop.2 h

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B : ℝ}



theorem Mixture.eventually_featureLoss_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E, R.featureLoss Φ n x ≤ ε := by
  have h1 : 0 < ε / (8 * B ^ 2 + 1) := by positivity
  filter_upwards [eventually_budget_le hmn ha h1] with n hn x
  refine (M.featureLoss_le ha hm hΦ hB h1.le hn x).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end Uniform

end CovarianceLoss.Intervention
