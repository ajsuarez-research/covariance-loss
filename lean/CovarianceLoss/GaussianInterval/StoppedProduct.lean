import CovarianceLoss.FixedKernel.StableLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open scoped ENNReal Topology

variable {Ω : Type*}

 
def squaresBelow (ψ : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) : Set Ω := {ω | ∑ k ∈ range j, ψ k ω ^ 2 < a}

 
noncomputable def levelStep (ψ : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) : Ω → ℝ :=
  (squaresBelow ψ a j).indicator (ψ j)

section Pointwise

variable {ψ : ℕ → Ω → ℝ} {a : ℝ} {ω : Ω}

theorem mem_squaresBelow {j : ℕ} : ω ∈ squaresBelow ψ a j ↔ ∑ k ∈ range j, ψ k ω ^ 2 < a := Iff.rfl

theorem notMem_squaresBelow {j : ℕ} : ω ∉ squaresBelow ψ a j ↔ a ≤ ∑ k ∈ range j, ψ k ω ^ 2 := by
  rw [mem_squaresBelow, not_lt]

theorem levelStep_of_lt {j : ℕ} (h : ∑ k ∈ range j, ψ k ω ^ 2 < a) :
    levelStep ψ a j ω = ψ j ω := Set.indicator_of_mem (mem_squaresBelow.2 h) _

theorem levelStep_of_le {j : ℕ} (h : a ≤ ∑ k ∈ range j, ψ k ω ^ 2) :
    levelStep ψ a j ω = 0 := Set.indicator_of_notMem (notMem_squaresBelow.2 h) _

theorem abs_levelStep_le (ψ : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) :
    |levelStep ψ a j ω| ≤ |ψ j ω| := by
  rcases lt_or_ge (∑ k ∈ range j, ψ k ω ^ 2) a with h | h
  · rw [levelStep_of_lt h]
  · rw [levelStep_of_le h, abs_zero]
    exact abs_nonneg _

theorem mcleish_succ (ψ : ℕ → Ω → ℝ) (t : ℝ) (j : ℕ) (ω : Ω) : mcleish ψ t (j + 1) ω =
    mcleish ψ t j ω * (1 + ((t * ψ j ω : ℝ) : ℂ) * Complex.I) := by
  rw [mcleish, prod_range_succ, ← mcleish]

 
theorem mcleish_levelStep_of_lt (t : ℝ) {j : ℕ} (h : ∑ k ∈ range j, ψ k ω ^ 2 < a) :
    mcleish (levelStep ψ a) t j ω = mcleish ψ t j ω := by
  refine prod_congr rfl fun k hk => ?_
  rw [levelStep_of_lt (lt_of_le_of_lt ?_ h)]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (mem_range.1 hk).le)
    fun _ _ _ => sq_nonneg _

theorem norm_mcleish_le_exp_sum (ψ : ℕ → Ω → ℝ) (t : ℝ) (j : ℕ) (ω : Ω) :
    ‖mcleish ψ t j ω‖ ≤ Real.exp (t ^ 2 * (∑ k ∈ range j, ψ k ω ^ 2) / 2) := by
  rw [mcleish, norm_prod, mul_sum, sum_div, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
    (norm_one_add_mul_I_le _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
  rw [mul_pow]

 
theorem norm_mcleish_levelStep_le_exp (t : ℝ) {j : ℕ} (h : ∑ k ∈ range j, ψ k ω ^ 2 < a) :
    ‖mcleish (levelStep ψ a) t j ω‖ ≤ Real.exp (t ^ 2 * a / 2) := by
  rw [mcleish_levelStep_of_lt t h]
  refine (norm_mcleish_le_exp_sum ψ t j ω).trans (Real.exp_le_exp.2 ?_)
  have h1 := mul_le_mul_of_nonneg_left h.le (sq_nonneg t)
  linarith

 
theorem norm_mcleish_levelStep_le (ha : 0 ≤ a) (t : ℝ) {S : ℝ} (hS : ∀ k, |ψ k ω| ≤ S) (j : ℕ) :
    ‖mcleish (levelStep ψ a) t j ω‖ ≤ Real.exp (t ^ 2 * a / 2) * (1 + |t| * S) := by
  have hS0 : 0 ≤ |t| * S := mul_nonneg (abs_nonneg t) ((abs_nonneg _).trans (hS 0))
  have he : 1 ≤ Real.exp (t ^ 2 * a / 2) := Real.one_le_exp (by positivity)
  induction j with
  | zero =>
    rw [mcleish, range_zero, prod_empty, norm_one]
    nlinarith
  | succ j ih =>
    rw [mcleish_succ, norm_mul]
    rcases lt_or_ge (∑ k ∈ range j, ψ k ω ^ 2) a with h | h
    · refine mul_le_mul (norm_mcleish_levelStep_le_exp t h) ?_ (norm_nonneg _)
        (Real.exp_pos _).le
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        ((abs_levelStep_le ψ a j ω).trans (hS j)) (abs_nonneg t)) 1
    · rw [levelStep_of_le h, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, norm_one, mul_one]
      exact ih

 
theorem norm_mcleish_levelStep_sub_one_le (a t : ℝ) {S : ℝ} (hS : ∀ k, |ψ k ω| ≤ S) (j : ℕ) :
    ‖mcleish (levelStep ψ a) t j ω - 1‖ ≤ Real.exp (|t| * (j * S)) - 1 := by
  refine (norm_prod_one_add_sub_one_le _ _).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  have h1 (k : ℕ) : ‖((t * levelStep ψ a k ω : ℝ) : ℂ) * Complex.I‖ ≤ |t| * S := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_levelStep_le ψ a k ω).trans (hS k)) (abs_nonneg t)
  refine (sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

 
theorem norm_sum_expRemainder_le_sum (t : ℝ) {S : ℝ} (hS : ∀ k, |ψ k ω| ≤ S)
    (hS2 : |t| * S ≤ 1 / 2) (j : ℕ) : ‖∑ k ∈ range j, expRemainder (t * ψ k ω)‖ ≤
      |t| ^ 3 * (S * ∑ k ∈ range j, ψ k ω ^ 2) := by
  rw [mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  have h1 : |t * ψ k ω| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hS k) (abs_nonneg t)).trans hS2
  refine (norm_expRemainder_le h1).trans ?_
  rw [abs_mul, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg t) 3)
  rw [← sq_abs (ψ k ω), pow_succ' |ψ k ω| 2]
  exact mul_le_mul_of_nonneg_right (hS k) (sq_nonneg _)

end Pointwise

section Martingale

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
  {ψ : ℕ → Ω → ℝ}

theorem measurableSet_squaresBelow (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (a : ℝ)
    (j : ℕ) : MeasurableSet[ℱ j] (squaresBelow ψ a j) := by
  have h1 : StronglyMeasurable[ℱ j] fun ω => ∑ k ∈ range j, ψ k ω ^ 2 :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk =>
      ((hψ k).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hk)))).pow 2
  exact h1.measurable measurableSet_Iio

theorem stronglyMeasurable_levelStep (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (a : ℝ)
    (j : ℕ) : StronglyMeasurable[ℱ (j + 1)] (levelStep ψ a j) :=
  (hψ j).indicator (ℱ.mono (Nat.le_succ j) _ (measurableSet_squaresBelow hψ a j))

theorem stronglyMeasurable_mcleish_levelStep (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k))
    (a t : ℝ) (j : ℕ) : StronglyMeasurable[ℱ j] (mcleish (levelStep ψ a) t j) :=
  stronglyMeasurable_mcleish (stronglyMeasurable_levelStep hψ a) t j

 
theorem mcleish_levelStep_succ (ψ : ℕ → Ω → ℝ) (a t : ℝ) (j : ℕ) :
    mcleish (levelStep ψ a) t (j + 1) = mcleish (levelStep ψ a) t j +
      ψ j • (squaresBelow ψ a j).indicator
        (fun ω => mcleish (levelStep ψ a) t j ω * ((t : ℂ) * Complex.I)) := by
  funext ω
  rw [mcleish_succ, Pi.add_apply, Pi.smul_apply']
  rcases lt_or_ge (∑ k ∈ range j, ψ k ω ^ 2) a with h | h
  · rw [levelStep_of_lt h, Set.indicator_of_mem (mem_squaresBelow.2 h), Complex.real_smul]
    push_cast
    ring
  · rw [levelStep_of_le h, Set.indicator_of_notMem (notMem_squaresBelow.2 h), smul_zero,
      mul_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_one, add_zero]

variable (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (hi : ∀ k, Integrable (ψ k) μ)
include hψ hi

omit [IsFiniteMeasure μ] in
theorem integrable_smul_indicator_mcleish (a t : ℝ) (j : ℕ) :
    Integrable (ψ j • (squaresBelow ψ a j).indicator
      (fun ω => mcleish (levelStep ψ a) t j ω * ((t : ℂ) * Complex.I))) μ := by
  have hm := ((stronglyMeasurable_mcleish_levelStep hψ a t j).mul_const
    ((t : ℂ) * Complex.I)).indicator (measurableSet_squaresBelow hψ a j)
  refine (hi j).smul_bdd (Real.exp (t ^ 2 * a / 2) * |t|) (hm.mono (ℱ.le j)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rcases lt_or_ge (∑ k ∈ range j, ψ k ω ^ 2) a with h | h
  · rw [Set.indicator_of_mem (mem_squaresBelow.2 h), norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_mcleish_levelStep_le_exp t h) (abs_nonneg t)
  · rw [Set.indicator_of_notMem (notMem_squaresBelow.2 h), norm_zero]
    positivity

theorem integrable_mcleish_levelStep (a t : ℝ) (j : ℕ) :
    Integrable (mcleish (levelStep ψ a) t j) μ := by
  induction j with
  | zero =>
    have h : mcleish (levelStep ψ a) t 0 = fun _ => 1 := by
      funext ω
      rw [mcleish, range_zero, prod_empty]
    rw [h]
    exact integrable_const 1
  | succ j ih =>
    rw [mcleish_levelStep_succ]
    exact ih.add (integrable_smul_indicator_mcleish hψ hi a t j)

variable (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0)
include hc

 
theorem condExp_mcleish_levelStep_succ (a t : ℝ) (j : ℕ) :
    μ[mcleish (levelStep ψ a) t (j + 1) | ℱ j] =ᵐ[μ] mcleish (levelStep ψ a) t j := by
  have hm := ((stronglyMeasurable_mcleish_levelStep hψ a t j).mul_const
    ((t : ℂ) * Complex.I)).indicator (measurableSet_squaresBelow hψ a j)
  have h1 := condExp_smul_of_aestronglyMeasurable_right (hi j)
    (integrable_smul_indicator_mcleish hψ hi a t j) hm.aestronglyMeasurable
  have h2 := condExp_add (integrable_mcleish_levelStep hψ hi a t j)
    (integrable_smul_indicator_mcleish hψ hi a t j) (ℱ j)
  rw [← mcleish_levelStep_succ] at h2
  rw [condExp_of_stronglyMeasurable (ℱ.le j) (stronglyMeasurable_mcleish_levelStep hψ a t j)
    (integrable_mcleish_levelStep hψ hi a t j)] at h2
  filter_upwards [h1, h2, hc j] with ω h1 h2 h3
  rw [h2, Pi.add_apply, h1, Pi.smul_apply', h3, Pi.zero_apply, zero_smul, add_zero]



theorem condExp_mcleish_levelStep (a t : ℝ) {i j : ℕ} (hij : i ≤ j) :
    μ[mcleish (levelStep ψ a) t j | ℱ i] =ᵐ[μ] mcleish (levelStep ψ a) t i := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [condExp_of_stronglyMeasurable (ℱ.le i) (stronglyMeasurable_mcleish_levelStep hψ a t i)
      (integrable_mcleish_levelStep hψ hi a t i)]
  | succ j hij ih =>
    have h1 := condExp_condExp_of_le (μ := μ) (f := mcleish (levelStep ψ a) t (j + 1))
      (ℱ.mono hij) (ℱ.le j)
    exact h1.symm.trans
      ((condExp_congr_ae (condExp_mcleish_levelStep_succ hψ hi hc a t j)).trans ih)

end Martingale

end CovarianceLoss.GaussianInterval
