import CovarianceLoss.ClippedExpansion

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

theorem SignRow.path_sums (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∀ᵐ ω ∂μ, (∑ i ∈ range j, |S (i+1) ω - S i ω| ^ 3) ≤ 8 / √s ∧
      (∑ i ∈ range j, duration s i * |S (i+1) ω - S i ω|) ≤ 2 / √s ∧
      (∑ i ∈ range j, duration s i ^ 2) ≤ 1 / (s + 1) := by
  filter_upwards [ae_all_iff.2 h.jump] with ω hj
  have hs := h.pos
  have hu (f : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K) (hf : ∀ i, f i ≤ K * duration s i) :
      ∑ i ∈ range j, f i ≤ K := by
    refine (sum_le_sum (fun i (_ : i ∈ range j) => hf i)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right hk (h.clock.sum_le j)
  refine ⟨hu _ (by positivity) fun i => ?_, hu _ (by positivity) fun i => ?_,
    hu _ (by positivity) fun i => ?_⟩
  · obtain ⟨h₁,h₂⟩ := jump_le hs i (hj i)
    rw [pow_succ', sq_abs]
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (jump_le hs i (hj i)).1 (duration_mem hs i).1
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (duration_mem hs i).2 (duration_mem hs i).1

noncomputable def errorConstant (ε : ℝ) : ℝ := 2 * (1 / ε) + 14 * (1 / (ε * √ε))

theorem taylorError_le {ε : ℝ} (he : 0 < ε) (hs : 0 < s) (i : ℕ)
    (hw : ε ≤ remaining s (i+1)) (c : ℝ) (S : ℕ → Ω → ℝ) (ω : Ω) :
    |taylorError c s S i ω| ≤ errorConstant ε *
      (|S (i+1) ω - S i ω| ^ 3 + duration s i * |S (i+1) ω - S i ω| + duration s i ^ 2) := by
  have hg := (duration_mem hs i).1
  have hw' := he.trans_le hw
  have ht := abs_heat_step c hw' hg (S i ω) (S (i+1) ω - S i ω)
  rw [add_sub_cancel, ← remaining_step hs i] at ht
  refine ht.trans ?_
  have hr := one_div_le_one_div_of_le he hw
  have hq := one_div_le_one_div_of_le (show 0 < ε * √ε by positivity)
    (mul_le_mul hw (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _) hw'.le)
  have ea : 2 * (1 / remaining s (i+1)) ≤ errorConstant ε := by
    unfold errorConstant
    exact (mul_le_mul_of_nonneg_left hr (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  have eb : 14 * (1 / (remaining s (i+1) * √(remaining s (i+1)))) ≤ errorConstant ε := by
    unfold errorConstant
    exact (mul_le_mul_of_nonneg_left hq (by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))
  let d := S (i+1) ω - S i ω
  have e₁ := mul_le_mul_of_nonneg_right ea (show 0 ≤ |d| ^ 3 by positivity)
  have eb' : 1 / remaining s (i+1) ≤ errorConstant ε :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ea
  have e₂ := mul_le_mul_of_nonneg_right eb' (mul_nonneg hg (abs_nonneg d))
  have e₃ := mul_le_mul_of_nonneg_right eb (sq_nonneg (duration s i))
  unfold d at e₁ e₂
  rw [div_eq_mul_inv (duration s i ^ 2)]
  simp only [one_div] at e₁ e₂ e₃ ⊢
  linarith only [e₁, e₂, e₃]

theorem SignRow.error_sum (h : SignRow μ ℱ S Y s x c) {ε : ℝ} (he : 0 < ε)
    (j : ℕ) (hj : ε ≤ remaining s j) :
    ∀ᵐ ω ∂μ, (∑ i ∈ range j, |taylorError c s S i ω|) ≤
      errorConstant ε * (10 / √s + 1 / (s+1)) := by
  filter_upwards [h.path_sums j] with ω hp
  refine (sum_le_sum fun i hi => taylorError_le he h.pos i
    (hj.trans (h.clock.antitone (Nat.succ_le_of_lt (mem_range.mp hi)))) c S ω).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold errorConstant; positivity)
  exact (add_le_add (add_le_add hp.1 hp.2.1) hp.2.2).trans_eq (by ring)

end CovarianceLoss.GaussianInterval.Clipped
