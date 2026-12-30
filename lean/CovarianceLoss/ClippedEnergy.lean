import CovarianceLoss.ClippedSeries
import CovarianceLoss.FourthProjection

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

variable [IsProbabilityMeasure μ]

theorem SignRow.summed_energy (h : SignRow μ ℱ S Y s x c) :
    Summable (fun i => ∫ ω, (S (i+1) ω - S i ω) ^ 2 ∂μ) ∧
    (∑' i, ∫ ω, (S (i+1) ω - S i ω) ^ 2 ∂μ) ≤ 1 := by
  have hh := Summable.of_nonneg_of_le
    (fun i => integral_nonneg fun ω => sq_nonneg (S (i+1) ω - S i ω))
    h.clock.controlled.energy h.sum_duration.summable
  exact ⟨hh, (hh.tsum_le_tsum h.clock.controlled.energy
    h.sum_duration.summable).trans_eq h.sum_duration.tsum_eq⟩

theorem SignRow.fourth_energy (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    (∑ i ∈ range j, ∫ ω, (S (i+1) ω - S i ω) ^ 4 ∂μ) ≤
      4 / s * (∑' i, ∫ ω, (S (i+1) ω - S i ω) ^ 2 ∂μ) := by
  have hs := h.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.summed_energy.1.sum_le_tsum (range j)
    (fun i _ => integral_nonneg fun _ => sq_nonneg _)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hm := (h.clock.row (i+1)).memLp_increment (Nat.lt_succ_self i)
  rw [← integral_const_mul]
  have hi := (hm 4).integrable_norm_pow (by decide : 4 ≠ 0)
  simp only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] at hi
  refine integral_mono_ae hi ((hm 2).integrable_sq.const_mul _) ?_
  filter_upwards [h.jump i] with ω hj
  have ht := pow_le_pow_left₀ (abs_nonneg _) (jump_le hs i hj).1 2
  rw [sq_abs, div_pow, Real.sq_sqrt hs.le, show (2:ℝ) ^ 2 = 4 by norm_num] at ht
  rw [show 4 = 2+2 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem SignRow.centered_square (h : SignRow μ ℱ S Y s x c) (i : ℕ) :
    Integrable (fun ω => ((S (i+1) ω - S i ω) ^ 2 - bracket s x Y i ω) ^ 2) μ ∧
    (∫ ω, ((S (i+1) ω - S i ω) ^ 2 - bracket s x Y i ω) ^ 2 ∂μ) ≤
      ∫ ω, (S (i+1) ω - S i ω) ^ 4 ∂μ := by
  have hm := HilbertCoupling.norm_sq_memLp_two
    ((h.clock.row (i+1)).memLp_increment (Nat.lt_succ_self i) 4)
  simp only [Real.norm_eq_abs, sq_abs] at hm
  have hu := (hm.condExp (m := ℱ i) (by norm_num)).ae_eq (h.variance i)
  have he := HilbertCoupling.orthogonality_cost (ℱ.le i) hm (h.variance i).symm 0
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, ← pow_mul, Nat.reduceMul] at he
  refine ⟨(hm.sub hu).integrable_sq, ?_⟩
  rw [he]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

theorem SignRow.transform_fourth (h : SignRow μ ℱ S Y s x c) {ε : ℝ} (he : 0 < ε)
    (j : ℕ) (hj : ε ≤ remaining s j) :
    ∫ ω, transform S (bracket s x Y) (halfCurvature c (remaining s) S) j ω ^ 2 ∂μ ≤
      (1 / √ε) ^ 2 * (∑ i ∈ range j, ∫ ω, (S (i+1) ω - S i ω) ^ 4 ∂μ) := by
  have hb := transform_martingale h.clock.row
    (halfCurvature_adapted h.clock.row h.clock.positive c)
    (fun i => ae_of_all _ (halfCurvature_bound h.clock.positive c S i))
    h.clock.jump h.clock.ceiling
  induction j with
  | zero => simp [transform]
  | succ i ih =>
    have ih' := ih (hj.trans (h.clock.antitone (Nat.le_succ i)))
    have ht := hb.second_moment_succ i
    simp only [Real.norm_eq_abs, sq_abs] at ht
    rw [ht, sum_range_succ, mul_add]
    refine add_le_add ih' ?_
    have hp := (hb.memLp_increment i 2).integrable_sq
    obtain ⟨hi,hu⟩ := h.centered_square i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono hp (hi.const_mul _) fun ω => ?_
    simp only [transform_step, mul_pow]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((halfCurvature_bound h.clock.positive c S i ω).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr he)
        (Real.sqrt_le_sqrt (hj.trans (h.clock.antitone (Nat.le_succ i)))))) 2

theorem SignRow.transform_energy (h : SignRow μ ℱ S Y s x c) {ε : ℝ} (he : 0 < ε)
    (j : ℕ) (hj : ε ≤ remaining s j) :
    ∫ ω, transform S (bracket s x Y) (halfCurvature c (remaining s) S) j ω ^ 2 ∂μ ≤
      4 * (1 / √ε) ^ 2 / s := by
  have hs := h.pos
  refine (h.transform_fourth he j hj).trans ?_
  have ht := (h.fourth_energy j).trans
    (mul_le_of_le_one_right (by positivity) h.summed_energy.2)
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring)

end CovarianceLoss.GaussianInterval.Clipped
