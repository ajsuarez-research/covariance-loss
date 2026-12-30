import CovarianceLoss.UrnForecast

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.TruncatedUrn

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {L : Type v} {c : E → L} {i : L} [DecidablePred (· ∈ c ⁻¹' {i})]
  {q P : Measure E} [IsProbabilityMeasure q] [IsProbabilityMeasure P]

noncomputable def coverage (q P : Measure E) [IsProbabilityMeasure q]
    (A : Set E) (n : ℕ) (α : ℝ) : ℝ :=
  let R := polyaRule q two_pos
  (Measure.pi fun _ : Fin n ↦ P).real {x | P.real A ∈ equalTailed
    ((continuation (R.future n) x).map fun ω ↦ (R.future n n (withStart x n ω)).real A) α}

omit [Nonempty E] [StandardBorelSpace E] in
theorem iid_hitCount_half {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hp : P.real A = 1 / 2) {n k : ℕ} (hk : k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ P).real {x | hitCount A x = k} =
      (n.choose k : ℝ) / 2 ^ n := by
  have h := congrArg (fun ν : Measure ℕ ↦ ν.real {k}) (map_hitCount P hA n)
  rw [map_measureReal_apply (measurable_hitCount hA n) (measurableSet_singleton k),
    binomial_real_singleton] at h
  refine h.trans ?_
  change (n.choose k : ℝ) * P.real A ^ k * (1 - P.real A) ^ (n - k) = _
  rw [hp, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num, mul_assoc, ← pow_add,
    Nat.add_sub_of_le hk, div_pow, one_pow, mul_one_div]

theorem checked.coverage_eq (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2)
    {n hi u : ℕ} (h : checked n hi u) (hhi : hi ≤ n) (hlo : n - hi ≤ hi) :
    coverage q P (c ⁻¹' {i}) n (1 / 20) =
      (((chooseSum n (hi + 1)).2 : ℝ) - (chooseSum n (n - hi)).2) / 2 ^ n := by
  let R := polyaRule q two_pos
  let A := c ⁻¹' {i}
  have he (x : Fin n → E) :
      (P.real A ∈ equalTailed ((continuation (R.future n) x).map fun ω ↦
        (R.future n n (withStart x n ω)).real A) (1 / 20)) ↔
      hitCount A x ∈ Finset.Ico (n - hi) (hi + 1) := by
    unfold A R
    rw [hp, Finset.mem_Ico, Nat.lt_succ_iff]
    exact (fair_mem_interval hA hq x
      (show (1 / 20 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)).trans
        (h.accepted (hitCount_le x))
  have hs : (chooseSum n (n - hi)).2 +
      ∑ k ∈ Finset.Ico (n - hi) (hi + 1), n.choose k = (chooseSum n (hi + 1)).2 := by
    rw [chooseSum_snd, chooseSum_snd, Finset.sum_range_add_sum_Ico _ (by omega)]
  trans (Measure.pi fun _ : Fin n ↦ P).real
    {x | hitCount (c ⁻¹' {i}) x ∈ Finset.Ico (n - hi) (hi + 1)}
  · unfold coverage
    apply congrArg (Measure.real (Measure.pi fun _ : Fin n ↦ P))
    ext x
    exact he x
  rw [real_count_finset (measurable_hitCount hA n), ← hs, Nat.cast_add,
    add_sub_cancel_left, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦ iid_hitCount_half hA hp
    (by have := Finset.mem_Ico.mp hk; omega)

theorem checked.coverage_bounds (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2)
    {n hi u : ℕ} (h : checked n hi u) (hhi : hi ≤ n) (hlo : n - hi ≤ hi) :
    coverage q P (c ⁻¹' {i}) n (1 / 20) ∈
      Ioo ((u : ℝ) / 100000) ((u + 1 : ℝ) / 100000) := by
  rw [h.coverage_eq hA hq hp hhi hlo, mem_Ioo, div_lt_div_iff₀ (by norm_num) (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h₁ : (u : ℝ) * 2 ^ n + 100000 * (chooseSum n (n - hi)).2 <
      100000 * (chooseSum n (hi + 1)).2 := by exact_mod_cast h.2.2.1
  have h₂ : 100000 * ((chooseSum n (hi + 1)).2 : ℝ) <
      (u + 1 : ℝ) * 2 ^ n + 100000 * (chooseSum n (n - hi)).2 := by exact_mod_cast h.2.2.2
  constructor <;> linarith

theorem fair_coverage_100 (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2) :
    coverage q P (c ⁻¹' {i}) 100 (1 / 20) ∈ Ioo 0.86678 0.86679 := by
  have h := checked_100.coverage_bounds hA hq hp (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem fair_coverage_1000 (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2) :
    coverage q P (c ⁻¹' {i}) 1000 (1 / 20) ∈ Ioo 0.84530 0.84531 := by
  have h := checked_1000.coverage_bounds hA hq hp (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end CovarianceLoss.GaussianInterval.TruncatedUrn
