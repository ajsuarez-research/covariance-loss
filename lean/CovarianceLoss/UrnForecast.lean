import CovarianceLoss.CountTails

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.TruncatedUrn

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {L : Type v} {c : E → L} {i : L} [DecidablePred (· ∈ c ⁻¹' {i})]
  {q : Measure E} [IsProbabilityMeasure q]

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem hitCount_append (A : Set E) [DecidablePred (· ∈ A)] {n m : ℕ}
    (x : Fin n → E) (y : Fin m → E) :
    hitCount A (Fin.append x y) = hitCount A x + hitCount A y := by
  simp only [hitCount, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

omit [Nonempty E] in
theorem fair_weight (hq : q.real (c ⁻¹' {i}) = 1 / 2) {n : ℕ} (x : Fin n → E) :
    (2 + (n : ℝ)) * ((polyaRule q two_pos).opinion n x).real (c ⁻¹' {i}) =
      hitCount (c ⁻¹' {i}) x + (1 : ℝ) := by
  have h := (keeps_polyaRule q two_pos c).scaled_weight two_pos i x
  have hw : (polyaRule q two_pos).initialWeight (c ⁻¹' {i}) = q.real (c ⁻¹' {i}) :=
    initialWeight_ofCellKernel two_pos (isCellKernel_id q) _
  rw [h, hw, hq]
  ring

omit [Nonempty E] in
theorem fair_forecast (hq : q.real (c ⁻¹' {i}) = 1 / 2) {n : ℕ} (x : Fin n → E) (ω : ℕ → E) :
    ((polyaRule q two_pos).future n n (withStart x n ω)).real (c ⁻¹' {i}) =
      share n (hitCount (c ⁻¹' {i}) x) (hitCount (c ⁻¹' {i}) (samplePrefix n ω)) := by
  have h := fair_weight hq (Fin.append x (samplePrefix n ω))
  rw [hitCount_append, Nat.cast_add, Nat.cast_add] at h
  change ((polyaRule q two_pos).opinion (n + n) (Fin.append x (samplePrefix n ω))).real _ = _
  rw [share, eq_div_iff (by positivity)]
  linarith

theorem fair_hitCount (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) {n : ℕ} (x : Fin n → E) (j : ℕ) (hj : j ≤ n) :
    (continuation ((polyaRule q two_pos).future n) x).real
      {ω | hitCount (c ⁻¹' {i}) (samplePrefix n ω) = j} =
      (mass n (hitCount (c ⁻¹' {i}) x) j : ℝ) / total n := by
  let k := hitCount (c ⁻¹' {i}) x
  have hk : k ≤ n := hitCount_le x
  have h₁ := fair_weight hq x
  have h₂ : (2 + (n : ℝ)) * (1 - ((polyaRule q two_pos).opinion n x).real (c ⁻¹' {i})) =
      ((n - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk]
    unfold k
    linarith
  have hp : ((polyaRule q two_pos).opinion n x).real (c ⁻¹' {i}) ∈ Ioo (0 : ℝ) 1 := by
    have hs : 0 < 2 + (n : ℝ) := by positivity
    constructor
    · apply pos_of_mul_pos_right _ hs.le
      rw [h₁]
      positivity
    · apply sub_pos.mp
      apply pos_of_mul_pos_right _ hs.le
      rw [h₂]
      positivity
  rw [(polyaRule q two_pos).continuation_hitCount_beta two_pos n x
    (fun _ _ y ↦ polyaRule_smoothing q two_pos _ _ y) hA hp n j]
  rw [h₁, h₂, count_probability _ _ _ _ hj, mass, total, Nat.cast_mul,
    show hitCount (c ⁻¹' {i}) x + (n - k) = n from Nat.add_sub_of_le hk]

theorem fair_mem_interval (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) {n : ℕ} (x : Fin n → E)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let R := polyaRule q two_pos
    let k := hitCount (c ⁻¹' {i}) x
    1 / 2 ∈ equalTailed ((continuation (R.future n) x).map fun ω ↦
      (R.future n n (withStart x n ω)).real (c ⁻¹' {i})) α ↔
      α / 2 ≤ (leftCount n k : ℝ) / total n ∧ α / 2 < (leftCount n (n - k) : ℝ) / total n := by
  intro R k
  unfold R
  simp_rw [fair_forecast hq]
  exact mem_count_interval_iff ((measurable_hitCount hA n).comp (measurable_samplePrefix n))
    (hitCount_le x) (fair_hitCount hA hq x) (fun ω ↦ hitCount_le _) hα

end CovarianceLoss.GaussianInterval.TruncatedUrn
