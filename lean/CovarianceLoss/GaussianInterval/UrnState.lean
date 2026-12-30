import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.ContinuationMoments
import CovarianceLoss.GaussianInterval.FrozenTransfer
import CovarianceLoss.GaussianInterval.UrnClock












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath HarmonicRule
open scoped ENNReal Topology

universe u

section Sums

variable {E M : Type*} [AddCommMonoid M]

theorem sum_interleave (g : E → M) (ξ : ℕ → Bool) (u v : ℕ → E) (N : ℕ) :
    ∑ i ∈ Finset.range N, g (interleave ξ u v i) =
      ∑ r ∈ Finset.range (Nat.count (fun l => ξ l = true) N), g (u r) +
        ∑ r ∈ Finset.range (Nat.count (fun l => ξ l = false) N), g (v r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ, Nat.count_succ, interleave]
    cases h : ξ N
    · simp [Finset.sum_range_succ, add_assoc]
    · simp [Finset.sum_range_succ, add_right_comm]

theorem sum_joinedHistory {E : Type u} {n : ℕ} (x : Fin n → E) (g : E → M) (K : ℕ) (p : ℕ → E) :
    ∑ i, g (joinedHistory x K p i) = ∑ i, g (x i) + ∑ l ∈ Finset.range K, g (p l) := by
  unfold joinedHistory
  rw [Fin.sum_univ_add, Finset.sum_range]
  simp only [Fin.append_left, Fin.append_right]

end Sums

section Stop

variable {E : Type u} {A : Set E} [DecidablePred (· ∈ A)] {n : ℕ} {x : Fin n → E}

theorem hitCount_joinedHistory (p : ℕ → E) (K : ℕ) :
    hitCount A (joinedHistory x K p) = hitCount A x + Nat.count (fun l => p l ∈ A) K := by
  induction K with
  | zero =>
    rw [joinedHistory_zero, Nat.count_zero]
    rfl
  | succ K ih => rw [joinedHistory_succ, hitCount_snoc, ih, Nat.count_succ, add_assoc]

 
theorem stopAt_visited_joinedHistory {β : Type*} {Ψ : ∀ m, (Fin m → E) → β} {k : ℕ}
    (hx : hitCount A x = 0) {p : ℕ → E} {N : ℕ} (h0 : Nat.count (fun l => p l ∈ A) N < k)
    (h1 : Nat.count (fun l => p l ∈ A) (N + 1) = k) {K : ℕ} (hK : N + 1 ≤ K) :
    stopAt (visited A k) Ψ (n + K) (joinedHistory x K p) =
      Ψ (n + (N + 1)) (joinedHistory x (N + 1) p) := by
  induction K, hK using Nat.le_induction with
  | base =>
    refine stopAt_joinedHistory_succ_of_notMem (notMem_stoppedBy_visited.2 ?_)
    rwa [hitCount_joinedHistory, hx, zero_add]
  | succ K hK ih =>
    refine (stopAt_joinedHistory_succ_of_mem ?_).trans ih
    rw [stoppedBy_visited]
    change k ≤ hitCount A (joinedHistory x K p)
    rw [hitCount_joinedHistory, hx, zero_add, ← h1]
    exact Nat.count_monotone _ hK

omit [DecidablePred (· ∈ A)] in
theorem interleave_mem_iff {ξ : ℕ → Bool} {u v : ℕ → E} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∉ A)
    (i : ℕ) : interleave ξ u v i ∈ A ↔ ξ i = true := by
  unfold interleave
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => hu _⟩
  · exact ⟨fun h1 => absurd h1 (hv _), fun h1 => absurd h1 h⟩



theorem stopAt_visited_interleave {β : Type*} {Ψ : ∀ m, (Fin m → E) → β} (hx : hitCount A x = 0)
    {ξ : ℕ → Bool} (hξ : {l | ξ l = true}.Infinite) {u v : ℕ → E} (hu : ∀ i, u i ∈ A)
    (hv : ∀ i, v i ∉ A) (j : ℕ) {K : ℕ} (hK : misses ξ j + (j + 1) ≤ K) :
    stopAt (visited A (j + 1)) Ψ (n + K) (joinedHistory x K (interleave ξ u v)) =
      Ψ (n + (misses ξ j + (j + 1)))
        (joinedHistory x (misses ξ j + (j + 1)) (interleave ξ u v)) := by
  have h1 (N : ℕ) : Nat.count (fun l => interleave ξ u v l ∈ A) N =
      Nat.count (fun l => ξ l = true) N := by
    simp only [interleave_mem_iff hu hv]
  refine stopAt_visited_joinedHistory hx (N := misses ξ j + j) ?_ ?_ hK
  · rw [h1]
    exact Nat.lt_succ_of_le (count_le_of_lt hξ (Nat.lt_succ_self _))
  · rw [h1]
    exact (count_misses hξ j).1

end Stop

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {B : ℝ}

 
theorem norm_sub_le_of_smul_eq {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {q r w : H}
    (h : (s + c) • q = s • r + w) (hr : ‖r‖ ≤ B) (hw : ‖w‖ ≤ c * B) :
    ‖q - r‖ ≤ 2 * B * c / s := by
  have hB : 0 ≤ B := (norm_nonneg r).trans hr
  have h1 : (s + c) • (q - r) = w - c • r := by
    rw [smul_sub, h, add_smul]
    abel
  have h2 : (s + c) * ‖q - r‖ ≤ 2 * B * c := by
    calc (s + c) * ‖q - r‖ = ‖w - c • r‖ := by
          rw [← h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖w‖ + ‖c • r‖ := norm_sub_le _ _
      _ ≤ c * B + c * B := by
          rw [norm_smul, Real.norm_of_nonneg hc]
          gcongr
      _ = 2 * B * c := by ring
  rw [le_div_iff₀ hs]
  nlinarith [mul_nonneg hc (norm_nonneg (q - r))]

end Algebra

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {n : ℕ}

 
theorem smul_opinion_polyaRule (x : Fin n → E) :
    ENNReal.ofReal (a + n) • (polyaRule Q₀ ha).opinion n x =
      ENNReal.ofReal a • Q₀ + ∑ i, Measure.dirac (x i) := by
  have h : 0 < a + n := by positivity
  rw [polyaRule_opinion, smul_add, smul_smul, ← ENNReal.ofReal_mul h.le,
    mul_div_cancel₀ _ h.ne', Finset.smul_sum]
  simp only [smul_smul, ← ENNReal.ofReal_mul h.le, mul_inv_cancel₀ h.ne', ENNReal.ofReal_one,
    one_smul]

 
theorem smul_meanFeature_polyaRule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ Q₀)
    (x : Fin n → E) :
    (a + n) • (polyaRule Q₀ ha).meanFeature Φ n x = a • ∫ y, Φ y ∂Q₀ + ∑ i, Φ (x i) := by
  have h : 0 < a + n := by positivity
  rw [meanFeature, integral_polyaRule_opinion Q₀ ha hΦ hi, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ h.ne', mul_inv_cancel₀ h.ne', one_smul]

end HarmonicRule

section State

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} (hA : MeasurableSet A)

omit [MeasurableSingletonClass E] in
include hA in
 
theorem smul_eq_add_cond (ha : 0 ≤ a) : ENNReal.ofReal a • Q₀ =
    ENNReal.ofReal (a * Q₀.real A) • Q₀[|A] + ENNReal.ofReal (a * Q₀.real Aᶜ) • Q₀[|Aᶜ] := by
  ext t ht
  have h1 (s : Set E) : ENNReal.ofReal (Q₀.real s) = Q₀ s := ofReal_measureReal
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul ha, h1, h1, ← cond_add_cond_compl_eq hA Q₀, mul_add]
  ring

variable [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]] (hb : 0 < a * Q₀.real Aᶜ)
  {n : ℕ} (x : Fin n → E)

omit [IsProbabilityMeasure Q₀[|A]] in
include hA in



theorem smul_opinion_eq_add : ENNReal.ofReal (a + n) • (polyaRule Q₀ ha).opinion n x =
    ENNReal.ofReal (a * Q₀.real A) • Q₀[|A] +
      ENNReal.ofReal (a * Q₀.real Aᶜ + n) • (polyaRule Q₀[|Aᶜ] hb).opinion n x := by
  rw [smul_opinion_polyaRule, smul_opinion_polyaRule, smul_eq_add_cond Q₀ hA ha.le, add_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B)

omit [MeasurableSingletonClass E] [CompleteSpace H] in
include ha hb hA hΦ hB in
theorem smul_integral_eq_add_cond : a • ∫ y, Φ y ∂Q₀ =
    (a * Q₀.real A) • ∫ y, Φ y ∂Q₀[|A] + (a * Q₀.real Aᶜ) • ∫ y, Φ y ∂Q₀[|Aᶜ] := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := congrArg (fun μ : Measure E => ∫ y, Φ y ∂μ) (smul_eq_add_cond Q₀ hA ha.le)
  rwa [integral_smul_measure, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hb.le] at h1

include hA hΦ hB in
 
theorem smul_stopped_state {ξ : ℕ → Bool} (hξ : {l | ξ l = true}.Infinite) (u v : ℕ → E) (j : ℕ) :
    (a * Q₀.real Aᶜ + (n + misses ξ j : ℕ) + (a * Q₀.real A + (j + 1 : ℕ))) •
        (polyaRule Q₀ ha).meanFeature Φ (n + (misses ξ j + (j + 1)))
          (joinedHistory x (misses ξ j + (j + 1)) (interleave ξ u v)) =
      (a * Q₀.real Aᶜ + (n + misses ξ j : ℕ)) • (polyaRule Q₀[|Aᶜ] hb).meanFeature Φ
          (n + misses ξ j) (joinedHistory x (misses ξ j) v) +
        ((a * Q₀.real A) • ∫ y, Φ y ∂Q₀[|A] + ∑ r ∈ Finset.range (j + 1), Φ (u r)) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : a * Q₀.real Aᶜ + (n + misses ξ j : ℕ) + (a * Q₀.real A + (j + 1 : ℕ)) =
      a + (n + (misses ξ j + (j + 1)) : ℕ) := by
    have h2 : Q₀.real A + Q₀.real Aᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hA, probReal_univ]
    push_cast
    linear_combination a * h2
  obtain ⟨h3, h4⟩ := count_misses hξ j
  rw [h1, smul_meanFeature_polyaRule Q₀ ha hΦ (hi _), smul_meanFeature_polyaRule _ hb hΦ (hi _),
    sum_joinedHistory, sum_joinedHistory, sum_interleave, h3, h4,
    smul_integral_eq_add_cond Q₀ ha hA hb hΦ hB]
  abel

include hA hΦ hB in


theorem norm_stopped_displacement_sub_le {ξ : ℕ → Bool} (hξ : {l | ξ l = true}.Infinite)
    (u v : ℕ → E) (j : ℕ) :
    ‖((polyaRule Q₀ ha).meanFeature Φ (n + (misses ξ j + (j + 1)))
          (joinedHistory x (misses ξ j + (j + 1)) (interleave ξ u v)) -
        (polyaRule Q₀ ha).meanFeature Φ n x) -
      ((polyaRule Q₀[|Aᶜ] hb).meanFeature Φ (n + misses ξ j) (joinedHistory x (misses ξ j) v) -
        (polyaRule Q₀[|Aᶜ] hb).meanFeature Φ n x)‖ ≤
      2 * B * (2 * (a * Q₀.real A) + (j + 1 : ℕ)) / (a * Q₀.real Aᶜ + n) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hη : 0 ≤ a * Q₀.real A := by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (u 0))
  have hs : 0 < a * Q₀.real Aᶜ + n := by positivity
  have hs' : 0 < a * Q₀.real Aᶜ + (n + misses ξ j : ℕ) := by positivity
  have hm : ‖∫ y, Φ y ∂Q₀[|A]‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := Q₀[|A]) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h1 := norm_sub_le_of_smul_eq (B := B) hs' (by positivity)
    (smul_stopped_state Q₀ ha hA hb x hΦ hB hξ u v j) (norm_meanFeature_le _ hB _ _) (by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη, add_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left hm hη) ((norm_sum_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ B fun r _ => hB _).trans ?_
      rw [Finset.card_range, nsmul_eq_mul])
  have h2 : (a * Q₀.real Aᶜ + n + a * Q₀.real A) • (polyaRule Q₀ ha).meanFeature Φ n x =
      (a * Q₀.real Aᶜ + n) • (polyaRule Q₀[|Aᶜ] hb).meanFeature Φ n x +
        (a * Q₀.real A) • ∫ y, Φ y ∂Q₀[|A] := by
    have h3 : a * Q₀.real Aᶜ + n + a * Q₀.real A = a + n := by
      have h4 : Q₀.real A + Q₀.real Aᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hA, probReal_univ]
      linear_combination a * h4
    rw [h3, smul_meanFeature_polyaRule Q₀ ha hΦ (hi _), smul_meanFeature_polyaRule _ hb hΦ (hi _),
      smul_integral_eq_add_cond Q₀ ha hA hb hΦ hB]
    abel
  have h5 := norm_sub_le_of_smul_eq (B := B) hs hη h2 (norm_meanFeature_le _ hB _ _) (by
    rw [norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hm hη)
  have h6 : 2 * B * (a * Q₀.real A + (j + 1 : ℕ)) / (a * Q₀.real Aᶜ + (n + misses ξ j : ℕ)) ≤
      2 * B * (a * Q₀.real A + (j + 1 : ℕ)) / (a * Q₀.real Aᶜ + n) := by
    refine div_le_div_of_nonneg_left (by positivity) hs ?_
    push_cast
    linarith [(Nat.cast_nonneg (misses ξ j) : (0 : ℝ) ≤ _)]
  calc _ = ‖((polyaRule Q₀ ha).meanFeature Φ (n + (misses ξ j + (j + 1)))
          (joinedHistory x (misses ξ j + (j + 1)) (interleave ξ u v)) -
        (polyaRule Q₀[|Aᶜ] hb).meanFeature Φ (n + misses ξ j) (joinedHistory x (misses ξ j) v)) -
        ((polyaRule Q₀ ha).meanFeature Φ n x - (polyaRule Q₀[|Aᶜ] hb).meanFeature Φ n x)‖ := by
        congr 1
        abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * B * (a * Q₀.real A + (j + 1 : ℕ)) / (a * Q₀.real Aᶜ + n) +
        2 * B * (a * Q₀.real A) / (a * Q₀.real Aᶜ + n) := add_le_add (h1.trans h6) h5
    _ = _ := by ring

end State

end CovarianceLoss.GaussianInterval
