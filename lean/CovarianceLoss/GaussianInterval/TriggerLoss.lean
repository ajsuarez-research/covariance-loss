import CovarianceLoss.GaussianInterval.TriggerCoverage
import CovarianceLoss.GaussianInterval.TriggerTime












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath HarmonicRule
open scoped ENNReal NNReal Topology

universe u

 
theorem hasSum_harmonic_tail {s : ℝ} (hs : 0 < s) (J : ℕ) :
    HasSum (fun K : ℕ => if J ≤ K then 1 / ((s + K + 1) * (s + K + 2)) else 0)
      (1 / (s + J + 1)) := by
  have h0 (K : ℕ) : 0 ≤ if J ≤ K then 1 / ((s + K + 1) * (s + K + 2)) else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg h0, ← tendsto_add_atTop_iff_nat J]
  have h1 (m : ℕ) : ∑ K ∈ Finset.range (m + J),
      (if J ≤ K then 1 / ((s + K + 1) * (s + K + 2)) else 0) =
        1 / (s + J + 1) - 1 / (s + J + m + 1) := by
    induction m with
    | zero =>
      rw [Nat.zero_add, Nat.cast_zero, add_zero, sub_self]
      exact Finset.sum_eq_zero fun K hK => ite_eq_right (not_le.2 (Finset.mem_range.1 hK))
    | succ m ih =>
      rw [show m + 1 + J = m + J + 1 by omega, Finset.sum_range_succ, ih,
        ite_eq_left (Nat.le_add_left J m)]
      have h2 : s + J + m + 1 ≠ 0 := by positivity
      have h3 : s + J + m + 1 + 1 ≠ 0 := by positivity
      have h4 : s + J + 1 ≠ 0 := by positivity
      push_cast
      have h5 : s + (m + J) + 1 = s + J + m + 1 := by ring
      have h6 : s + (m + J) + 2 = s + J + m + 1 + 1 := by ring
      have h7 : s + J + (m + 1) + 1 = s + J + m + 1 + 1 := by ring
      rw [h5, h6, h7]
      field_simp
      ring
  simp only [h1]
  have h2 : Tendsto (fun m : ℕ => 1 / (s + J + m + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  simpa using h2.const_sub (1 / (s + J + 1))

section Waiting

variable {E : Type u} {A : Set E} {n : ℕ}

 
noncomputable def waitingTime (A : Set E) (p : ℕ → E) : ℕ := sInf {i | p i ∈ A} + 1

theorem notMem_of_lt_waitingTime {p : ℕ → E} {i : ℕ} (hi : i + 1 < waitingTime A p) : p i ∉ A :=
  fun h => (Nat.sInf_le (s := {i | p i ∈ A}) h).not_gt (Nat.lt_of_succ_lt_succ hi)

theorem visitTime_eq {p : ℕ → E} (h : ∃ i, p i ∈ A) :
    visitTime A n p = (n + waitingTime A p : ℕ) := by
  have h1 : p (sInf {i | p i ∈ A}) ∈ A := Nat.sInf_mem (s := {i | p i ∈ A}) h
  refine le_antisymm (iInf₂_le (κ := fun i => p i ∈ A) (sInf {i | p i ∈ A}) h1)
    (le_iInf₂ fun i hi => ?_)
  have h2 : sInf {i | p i ∈ A} ≤ i := Nat.sInf_le hi
  rw [waitingTime]
  exact_mod_cast (by omega : n + (sInf {i | p i ∈ A} + 1) ≤ n + i + 1)

end Waiting

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) {k n : ℕ} {x : Fin n → E} {f : E → ℝ} {B : ℝ}

section Path

variable (hx : hitCount A x + 1 = k) {p : ℕ → E}

include hx

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem hitCount_lt_of_lt_waitingTime {K : ℕ} (hK : K < waitingTime A p) :
    hitCount A (joinedHistory x K p) < k := by
  rw [hitCount_joinedHistory_of_forall fun i hi =>
    notMem_of_lt_waitingTime (lt_of_le_of_lt (Nat.succ_le_of_lt hi) hK), ← hx]
  exact Nat.lt_succ_self _

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem le_hitCount_of_waitingTime_le (hp : ∃ i, p i ∈ A) {K : ℕ} (hK : waitingTime A p ≤ K) :
    k ≤ hitCount A (joinedHistory x K p) := by
  rw [← hx]
  exact lt_hitCount_joinedHistory (Nat.lt_of_succ_le hK)
    (Nat.sInf_mem (s := {i | p i ∈ A}) hp)

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem triggerRule_opinion_of_waitingTime_le [MeasurableSingletonClass E] (hp : ∃ i, p i ∈ A)
    {K : ℕ} (hK : waitingTime A p ≤ K) :
    (triggerRule Q₀ ha hA k).opinion (n + K) (joinedHistory x K p) =
      (triggerRule Q₀ ha hA k).opinion (n + waitingTime A p)
        (joinedHistory x (waitingTime A p) p) := by
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [← ih, joinedHistory_succ]
    exact triggerRule_opinion_snoc_of_le Q₀ ha hA (le_hitCount_of_waitingTime_le hx hp hK) _

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem pathStepLoss_triggerRule [MeasurableSingletonClass E] (hp : ∃ i, p i ∈ A) (K : ℕ) :
    pathStepLoss ((triggerRule Q₀ ha hA k).future n)
        ((triggerRule Q₀ ha hA k).futureSmoothing n) f x K p =
      if waitingTime A p ≤ K then Var[f; (triggerRule Q₀ ha hA k).opinion (n + waitingTime A p)
        (joinedHistory x (waitingTime A p) p)] else 0 := by
  set T := triggerRule Q₀ ha hA k with hT
  have := T.markov_opinion (n + K)
  have h1 : pathStepLoss (T.future n) (T.futureSmoothing n) f x K p =
      ∫ y, Var[f; T.smoothing (n + K) (joinedHistory x K p, y)]
        ∂(T.opinion (n + K) (joinedHistory x K p)) := rfl
  rw [h1]
  split_ifs with hK
  · have h2 := le_hitCount_of_waitingTime_le hx hp hK
    simp only [hT, triggerRule_smoothing_of_le Q₀ ha hA h2]
    rw [integral_const, ← hT, probReal_univ, one_smul,
      triggerRule_opinion_of_waitingTime_le Q₀ ha hA hx hp hK]
  · have h2 := hitCount_lt_of_lt_waitingTime hx (not_le.1 hK)
    simp only [hT, triggerRule_smoothing_of_lt Q₀ ha hA h2]
    have h3 (y : E) : Var[f; Measure.dirac y] = 0 := variance_dirac y
    simp only [h3, integral_zero]

end Path

variable (hx : hitCount A x + 1 = k) (hη : 0 < a * Q₀.real A + hitCount A x) (hf : Measurable f)
  (hB : ∀ x, |f x| ≤ B)

include hx hη hf hB




theorem futureLoss_triggerRule :
    (triggerRule Q₀ ha hA k).futureLoss f n x = n * ∫ p,
      Var[f; (triggerRule Q₀ ha hA k).opinion (n + waitingTime A p)
        (joinedHistory x (waitingTime A p) p)] / (a + (n + waitingTime A p : ℕ) + 1)
        ∂(continuation ((triggerRule Q₀ ha hA k).future n) x) := by
  have hs : 0 < a + n := by positivity
  set T := triggerRule Q₀ ha hA k with hT
  set μ := continuation (T.future n) x with hμ
  have hP := (T.harmonicSteps n).harmonicPath hs.le hf hB x
  have hvis := ae_exists_visit Q₀ ha hA (k := k) (x := x) (by omega) hη
  set D := pathStepLoss (T.future n) (T.futureSmoothing n) f x with hD
  have hD0 (K : ℕ) (p : ℕ → E) : 0 ≤ D K p := integral_nonneg fun y => variance_nonneg _ _
  have hDB (K : ℕ) : ∫ p, D K p ∂μ ≤ B ^ 2 := by
    have h1 : ∀ᵐ p ∂μ, D K p ≤ B ^ 2 := by
      filter_upwards [hP.loss_le hs K, hP.square_bound K] with p h1 h2
      nlinarith [sq_nonneg (pathMean (T.future n) f x K p)]
    have h2 := integral_mono_ae (hP.integrable_loss hs K) (integrable_const (B ^ 2)) h1
    rwa [integral_const, probReal_univ, one_smul] at h2
  have hDi (K : ℕ) : 0 ≤ ∫ p, D K p ∂μ := integral_nonneg (hD0 K)
  have hc (K : ℕ) : 0 < (a + n + K + 1) * (a + n + K + 2) := by positivity
  have hsum : HasSum (fun K : ℕ => ∫ p, D K p / ((a + n + K + 1) * (a + n + K + 2)) ∂μ)
      (∫ p, ∑' K : ℕ, D K p / ((a + n + K + 1) * (a + n + K + 2)) ∂μ) := by
    refine hasSum_integral_of_summable_integral_norm
      (fun K => (hP.integrable_loss hs K).div_const _) ?_
    refine (summable_harmonic_loss hs.le hDi hDB).congr fun K => ?_
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact (Real.norm_of_nonneg (div_nonneg (hD0 K p) (hc K).le)).symm
  have hpath : ∀ᵐ p ∂μ, ∑' K : ℕ, D K p / ((a + n + K + 1) * (a + n + K + 2)) =
      Var[f; T.opinion (n + waitingTime A p) (joinedHistory x (waitingTime A p) p)] /
        (a + (n + waitingTime A p : ℕ) + 1) := by
    filter_upwards [hvis] with p hp
    set V := Var[f; T.opinion (n + waitingTime A p) (joinedHistory x (waitingTime A p) p)] with hV
    have h1 := (hasSum_harmonic_tail hs (waitingTime A p)).mul_left V
    have h2 : V * (1 / (a + n + waitingTime A p + 1)) =
        V / (a + (n + waitingTime A p : ℕ) + 1) := by
      push_cast
      rw [mul_one_div]
      congr 1
      ring
    rw [h2] at h1
    rw [← h1.tsum_eq]
    refine tsum_congr fun K => ?_
    rw [hD, hT, pathStepLoss_triggerRule Q₀ ha hA hx hp K, ← hT, ← hV]
    split_ifs
    · rw [mul_one_div]
    · rw [zero_div, mul_zero]
  have h3 : T.futureLoss f n x =
      n * ∑' K : ℕ, (∫ p, D K p ∂μ) / ((a + n + K + 1) * (a + n + K + 2)) := rfl
  rw [h3, ← integral_congr_ae hpath, ← hsum.tsum_eq]
  congr 1
  exact tsum_congr fun K => (integral_div _ _).symm



theorem integral_abs_variance_visit_sub_le (v : ℝ) :
    Integrable (fun p => |Var[f; (triggerRule Q₀ ha hA k).opinion (n + waitingTime A p)
        (joinedHistory x (waitingTime A p) p)] - v|)
        (continuation ((triggerRule Q₀ ha hA k).future n) x) ∧
      ∫ p, |Var[f; (triggerRule Q₀ ha hA k).opinion (n + waitingTime A p)
        (joinedHistory x (waitingTime A p) p)] - v|
        ∂(continuation ((triggerRule Q₀ ha hA k).future n) x) ≤
      |Var[f; (triggerRule Q₀ ha hA k).opinion n x] - v| + 5 * B ^ 2 / √(a + n) := by
  set T := triggerRule Q₀ ha hA k with hT
  set μ := continuation (T.future n) x with hμ
  have hvis := ae_exists_visit Q₀ ha hA (k := k) (x := x) (by omega) hη
  have hK (K : ℕ) := T.integrable_abs_variance_sub ha hf hB x K v
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun K => |Var[f; T.opinion (n + K) (joinedHistory x K p)] - v|)
      atTop (𝓝 |Var[f; T.opinion (n + waitingTime A p) (joinedHistory x (waitingTime A p) p)] -
        v|) := by
    filter_upwards [hvis] with p hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (waitingTime A p)] with K hK
    rw [hT, triggerRule_opinion_of_waitingTime_le Q₀ ha hA hx hp hK]
  have hbd (K : ℕ) : ∀ᵐ p ∂μ, ‖|Var[f; T.opinion (n + K) (joinedHistory x K p)] - v|‖ ≤
      B ^ 2 + |v| := by
    refine ae_of_all _ fun p => ?_
    have := T.markov_opinion (n + K)
    have h1 := variance_le_sq_of_abs_le (P := T.opinion (n + K) (joinedHistory x K p)) hf hB
    have h2 := variance_nonneg f (T.opinion (n + K) (joinedHistory x K p))
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h2]
    linarith
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop (fun K => (hK K).1.1) hlim
  have h1 := tendsto_integral_of_dominated_convergence (fun _ => B ^ 2 + |v|)
    (fun K => (hK K).1.1) (integrable_const _) hbd hlim
  refine ⟨Integrable.of_bound hmeas (B ^ 2 + |v|) ?_, le_of_tendsto' h1 fun K => (hK K).2⟩
  filter_upwards [hlim, ae_all_iff.2 hbd] with p h2 h3
  exact le_of_tendsto' h2.norm h3

end HarmonicRule

end CovarianceLoss.GaussianInterval
