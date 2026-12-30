import CovarianceLoss.GaussianInterval.ContinuationCollapse
import CovarianceLoss.GaussianInterval.PolyaExit
import CovarianceLoss.GaussianInterval.TriggerClock
import CovarianceLoss.Intervention.PolicyRule













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

section Spent

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)



theorem norm_centering_le_used {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Ψ : E → F} {B : ℝ} (ha : 0 ≤ a) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    ‖∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Ψ n (samplePrefix n ω)‖ ≤
      2 * B * (a + M.used n (samplePrefix n ω)) / (a + n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ω 0))
  have h0 : ‖∫ y, Ψ y ∂(R.opinion 0 (samplePrefix 0 ω))‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h1 := R.telescoped_centering ha hΨ hB n ω
  have h2 : (a + n) * ‖∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Ψ n (samplePrefix n ω)‖ ≤
        a * (2 * B) + 2 * B * M.used n (samplePrefix n ω) := by
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ a + n), ← norm_smul, h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg ha]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ha
      linarith [Intervention.norm_empiricalMean_le hB hn (samplePrefix n ω)]
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        M.norm_displacement_le hΨ hB i (samplePrefix i ω) (ω i)).trans_eq ?_)
      rw [← Finset.mul_sum, ← M.used_samplePrefix]
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith

 
theorem abs_measureReal_sub_le_used (ha : 0 ≤ a) {A : Set E} (hA : MeasurableSet A) {n : ℕ}
    (hn : 0 < n) (ω : ℕ → E) :
    |(R.opinion n (samplePrefix n ω)).real A -
        empiricalMean (A.indicator fun _ => (1 : ℝ)) n (samplePrefix n ω)| ≤
      (a + M.used n (samplePrefix n ω)) / (a + n) := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := norm_centering_le_used M ha (Ψ := fun y => A.indicator (fun _ => (1 : ℝ)) y - 1 / 2)
    (B := 1 / 2) (hf.sub_const _).stronglyMeasurable (fun y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        norm_num
      · rw [indicator_of_notMem hy, Real.norm_eq_abs]
        norm_num) hn ω
  have h1 : ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - 1 / 2) ∂(R.opinion n (samplePrefix n ω)) =
      (R.opinion n (samplePrefix n ω)).real A - 1 / 2 := by
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA) (integrable_const _),
      integral_indicator_const _ hA, integral_const, probReal_univ]
    simp
  have h2 : empiricalMean (fun y => A.indicator (fun _ => (1 : ℝ)) y - 1 / 2) n
      (samplePrefix n ω) =
        empiricalMean (A.indicator fun _ => (1 : ℝ)) n (samplePrefix n ω) - 1 / 2 := by
    simp only [empiricalMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    field_simp
  rw [h1, h2, sub_sub_sub_cancel_right, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  norm_num

end Spent

section Weights

variable {E : Type u} [MeasurableSpace E]

 
noncomputable def eventWeights {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n)) :
    Weights E where
  toFun n := (S n).indicator fun _ => 1
  measurable n := measurable_const.indicator (hS n)
  nonneg _ x := indicator_nonneg (fun _ _ => zero_le_one) x
  le_one _ _ := indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one

end Weights

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]

section Rule

variable (ha : 0 ≤ a) {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n))



noncomputable def refreshOn : HarmonicRule E a :=
  (Policy.mix (eventWeights hS) Policy.refresh).rule Q₀ ha

 
noncomputable def refreshMixture : Mixture (refreshOn Q₀ ha hS) :=
  Policy.mixture (eventWeights hS) Policy.refresh Q₀ ha

theorem refreshOn_opinion_zero (x : Fin 0 → E) : (refreshOn Q₀ ha hS).opinion 0 x = Q₀ := rfl

variable {n : ℕ} {x : Fin n → E}

theorem refreshOn_smoothing (y : E) : (refreshOn Q₀ ha hS).smoothing n (x, y) =
    ENNReal.ofReal (1 - (S n).indicator (fun _ => 1) x) • Measure.dirac y +
      ENNReal.ofReal ((S n).indicator (fun _ => 1) x) • (refreshOn Q₀ ha hS).opinion n x :=
  (refreshMixture Q₀ ha hS).smoothing_eq n x y

theorem refreshOn_smoothing_of_mem (hx : x ∈ S n) (y : E) :
    (refreshOn Q₀ ha hS).smoothing n (x, y) = (refreshOn Q₀ ha hS).opinion n x := by
  rw [refreshOn_smoothing, indicator_of_mem hx, sub_self, ENNReal.ofReal_zero, zero_smul,
    ENNReal.ofReal_one, one_smul, zero_add]

theorem refreshOn_smoothing_of_notMem (hx : x ∉ S n) (y : E) :
    (refreshOn Q₀ ha hS).smoothing n (x, y) = Measure.dirac y := by
  rw [refreshOn_smoothing, indicator_of_notMem hx, sub_zero, ENNReal.ofReal_one, one_smul,
    ENNReal.ofReal_zero, zero_smul, add_zero]

 
theorem refreshOn_opinion_snoc_of_mem (hx : x ∈ S n) (y : E) :
    (refreshOn Q₀ ha hS).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (refreshOn Q₀ ha hS).opinion n x := by
  have h1 : (1 : ℝ) ≤ a + n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [(refreshOn Q₀ ha hS).update, refreshOn_smoothing_of_mem Q₀ ha hS hx,
    ofReal_smul_add_ofReal_smul (by positivity) (inv_le_one_of_one_le₀ h1)]

 
theorem refreshOn_opinion_block (y : ℕ → E) {m k : ℕ} (hmk : m ≤ k)
    (h : ∀ j, m ≤ j → j < k → joinedHistory x j y ∈ S (n + j)) :
    (refreshOn Q₀ ha hS).opinion (n + k) (joinedHistory x k y) =
      (refreshOn Q₀ ha hS).opinion (n + m) (joinedHistory x m y) := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [joinedHistory_succ]
    exact (refreshOn_opinion_snoc_of_mem Q₀ ha hS (h k hk k.lt_succ_self) _).trans
      (ih fun j h1 h2 => h j h1 (h2.trans k.lt_succ_self))

 
theorem used_refreshMixture (n : ℕ) (ω : ℕ → E) :
    (refreshMixture Q₀ ha hS).used n (samplePrefix n ω) =
      ∑ i ∈ Finset.range n, (S i).indicator (fun _ => (1 : ℝ)) (samplePrefix i ω) :=
  (refreshMixture Q₀ ha hS).used_samplePrefix n ω

end Rule

 
theorem refreshOn_opinion_of_never [MeasurableSingletonClass E] (ha : 0 < a)
    {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n)) {n : ℕ} {x : Fin n → E}
    (h : ∀ m (hm : m < n), restrictHistory hm.le x ∉ S m) :
    (refreshOn Q₀ ha.le hS).opinion n x = (polyaRule Q₀ ha).opinion n x := by
  induction n with
  | zero =>
    rw [refreshOn_opinion_zero, polyaRule_opinion, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.cast_zero, add_zero, add_zero, div_self ha.ne', ENNReal.ofReal_one, one_smul]
  | succ n ih =>
    have h1 : initHistory n x ∉ S n := h n n.lt_succ_self
    have h2 := ih (x := initHistory n x) fun m hm => h m (hm.trans n.lt_succ_self)
    rw [← snoc_initHistory n x, (refreshOn Q₀ ha.le hS).update, (polyaRule Q₀ ha).update,
      refreshOn_smoothing_of_notMem Q₀ ha.le hS h1, polyaRule_smoothing, h2]

section Terminal

variable {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem terminalFeature_eq_of_constant (Φ : E → H) {n : ℕ} {x : Fin n → E} {y : ℕ → E} {m : ℕ}
    (h : ∀ k, m ≤ k → R.opinion (n + k) (joinedHistory x k y) =
      R.opinion (n + m) (joinedHistory x m y)) :
    R.terminalFeature Φ n x y = ∫ z, Φ z ∂R.opinion (n + m) (joinedHistory x m y) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact congrArg (fun q : Measure E => ∫ z, Φ z ∂q) (h k hk).symm

 
theorem map_continuation_zero (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) :
    (continuation (R.future n) x).map (fun y => y 0) = R.opinion n x := by
  rw [continuation, initial_marginal, R.future_zero]

theorem real_continuation_zero (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) {s : Set E}
    (hs : MeasurableSet s) :
    (continuation (R.future n) x).real {y | y 0 ∈ s} = (R.opinion n x).real s := by
  rw [← R.map_continuation_zero n x, map_measureReal_apply (measurable_pi_apply 0) hs]
  rfl

end Terminal

end HarmonicRule

end CovarianceLoss.GaussianInterval
