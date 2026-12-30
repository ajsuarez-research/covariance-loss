import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.GaussianInterval.TriggerCoverage









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

universe u

section Sample

variable {E : Type u} [MeasurableSpace E] {A : Set E} [DecidablePred (· ∈ A)] {P : Measure E}
  [IsProbabilityMeasure P] {ω : ℕ → E}

omit [MeasurableSpace E] in
theorem hitCount_samplePrefix_of_forall {m : ℕ} (h : ∀ i < m, ω i ∉ A) :
    hitCount A (samplePrefix m ω) = 0 := by
  rw [hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => h i i.2

omit [MeasurableSpace E] in
theorem hitCount_samplePrefix_mono (ω : ℕ → E) :
    Monotone fun n => hitCount A (samplePrefix n ω) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [samplePrefix_succ, hitCount_snoc]
  exact Nat.le_add_right _ _

omit [DecidablePred (· ∈ A)] in
 
theorem ae_exists_mem_of_measure_ne_zero (hA : MeasurableSet A) (hPA : P A ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ i, ω i ∈ A := by
  have h1 (n : ℕ) : (Measure.infinitePi fun _ : ℕ => P) {ω | ¬ ∃ i, ω i ∈ A} ≤ P Aᶜ ^ n := by
    have hm : MeasurableSet {x : Fin n → E | ∀ i, x i ∈ Aᶜ} := by
      have h2 : {x : Fin n → E | ∀ i, x i ∈ Aᶜ} = univ.pi fun _ => Aᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_univ_pi]
      rw [h2]
      exact MeasurableSet.univ_pi fun _ => hA.compl
    calc (Measure.infinitePi fun _ : ℕ => P) {ω | ¬ ∃ i, ω i ∈ A}
        ≤ (Measure.infinitePi fun _ : ℕ => P)
            {ω | samplePrefix n ω ∈ {x : Fin n → E | ∀ i, x i ∈ Aᶜ}} := by
          refine measure_mono fun ω hω i => ?_
          exact fun h => hω ⟨i, h⟩
      _ = (Measure.pi fun _ : Fin n => P) (univ.pi fun _ => Aᶜ) := by
          rw [measure_samplePrefix P hm]
          congr 1
          ext x
          simp only [mem_ofPred_eq, mem_univ_pi]
      _ = P Aᶜ ^ n := by
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : P Aᶜ < 1 := by
    rw [prob_compl_eq_one_sub hA]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hPA
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h3)
    (Eventually.of_forall h1)) zero_le

end Sample

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) {k : ℕ} {ω : ℕ → E}

 
theorem triggerRule_opinion_samplePrefix {m n : ℕ} (hmn : m ≤ n)
    (h : k ≤ hitCount A (samplePrefix m ω)) :
    (triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω) =
      (triggerRule Q₀ ha hA k).opinion m (samplePrefix m ω) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih, samplePrefix_succ]
    exact triggerRule_opinion_snoc_of_le Q₀ ha hA
      (h.trans (hitCount_samplePrefix_mono ω hn)) _



theorem triggerRule_real_samplePrefix {m n : ℕ} (h0 : ∀ i < m, ω i ∉ A) (hm : ω m ∈ A)
    (hn : m + 1 ≤ n) :
    ((triggerRule Q₀ ha hA 1).opinion n (samplePrefix n ω)).real A =
      (a * Q₀.real A + 1) / (a + (m + 1 : ℕ)) := by
  have h1 : hitCount A (samplePrefix m ω) = 0 := hitCount_samplePrefix_of_forall h0
  have h2 : hitCount A (samplePrefix (m + 1) ω) = 1 := by
    rw [samplePrefix_succ, hitCount_snoc, h1, ite_eq_left hm]
  rw [triggerRule_opinion_samplePrefix Q₀ ha hA hn h2.ge, samplePrefix_succ,
    triggerRule_opinion_snoc_of_lt Q₀ ha hA (by omega), polyaRule_real Q₀ ha hA,
    ← samplePrefix_succ, h2, Nat.cast_one]

variable {P : Measure E} [IsProbabilityMeasure P]



theorem ae_exists_freeze (hPA : P A ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ τ : ℕ, 0 < τ ∧ ω (τ - 1) ∈ A ∧
      (∀ i < τ - 1, ω i ∉ A) ∧ ∀ n ≥ τ,
        (triggerRule Q₀ ha hA 1).opinion n (samplePrefix n ω) =
          (triggerRule Q₀ ha hA 1).opinion τ (samplePrefix τ ω) ∧
        ((triggerRule Q₀ ha hA 1).opinion n (samplePrefix n ω)).real A =
          (a * Q₀.real A + 1) / (a + τ) := by
  classical
  filter_upwards [ae_exists_mem_of_measure_ne_zero hA hPA] with ω hω
  have h1 : ∀ i < Nat.find hω, ω i ∉ A := fun i hi => Nat.find_min hω hi
  have h2 : ω (Nat.find hω) ∈ A := Nat.find_spec hω
  refine ⟨Nat.find hω + 1, Nat.succ_pos _, h2, h1, fun n hn => ⟨?_, ?_⟩⟩
  · refine triggerRule_opinion_samplePrefix Q₀ ha hA hn ?_
    rw [samplePrefix_succ, hitCount_snoc, ite_eq_left h2]
    exact Nat.le_add_left _ _
  · exact triggerRule_real_samplePrefix Q₀ ha hA h1 h2 hn



theorem not_tendstoInMeasure_triggerRule (hPA : P A ≠ 0) (hQ : Q₀.real A < 1) :
    ¬ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun n ω => ((triggerRule Q₀ ha hA 1).opinion n (samplePrefix n ω)).real A) atTop
      fun _ => P.real A := by
  intro hT
  have key {m : ℕ} {S : Set (ℕ → E)} (hS : ∀ ω ∈ S, (∀ i < m, ω i ∉ A) ∧ ω m ∈ A)
      (hP : (Measure.infinitePi fun _ : ℕ => P) S ≠ 0) :
      (a * Q₀.real A + 1) / (a + (m + 1 : ℕ)) = P.real A := by
    by_contra hne
    have h1 := hT (ENNReal.ofReal |(a * Q₀.real A + 1) / (a + (m + 1 : ℕ)) - P.real A|)
      (ENNReal.ofReal_pos.2 (abs_pos.2 (sub_ne_zero.2 hne)))
    refine hP (le_antisymm (ge_of_tendsto h1 ?_) zero_le)
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    refine measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq, triggerRule_real_samplePrefix Q₀ ha hA (hS ω hω).1 (hS ω hω).2 hn,
      edist_dist, Real.dist_eq]
  have hη : a * Q₀.real A < a := by nlinarith
  have h0 : (Measure.infinitePi fun _ : ℕ => P) {ω | ω 0 ∈ A} = P A :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) 0).measure_preimage hA.nullMeasurableSet
  have h1 := key (m := 0) (S := {ω | ω 0 ∈ A}) (fun ω hω => ⟨fun i hi => absurd hi (by omega), hω⟩)
    (by rwa [h0])
  have h2 : P Aᶜ ≠ 0 := by
    intro h3
    rw [prob_compl_eq_zero_iff hA] at h3
    have h4 : P.real A = 1 := by rw [measureReal_def, h3, ENNReal.toReal_one]
    rw [h4, div_eq_one_iff_eq (by positivity)] at h1
    push_cast at h1
    linarith
  have h4 : (Measure.infinitePi fun _ : ℕ => P) {ω | ω 0 ∈ Aᶜ ∧ ω 1 ∈ A} = P Aᶜ * P A := by
    have h5 : {x : Fin 2 → E | x 0 ∈ Aᶜ ∧ x 1 ∈ A} = univ.pi ![Aᶜ, A] := by
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two]
      rfl
    have h6 : MeasurableSet {x : Fin 2 → E | x 0 ∈ Aᶜ ∧ x 1 ∈ A} := by
      rw [h5]
      refine MeasurableSet.univ_pi fun i => ?_
      fin_cases i
      · exact hA.compl
      · exact hA
    have h7 := measure_samplePrefix P h6
    rw [h5, Measure.pi_pi, Fin.prod_univ_two] at h7
    rw [← h5] at h7
    exact h7
  have h8 := key (m := 1) (S := {ω | ω 0 ∈ Aᶜ ∧ ω 1 ∈ A})
    (fun ω hω => ⟨fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hω.1, hω.2⟩) (by rw [h4]; exact mul_ne_zero h2 hPA)
  have h9 : 0 ≤ a * Q₀.real A := by positivity
  rw [← h1, div_eq_div_iff (by positivity) (by positivity)] at h8
  push_cast at h8
  nlinarith

end HarmonicRule

end CovarianceLoss.GaussianInterval
