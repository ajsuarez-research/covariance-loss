import CovarianceLoss.GaussianInterval.TriggerStates
import CovarianceLoss.Interior.VanishingDisplacement












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

section Visits

variable {E : Type*} [MeasurableSpace E] {A : Set E}

 
def visitsBefore (A : Set E) (m : ℕ) : Set (ℕ → E) := {ω | ∃ i < m, ω i ∈ A}

theorem measurableSet_visitsBefore (hA : MeasurableSet A) (m : ℕ) :
    MeasurableSet[prefixFiltration E m] (visitsBefore A m) := by
  have h1 : visitsBefore A m =
      samplePrefix m ⁻¹' (⋃ i : Fin m, (fun x : Fin m → E => x i) ⁻¹' A) := by
    ext ω
    simp only [visitsBefore, mem_ofPred_eq, mem_preimage, mem_iUnion]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  rw [h1]
  exact comap_measurable (samplePrefix m)
    (MeasurableSet.iUnion fun i => measurable_pi_apply i hA)

theorem measure_visitsBefore {P : Measure E} [IsProbabilityMeasure P] (hPA : P A = 0) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P) (visitsBefore A m) = 0 := by
  have h1 (i : ℕ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ω i ∉ A :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hPA)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_all_iff.2 h1] with ω hω
  rintro ⟨i, _, hi⟩
  exact hω i hi

end Visits

section Hybrid

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}

 
theorem hybridLaw_apply (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P] (n : ℕ)
    {S : Set (ℕ → E)} (hS : MeasurableSet S) :
    hybridLaw R P n S = ∫⁻ x, continuation (R.future n) x {y | joinedPath x y ∈ S}
      ∂(Measure.pi fun _ : Fin n => P) := by
  rw [← lintegral_indicator_one hS, lintegral_hybridLaw R P n (measurable_one.indicator hS)]
  refine lintegral_congr fun x => ?_
  have h1 : MeasurableSet {y : ℕ → E | joinedPath x y ∈ S} :=
    ((measurable_joinedPath n).comp measurable_prodMk_left) hS
  rw [← lintegral_indicator_one h1]
  rfl

end Hybrid

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) {k : ℕ} (hk : 0 < k) {P : Measure E} [IsProbabilityMeasure P]
  (hPA : P A = 0)

include hk hPA



theorem hybridLaw_visitsBefore (n j : ℕ) :
    hybridLaw (triggerRule Q₀ ha hA k) P n (visitsBefore A (n + j)) =
      ENNReal.ofReal (1 - ∏ m ∈ Finset.range j, (1 - a * Q₀.real A / (a + n + m))) := by
  have hS : MeasurableSet (visitsBefore A (n + j)) :=
    (prefixFiltration E).le (n + j) _ (measurableSet_visitsBefore hA (n + j))
  rw [hybridLaw_apply _ P n hS]
  have h1 (i : Fin n) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), x i ∉ A :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => P) i).ae
      (measure_eq_zero_iff_ae_notMem.1 hPA)
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P),
      continuation ((triggerRule Q₀ ha hA k).future n) x
        {y | joinedPath x y ∈ visitsBefore A (n + j)} =
      ENNReal.ofReal (1 - ∏ m ∈ Finset.range j, (1 - a * Q₀.real A / (a + n + m))) := by
    filter_upwards [ae_all_iff.2 h1] with x hx
    have hx0 : hitCount A x = 0 := by
      rw [hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => hx i
    have h3 : {y | joinedPath x y ∈ visitsBefore A (n + j)} =
        {y : ℕ → E | ∀ i < j, y i ∉ A}ᶜ := by
      ext y
      simp only [visitsBefore, mem_ofPred_eq, mem_compl_iff, not_forall, not_not]
      constructor
      · rintro ⟨i, hi, h⟩
        by_cases hin : i < n
        · rw [joinedPath, dite_eq_left hin] at h
          exact absurd h (hx _)
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hin)
          rw [joinedPath_tail] at h
          exact ⟨m, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨n + i, by omega, by rwa [joinedPath_tail]⟩
    have h4 := real_avoids Q₀ ha hA (hx0.trans_lt hk) j
    rw [hx0, Nat.cast_zero, add_zero] at h4
    rw [h3, ← ofReal_measureReal, probReal_compl_eq_one_sub (measurableSet_avoids hA j), h4]
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

 
theorem tendsto_hybridLaw_visitsBefore {κ : ℝ} (hκ : 1 ≤ κ) :
    Tendsto (fun n : ℕ => hybridLaw (triggerRule Q₀ ha hA k) P n (visitsBefore A ⌊κ * n⌋₊)) atTop
      (𝓝 (ENNReal.ofReal (1 - κ ^ (-(a * Q₀.real A))))) := by
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hη : 0 ≤ a * Q₀.real A := by positivity
  have hs : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun n : ℕ => ((a + n) + (⌊κ * n⌋₊ - n : ℕ)) / (a + n)) atTop (𝓝 κ) := by
    have h2 : Tendsto (fun n : ℕ => (⌊κ * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 κ) :=
      (tendsto_nat_floor_mul_div_atTop hκ0.le).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h4 := (h3.add h2).div (h3.add_const 1) (by norm_num)
    rw [zero_add, zero_add, div_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.div_apply]
    rw [← add_div, div_add_one hn0, div_div_div_cancel_right₀ hn0,
      Nat.cast_sub (le_floor_mul hκ n)]
    congr 1
    ring
  have h1 := (tendsto_prod_one_sub_div hη hs hκ0 hj).const_sub 1
  refine (ENNReal.tendsto_ofReal h1).congr fun n => ?_
  rw [← hybridLaw_visitsBefore Q₀ ha hA hk hPA, Nat.add_sub_of_le (le_floor_mul hκ n)]



theorem not_windowContiguity_triggerRule (hη : 0 < a * Q₀.real A) {κ : ℝ} (hκ : 1 < κ) :
    ¬ WindowContiguity (triggerRule Q₀ ha hA k) P κ := by
  intro h
  have h1 := h (fun n => visitsBefore A ⌊κ * n⌋₊) (fun n => measurableSet_visitsBefore hA _)
    (by simp only [measure_visitsBefore hPA, tendsto_const_nhds])
  have h2 := tendsto_nhds_unique h1 (tendsto_hybridLaw_visitsBefore Q₀ ha hA hk hPA hκ.le)
  rw [eq_comm, ENNReal.ofReal_eq_zero] at h2
  have h3 := Real.rpow_lt_one_of_one_lt_of_neg hκ (neg_neg_of_pos hη)
  linarith

end HarmonicRule

namespace ThreeState

variable {a : ℝ} (Q₀ : Measure (Fin 3)) [IsProbabilityMeasure Q₀] (ha : 0 < a)




theorem centering_without_contiguity (hη : 0 < a * Q₀.real {2}) :
    (∀ g : Fin 3 → ℝ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n : ℕ =>
        √n * (∫ y, g y ∂((rule Q₀ ha).opinion n (samplePrefix n ω)) -
          empMean g n (samplePrefix n ω))) atTop (𝓝 0)) ∧
      ∀ κ : ℝ, 1 < κ → ¬ WindowContiguity (rule Q₀ ha) law κ := by
  refine ⟨fun g => ?_, fun κ hκ => ?_⟩
  · exact HarmonicRule.ae_tendsto_displacement_triggerRule (P := law) Q₀ ha measurableSet_trigger
      one_pos law_trigger (measurable_of_finite g) (B := ∑ j, |g j|) fun x =>
        Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (Finset.mem_univ x)
  · exact HarmonicRule.not_windowContiguity_triggerRule Q₀ ha measurableSet_trigger one_pos
      law_trigger hη hκ

end ThreeState

end CovarianceLoss.GaussianInterval
