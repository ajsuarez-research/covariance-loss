import CovarianceLoss.StickLaw
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Order.Filter.CountableSeparatingOn




















open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.Dirichlet Agreement.Probability
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

section Shift

variable {X : Type*} [MeasurableSpace X]

 
def shiftBy (k : ℕ) (ω : ℕ → X) (i : ℕ) : X := ω (i + k)



theorem ae_shiftBy_mem_iff (ν : Measure X) [IsProbabilityMeasure ν] {B : Set (ℕ → X)}
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν), (leftShift ω ∈ B ↔ ω ∈ B)) (k : ℕ) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν), (shiftBy k ω ∈ B ↔ ω ∈ B) := by
  induction k with
  | zero => exact Eventually.of_forall fun ω ↦ Iff.rfl
  | succ k ih =>
    have h1 := (measurePreserving_leftShift ν).quasiMeasurePreserving.ae ih
    filter_upwards [h1, h] with ω h1 h2
    exact h1.trans h2

 
theorem measurableSet_limsup_shiftBy {B : Set (ℕ → X)} (hB : MeasurableSet B) :
    MeasurableSet[limsup (fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → X ↦ ω i) inferInstance)
      atTop] (⋂ n, ⋃ k, shiftBy (k + n) ⁻¹' B) := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have he : (⋂ m, ⋃ k, shiftBy (k + m) ⁻¹' B) = ⋂ m, ⋃ k, shiftBy (k + (m + n)) ⁻¹' B := by
    ext ω
    simp only [mem_iInter, mem_iUnion, mem_preimage]
    constructor
    · intro h m
      exact h (m + n)
    · intro h m
      obtain ⟨k, hk⟩ := h m
      refine ⟨k + n, ?_⟩
      rwa [add_assoc, add_comm n m]
  rw [he]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦ ?_
  have hm : MeasurableSpace.comap (shiftBy (X := X) (k + (m + n))) MeasurableSpace.pi ≤
      ⨆ i, ⨆ (_ : i ≥ n), MeasurableSpace.comap (fun ω : ℕ → X ↦ ω i) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (i + (k + (m + n))) (by omega) le_rfl
  exact hm _ ⟨B, hB, rfl⟩




theorem exists_ae_eq_const_of_leftShift (ν : Measure X) [IsProbabilityMeasure ν]
    {F : (ℕ → X) → ℝ} (hF : Measurable F)
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν), F (leftShift ω) = F ω) :
    ∃ c, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν), F ω = c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have hB : MeasurableSet (F ⁻¹' U) := hF hU
  have hinv : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν),
      (leftShift ω ∈ F ⁻¹' U ↔ ω ∈ F ⁻¹' U) := by
    filter_upwards [h] with ω hω
    simp only [mem_preimage, hω]
  have hall : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν),
      ∀ k, (shiftBy k ω ∈ F ⁻¹' U ↔ ω ∈ F ⁻¹' U) :=
    ae_all_iff.2 (ae_shiftBy_mem_iff ν hinv)
  have heq : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ ν),
      (ω ∈ ⋂ n, ⋃ k, shiftBy (k + n) ⁻¹' (F ⁻¹' U) ↔ ω ∈ F ⁻¹' U) := by
    filter_upwards [hall] with ω hω
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h 0
      exact (hω _).1 hk
    · intro h n
      exact ⟨0, (hω _).2 h⟩
  have hi : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → X ↦ ω i) inferInstance)
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (P := fun _ : ℕ ↦ ν) (by fun_prop)
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n ↦ (measurable_pi_apply n).comap_le) hi (measurableSet_limsup_shiftBy hB)
  rw [measure_congr (eventuallyEqSet_iff.2 heq)] at h01
  rcases h01 with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
  · exact Or.inl (mem_ae_iff.2 ((prob_compl_eq_zero_iff hB).2 h1))

end Shift

section Stick

variable {E : Type*} [MeasurableSpace E] {s : ℝ}

 
theorem ae_first_lt_one (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (betaMeasure s 1).prod q), (ω 0).1 < 1 := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have h₀ : (Measure.infinitePi (fun _ : ℕ ↦ (betaMeasure s 1).prod q)).map (fun ω ↦ ω 0) =
      (betaMeasure s 1).prod q := Measure.infinitePi_map_eval _ 0
  have h1 : ∀ᵐ v ∂(betaMeasure s 1).prod q, v.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae ((beta_open_interval s 1).mono fun _ hx ↦ hx.2)
  rw [← h₀] at h1
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h1




theorem exists_ae_eq_const_of_refresh (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {f : ProbabilityMeasure E → ℝ} (hf : Measurable f)
    (h : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q), f (refresh p) = f p.2) :
    ∃ c, ∀ᵐ m ∂stickLaw s hs q, f m = c := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hrec := stick_recursion (iid_shift ((betaMeasure s 1).prod q)) (ae_first_lt_one hs q)
  have hm : Measurable fun ω : ℕ → ℝ × E ↦ (ω 0, stick (shiftDraws ω)) :=
    (measurable_pi_apply 0).prodMk (measurable_stick.comp measurable_shiftDraws)
  have h2 : (Measure.infinitePi (fun _ : ℕ ↦ (betaMeasure s 1).prod q)).map
      (fun ω ↦ (ω 0, stick (shiftDraws ω))) =
        ((betaMeasure s 1).prod q).prod (stickLaw s hs q) :=
    iid_first_tail ((betaMeasure s 1).prod q)
  rw [← h2] at h
  have h3 : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ (betaMeasure s 1).prod q),
      (f ∘ stick) (leftShift ω) = (f ∘ stick) ω := by
    filter_upwards [ae_of_ae_map hm.aemeasurable h, hrec] with ω hω hr
    change f (stick (shiftDraws ω)) = f (stick ω)
    rw [hr]
    exact hω.symm
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_leftShift ((betaMeasure s 1).prod q)
    (hf.comp measurable_stick) h3
  refine ⟨c, ?_⟩
  change ∀ᵐ m ∂(Measure.infinitePi (fun _ : ℕ ↦ (betaMeasure s 1).prod q)).map stick, f m = c
  exact (ae_map_iff measurable_stick.aemeasurable (hf (measurableSet_singleton c))).2 hc

end Stick

end CovarianceLoss.TransportRegion
