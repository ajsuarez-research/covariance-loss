import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub

open MeasureTheory Set
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {E : Type*} [MeasurableSpace E]

noncomputable def matchedProduct (P Q : Measure E) : Measure (E × E) :=
  (max (P univ) (Q univ))⁻¹ • P.prod Q

variable (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q]

omit [IsFiniteMeasure P] in
theorem matchedProduct_fst_le : (matchedProduct P Q).fst ≤ P := by
  unfold matchedProduct Measure.fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul]
  have h : (max (P univ) (Q univ))⁻¹ * Q univ ≤ 1 :=
    (mul_le_mul_right (le_max_right _ _) _).trans (ENNReal.inv_mul_le_one _)
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  exact (mul_le_mul_left h _).trans_eq (one_mul _)

omit [IsFiniteMeasure P] in
theorem matchedProduct_snd_le : (matchedProduct P Q).snd ≤ Q := by
  unfold matchedProduct Measure.snd
  rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul]
  have h : (max (P univ) (Q univ))⁻¹ * P univ ≤ 1 :=
    (mul_le_mul_right (le_max_left _ _) _).trans (ENNReal.inv_mul_le_one _)
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  exact (mul_le_mul_left h _).trans_eq (one_mul _)

theorem matchedProduct_mass : matchedProduct P Q univ = min (P univ) (Q univ) := by
  rw [← Measure.fst_univ]
  unfold matchedProduct Measure.fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
    smul_smul, smul_apply, smul_eq_mul, mul_assoc]
  rcases le_total (P univ) (Q univ) with h|h
  · rw [max_eq_right h, min_eq_left h]
    by_cases hz : Q univ = 0
    · rw [hz, nonpos_iff_eq_zero.mp (h.trans hz.le), zero_mul, mul_zero]
    exact ENNReal.inv_mul_cancel_left hz (measure_ne_top _ _)
  · rw [max_eq_left h, min_eq_right h, mul_comm (Q univ)]
    by_cases hz : P univ = 0
    · rw [hz, nonpos_iff_eq_zero.mp (h.trans hz.le), zero_mul, mul_zero]
    exact ENNReal.inv_mul_cancel_left hz (measure_ne_top _ _)

theorem matchedProduct_marginals (he : P univ = Q univ) :
    (matchedProduct P Q).fst = P ∧ (matchedProduct P Q).snd = Q := by
  have hx := matchedProduct_fst_le P Q
  have hy := matchedProduct_snd_le P Q
  let := isFiniteMeasure_of_le _ hx
  let := isFiniteMeasure_of_le _ hy
  exact ⟨Measure.eq_of_le_of_measure_univ_eq hx (by
      rw [Measure.fst_univ, matchedProduct_mass, he, min_self]),
    Measure.eq_of_le_of_measure_univ_eq hy (by
      rw [Measure.snd_univ, matchedProduct_mass, he, min_self])⟩

omit [IsFiniteMeasure P] [IsFiniteMeasure Q] in
theorem complete_partial_coupling [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (π : Measure (E × E)) (hx : π.fst ≤ P) (hy : π.snd ≤ Q) :
    ∃ γ : Measure (E × E), IsProbabilityMeasure γ ∧ γ.fst = P ∧ γ.snd = Q ∧ π ≤ γ := by
  let := isFiniteMeasure_of_le _ hx
  let := isFiniteMeasure_of_le _ hy
  have he : (P - π.fst) univ = (Q - π.snd) univ := by
    rw [Measure.sub_apply .univ hx, Measure.sub_apply .univ hy,
      Measure.fst_univ, Measure.snd_univ, show P univ = 1 from measure_univ,
      show Q univ = 1 from measure_univ]
  obtain ⟨hf, hg⟩ := matchedProduct_marginals _ _ he
  let γ := matchedProduct (P - π.fst) (Q - π.snd) + π
  have h₁ : γ.fst = P := by
    unfold γ
    rw [Measure.fst_add, hf, Measure.sub_add_cancel_of_le hx]
  have h₂ : γ.snd = Q := by
    unfold γ
    rw [Measure.snd_add, hg, Measure.sub_add_cancel_of_le hy]
  exact ⟨γ, ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩, h₁, h₂,
    Measure.le_iff.2 fun s _ ↦ by
      unfold γ
      rw [add_apply]
      exact le_add_self⟩

end CovarianceLoss.HilbertCoupling
