import CovarianceLoss.GaussianInterval.BinaryPrefix
import CovarianceLoss.GaussianInterval.PooledNonoptimality

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps CovarianceLoss.Intervention
open scoped ENNReal

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

namespace HarmonicRule

variable {E : Type u} [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (f : E → ℝ) (R : HarmonicRule E a) {n : ℕ} (x : Fin n → E)

omit [Nonempty E] in
 
theorem historyLaw_one :
    historyLaw R n 1 x = (R.opinion n x).map fun y => Fin.snoc (α := fun _ => E) x y := by
  have h1 : (joinedHistory x 1 : (ℕ → E) → Fin (n + 1) → E) =
      (fun y : E => (Fin.snoc (α := fun _ => E) x y : Fin (n + 1) → E)) ∘ fun p : ℕ → E => p 0 :=
    funext fun p => by
      rw [joinedHistory_succ x 0 p, joinedHistory_zero]
      rfl
  have h2 : Measurable fun y : E => (Fin.snoc (α := fun _ => E) x y : Fin (n + 1) → E) :=
    measurable_of_countable _
  rw [historyLaw, h1, ← Measure.map_map h2 (measurable_pi_apply 0), R.map_continuation_zero]

omit [Nonempty E] in
 
theorem displacement_splice (ha : 0 ≤ a) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∫ z, ‖∫ y, f y ∂((splice R n ha h0 h1).opinion (n + 1) z) - ∫ y, f y ∂(R.opinion n x)‖
        ∂(historyLaw (splice R n ha h0 h1) n 1 x) =
      (1 - u) / (a + n + 1) * ∫ y, ‖f y - ∫ y, f y ∂(R.opinion n x)‖ ∂(R.opinion n x) := by
  set m := ∫ y, f y ∂(R.opinion n x) with hm
  have hs := step_mem ha h0 h1 n
  have h2 : Measurable fun y : E => (Fin.snoc (α := fun _ => E) x y : Fin (n + 1) → E) :=
    measurable_of_countable _
  rw [historyLaw_one, integral_map h2.aemeasurable AEStronglyMeasurable.of_discrete,
    splice_opinion_of_le R n ha h0 h1 le_rfl, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h3 : (splice R n ha h0 h1).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (1 - u) / (a + n + 1)) • R.opinion n x +
        ENNReal.ofReal ((1 - u) / (a + n + 1)) • Measure.dirac y := by
    rw [← splicedOpinion_of_le R n u (le_refl n)]
    exact splicedOpinion_snoc R n u le_rfl x y
  have h4 : ∫ e, f e ∂((splice R n ha h0 h1).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)) =
      (1 - (1 - u) / (a + n + 1)) * m + (1 - u) / (a + n + 1) * f y := by
    rw [h3, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.2 hs.2),
      ENNReal.toReal_ofReal hs.1, smul_eq_mul, smul_eq_mul]
  have h5 : (1 - (1 - u) / (a + n + 1)) * m + (1 - u) / (a + n + 1) * f y - m =
      (1 - u) / (a + n + 1) * (f y - m) := by ring
  simp only [h4, h5, norm_mul, Real.norm_of_nonneg hs.1]





theorem exists_persistence_pooled_minimax_lt (ha : 0 < a)
    (hq : 0 < featureVariance (R.opinion n x) f) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1), ρ ≤ ρ₀ →
      ⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules
          (splice R n ha.le (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) (n + 1),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) <
      ⨆ R' ∈ continuationRules (splice R n ha.le (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) (n + 1),
        quadraticTransportSq
          (midpointKernel (splice R n ha.le (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) ha (n + 1) f ∘ₘ
            historyLaw (splice R n ha.le (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) n 1 x)
          ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) := by
  obtain ⟨e₀, he₀, h⟩ := exists_pooled_minimax_lt f ha (k := 1) (Nat.le_add_left 1 n) x
    (R.opinion n x) hq
  set A := ∫ y, ‖f y - ∫ y, f y ∂(R.opinion n x)‖ ∂(R.opinion n x) with hA
  have hApos : 0 < A := by
    refine lt_of_le_of_ne (integral_nonneg fun y => norm_nonneg _) fun h2 => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg (fun y => norm_nonneg _) Integrable.of_finite).1
      h2.symm
    obtain ⟨e, he, hme⟩ := exists_mean_lt_of_variance_pos (R.opinion n x) hq
    exact hme.ne' (sub_eq_zero.1 (norm_eq_zero.1 (ae_iff_of_countable.1 h3 e he)))
  have hs : (0 : ℝ) < a + n + 1 := by positivity
  refine ⟨e₀ * (a + n + 1) / A, by positivity, fun ρ h0 h1 hρ => ?_⟩
  have h2 := R.displacement_splice f x ha.le (sub_nonneg.2 h1) (sub_le_self 1 h0.le)
  rw [sub_sub_cancel, ← hA] at h2
  refine h _ (by rw [splice_opinion_of_le R n ha.le _ _ le_rfl]) ?_ ?_
  · rw [h2]
    positivity
  · rw [h2, div_mul_eq_mul_div, div_le_iff₀ hs]
    exact (le_div_iff₀ hApos).1 hρ

end HarmonicRule

namespace BinaryPrefix




theorem exists_persistence_pooled_minimax_lt {R : HarmonicRule Bool 1} (h : IsBinaryPrefix R)
    (x : Fin 1 → Bool) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1), ρ ≤ ρ₀ →
      ⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules
          (splice R 1 zero_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) (1 + 1),
        quadraticTransportSq ν
          ((continuation (R'.future 1) x).map (R'.terminalFeature coinValue 1 x)) <
      ⨆ R' ∈ continuationRules
          (splice R 1 zero_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) (1 + 1),
        quadraticTransportSq
          (midpointKernel (splice R 1 zero_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) one_pos
              (1 + 1) coinValue ∘ₘ
            historyLaw (splice R 1 zero_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0.le)) 1 1 x)
          ((continuation (R'.future 1) x).map (R'.terminalFeature coinValue 1 x)) := by
  refine R.exists_persistence_pooled_minimax_lt coinValue x one_pos ?_
  rw [h.opinion_one, featureVariance]
  simp only [Real.norm_eq_abs, sq_abs, coinValue_sq]
  rw [integral_coinValue]
  norm_num

end BinaryPrefix

end CovarianceLoss.GaussianInterval
