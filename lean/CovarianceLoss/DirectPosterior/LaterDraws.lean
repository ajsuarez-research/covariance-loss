import CovarianceLoss.DirectPosterior.IdenticallyDistributed















namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E]
  {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]

namespace IsCid

theorem lintegral_draw (h : IsCid q) (x : X) {f : E → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ y, f (y k) ∂continuation q x = ∫⁻ e, f e ∂q 0 (start x) := by
  rw [← h.lintegral_opinion x hf k]
  exact test_conditional (continuation_draw q x k) (f := fun p => f p.2) (hf.comp measurable_snd)

 
theorem map_draw (h : IsCid q) (x : X) (k : ℕ) :
    (continuation q x).map (fun y => y k) = q 0 (start x) := by
  ext A hA
  have h1 := h.lintegral_draw x (measurable_one.indicator hA) k
  rw [Measure.map_apply (measurable_pi_apply k) hA]
  rw [lintegral_indicator_one hA] at h1
  rw [← h1, ← lintegral_indicator_one (measurable_pi_apply k hA)]
  rfl

variable [StandardBorelSpace E] [Nonempty E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]



theorem condExp_draw (h : IsCid q) (x : X) {Φ : E → F} (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (q 0 (start x))) {N k : ℕ} (hk : N ≤ k) :
    (continuation q x)[fun y => Φ (y k) | futureFiltration E x N]
      =ᵐ[continuation q x] featureMean q Φ x N := by
  have h1 : Integrable (fun y : ℕ → E => Φ (y k)) (continuation q x) := by
    refine Integrable.comp_measurable (f := fun y : ℕ → E => y k) ?_ (measurable_pi_apply k)
    rwa [h.map_draw x k]
  have h2 : (continuation q x)[fun y => Φ (y k) | futureFiltration E x k]
      =ᵐ[continuation q x] featureMean q Φ x k :=
    condExp_of_condDistrib (measurable_withStart x k) (measurable_pi_apply k)
      (continuation_draw q x k) (g := fun p => Φ p.2) (hΦ.comp_measurable measurable_snd) h1
  exact ((condExp_condExp_of_le ((futureFiltration E x).mono hk)
    ((futureFiltration E x).le k)).symm.trans (condExp_congr_ae h2)).trans
      ((h.martingale_featureMean x hΦ hi).condExp_ae_eq hk)



theorem condExp_draw_mem (h : IsCid q) (x : X) {A : Set E} (hA : MeasurableSet A) {N k : ℕ}
    (hk : N ≤ k) :
    (continuation q x)[fun y => A.indicator (fun _ => (1 : ℝ)) (y k) | futureFiltration E x N]
      =ᵐ[continuation q x] fun y => (pathOpinion q x N y : Measure E).real A := by
  refine (h.condExp_draw x (Φ := A.indicator fun _ => (1 : ℝ))
    (stronglyMeasurable_const.indicator hA) ((integrable_const 1).indicator hA) hk).trans
      (ae_of_all _ fun y => ?_)
  rw [featureMean, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rfl

end IsCid

end CovarianceLoss.DirectPosterior
