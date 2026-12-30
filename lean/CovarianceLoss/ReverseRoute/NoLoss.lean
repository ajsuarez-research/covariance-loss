import CovarianceLoss.ReverseRoute.CovarianceIdentity















namespace CovarianceLoss.ReverseRoute

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass
open Operator

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} (n : ℕ)
  (R : HarmonicRule E a) (ha : 0 < a) (x : Fin n → E) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} (hΦ : StronglyMeasurable Φ)
  (hi : MemLp Φ 2 (R.opinion n x))

include hΦ hi

omit [MeasurableSpace H] [BorelSpace H] in
 
theorem terminal_eq_latentMean_iff_cost :
    ((fun ω => R.terminalFeature Φ n x (observations ω)) =ᵐ[R.jointLaw ha n x] latentMean n Φ 0) ↔
      ∫ ω, ‖latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ ^ 2
        ∂R.jointLaw ha n x = 0 := by
  have h1 : MemLp (fun ω => latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) 2
      (R.jointLaw ha n x) := (memLp_latentMean n R ha x hi 0).sub (memLp_terminal n R ha x hΦ hi)
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h1.norm.integrable_sq]
  refine ⟨fun h => h.mono fun ω hω => ?_, fun h => h.mono fun ω hω => ?_⟩
  · simp only [hω, sub_self, norm_zero, Pi.zero_apply, zero_pow two_ne_zero]
  · exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hω))).symm



theorem terminal_eq_latentMean_iff :
    ((fun ω => R.terminalFeature Φ n x (observations ω)) =ᵐ[R.jointLaw ha n x] latentMean n Φ 0) ↔
      ∀ k, ∀ᵐ y ∂continuation (R.future n) x, R.stepDeficit Φ n k (withStart x k y) = 0 := by
  rw [terminal_eq_latentMean_iff_cost n R ha x hΦ hi]
  have h1 := hasSum_cost n R ha x hΦ hi
  have h2 (k : ℕ) : Integrable (fun y => R.stepDeficit Φ n k (withStart x k y))
      (continuation (R.future n) x) :=
    (trace.integrable_comp (integrable_pathDeficit R ha n x hΦ hi k)).congr
      ((ae_history_memLp R ha n x hΦ hi k).mono fun y hy =>
        trace_deficit ((R.harmonicSteps n).invariant k _) hy)
  have h3 (k : ℕ) : 0 ≤ᵐ[continuation (R.future n) x]
      fun y => R.stepDeficit Φ n k (withStart x k y) := by
    filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
    exact (invariant_variance ((R.harmonicSteps n).invariant k _) hy).2.2.2.1
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · rw [h] at h1
    have h4 := congrFun ((hasSum_zero_iff_of_nonneg fun k =>
      div_nonneg (integral_nonneg_of_ae (h3 k)) (by positivity)).1 h1) k
    have h5 : (a + n + k + 1) * (a + n + k + 2) ≠ 0 := by positivity
    exact (integral_eq_zero_iff_of_nonneg_ae (h3 k) (h2 k)).1
      ((div_eq_zero_iff.1 h4).resolve_right h5)
  · rw [← h1.tsum_eq]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    rw [integral_eq_zero_of_ae (h k), zero_div]



theorem map_terminalFeature_eq_stick
    (h : ∀ k, ∀ᵐ y ∂continuation (R.future n) x, R.stepDeficit Φ n k (withStart x k y) = 0) :
    (continuation (R.future n) x).map (R.terminalFeature Φ n x) =
      (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) := by
  have h1 := R.initialFeature_map ha n x hΦ (F := id) measurable_id
  rw [Function.id_comp] at h1
  rw [h1, ← R.jointLaw_observations ha n x, Measure.map_map
    (R.stronglyMeasurable_terminalFeature hΦ n x).measurable measurable_observations]
  exact Measure.map_congr ((terminal_eq_latentMean_iff n R ha x hΦ hi).2 h)

end CovarianceLoss.ReverseRoute
