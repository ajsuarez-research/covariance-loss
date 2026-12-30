import CovarianceLoss.PrintedSteps.MidpointEveryTime
import CovarianceLoss.PrintedSteps.MidpointInterval















namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.PrintedSteps
open scoped ENNReal Topology InnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace H] {Φ : E → H}

 
theorem blendLaw_eq_map_mixture {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hi : Integrable Φ q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    blendLaw s hs q t Φ = (stickLaw s hs q).map fun p : ProbabilityMeasure E =>
      ∫ y, Φ y ∂(ENNReal.ofReal (1 - t) • q + ENNReal.ofReal t • (p : Measure E)) := by
  have hm : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_of_rectangles hs (rectangles_of_beta hs (stickLaw_beta hs q))
  have hi' : Integrable Φ (evaluation E ∘ₘ stickLaw s hs q) := by rwa [hm]
  refine Measure.map_congr ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi'] with p hp
  rw [evaluation_apply] at hp
  rw [integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (hp.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]

 
theorem interval_bound_eq (t p : ℝ) :
    t ^ 2 + (1 - 2 * t) * p = t * (1 - t) - 2 * (1 / 2 - t) * (t - p) := by
  ring

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [BorelSpace H]
  [SecondCountableTopology H] (R : HarmonicRule E a)





theorem centered_midpoint_minimax (ha : 0 < a) {N : ℕ} (x : Fin N → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    let m := ∫ y, Φ y ∂(R.opinion N x)
    ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) ≤
        ⨆ L ∈ continuationLaws R Φ N x, wassersteinTwo ν (L.map fun u => u - m) ∧
      (⨆ L ∈ continuationLaws R Φ N x, wassersteinTwo ν (L.map fun u => u - m) =
          ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) ↔
        ν = (stickLaw (a + N) (by positivity) (R.opinion N x)).map
          fun p : ProbabilityMeasure E => (1 / 2 : ℝ) • (∫ y, Φ y ∂(p : Measure E) - m)) := by
  intro m
  have hm1 : Measurable fun u : H => u + m := measurable_id.add_const m
  have hm2 : Measurable fun u : H => u - m := measurable_id.sub_const m
  let ν' := ν.map fun u => u + m
  have hν' : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  have hν : ν'.map (fun u => u - m) = ν := by
    rw [Measure.map_map hm2 hm1]
    convert Measure.map_id
    funext u
    exact add_sub_cancel_right u m
  have hW (L : Measure H) : wassersteinTwo ν (L.map fun u => u - m) = wassersteinTwo ν' L := by
    have h := quadraticTransportSq_rescale ν' L one_ne_zero m
    simp only [one_smul, one_pow, ENNReal.ofReal_one, one_mul, hν] at h
    rw [wassersteinTwo, wassersteinTwo, h]
  simp only [hW]
  have h := iSup_wassersteinTwo_eq_iff_all R x ha hΦ hi ν'
  refine ⟨h.1, h.2.trans ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rw [← hν, h1, midpointLaw, Measure.map_map hm2 ?_]
    · congr 1
      funext p
      simp only [Function.comp_apply]
      module
    · exact ((hΦ.integral_kernel (κ := evaluation E)).measurable.const_add _).const_smul _
  · change ν.map (fun u => u + m) = _
    rw [h1, midpointLaw, Measure.map_map hm1 ?_]
    · congr 1
      funext p
      simp only [Function.comp_apply]
      module
    · exact ((hΦ.integral_kernel (κ := evaluation E)).measurable.sub_const _).const_smul _





theorem scaled_expectedCost_minimax (ha : 0 < a) {n k : ℕ} (hn : 0 < n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (ν : Kernel (Fin (n + k) → E) H)
    [IsMarkovKernel ν] :
    ENNReal.ofReal (n * ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1)))) ≤
      ⨆ R' ∈ continuationRules R (n + k), n * expectedCost R' Φ n k x ν ∧
    (⨆ R' ∈ continuationRules R (n + k), n * expectedCost R' Φ n k x ν =
        ENNReal.ofReal (n * ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1)))) →
      ∀ᵐ z ∂(historyLaw R n k x),
        ν z = midpointLaw (a + (n + k : ℕ)) (by positivity) (R.opinion (n + k) z) Φ) := by
  have h0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have h2 : ⨆ R' ∈ continuationRules R (n + k), (n : ℝ≥0∞) * expectedCost R' Φ n k x ν =
      n * ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν := by
    simp only [ENNReal.mul_iSup]
  rw [h2, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  refine ⟨mul_le_mul_right ((iSup_expectedCost_midpointKernel_all R x ha hΦ hi).2 ν) _,
    fun h => ?_⟩
  exact ae_eq_midpointLaw_of_iSup_expectedCost R x ha hΦ hi ν
    ((ENNReal.mul_right_inj h0 h1).1 h)



theorem transport_full_completion_le (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) {ε : ℝ}
    (h1 : (1 - ε) * (featureVariance (R.opinion n x) Φ / (a + n + 1)) ≤ retainedVariance R n x Φ) :
    quadraticTransportSq (blendLaw (a + n) (by positivity) (R.opinion n x) 1 Φ)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal (ε * (featureVariance (R.opinion n x) Φ / (a + n + 1))) :=
  (transport_blendLaw_le R ha n x hΦ hi 1).trans (ENNReal.ofReal_le_ofReal (by linarith))

end CovarianceLoss.PrintedForms
