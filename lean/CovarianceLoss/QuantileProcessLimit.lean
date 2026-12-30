import CovarianceLoss.GaussianPathLaw

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

open scoped BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S X : ℕ → Ω → Path}

theorem OrderedTails.scaled_measurable (ht : OrderedTails X S P)
    (hm : ∀ j, Measurable (X j)) (j : ℕ) :
    AEMeasurable (fun ω ↦ √(j : ℝ) • S j ω) P := by
  cases j with
  | zero => simp
  | succ m =>
    obtain ⟨g, hg, he⟩ := ht.factor hm m
    have hY : Measurable (fun ω (i : Ici m) ↦ X i ω) := Measurable.of_eval fun i ↦ hm i
    have hs : AEMeasurable (S (m + 1)) P := (hg.comp hY).aemeasurable.congr he
    exact hs.const_smul (√((m.succ : ℕ) : ℝ))

variable [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {U : Ω' → Path} {n k : ℕ → ℕ} {r : ℝ}

theorem OrderedTails.supremum_limit (ht : OrderedTails X S P)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) Q)
    (hz : ∀ t, (∫ ω, U ω t ∂Q) = 0)
    (h : ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun j : ℕ ↦ ∫ ω, f (restrictPath (√(j : ℝ) • S j ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (U ω)) ∂Q)))
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun i ↦ ∫ ω, f (restrictPath (√(n i : ℝ) •
        ∑ j ∈ Finset.range (k i), X (n i + j) ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (√(1 - r⁻¹) • U ω)) ∂Q)) := by
  have hu : AEMeasurable U Q := aemeasurable_path hg.aemeasurable
  have hw := (weak_iff_supremum_tests (X := fun j ω ↦ √(j : ℝ) • S j ω)
    (ht.scaled_measurable hm) hu).mpr h
  obtain ⟨hg', hz'⟩ := centered_path_law hg hz
  have hb := ht.block_limit hm hi hw hn hr hR hz'
  have hv : AEMeasurable (fun ω ↦ √(1 - r⁻¹) • U ω) Q := hu.const_smul (√(1 - r⁻¹))
  exact (weak_iff_supremum_tests hb.forall_aemeasurable hv).mp hb

end CovarianceLoss.HilbertCoupling.QuantileProcess
