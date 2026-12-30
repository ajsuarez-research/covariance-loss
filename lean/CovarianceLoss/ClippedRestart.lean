import CovarianceLoss.ClippedPath

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a c : ℝ} {g : E → ℝ} {R : HarmonicRule E a}

noncomputable def restartLaw (R : HarmonicRule E a) (g : E → ℝ) (k : ℕ) (x : Fin k → E) :
    ProbabilityMeasure ℝ :=
  ((continuation (R.future k) x).map (finalError (R.future k) (a+k) g x)).toProbabilityMeasure

theorem restartLaw_eq (hg : Measurable g) (k : ℕ) (x : Fin k → E) :
    (restartLaw R g k x : Measure ℝ) = (R.terminalLaw g k x).map
      (fun z => √(a + k) * (z - R.predictiveMean g k x)) := by
  rw [restartLaw, Measure.coe_toProbabilityMeasure, R.terminalLaw_apply hg,
    Measure.map_map (by fun_prop) (measurable_pathTerminal_right _ hg _)]
  congr 1
  funext ω
  rw [finalError, R.future_zero, HarmonicRule.predictiveMean, Function.comp_apply]

theorem tendsto_restart {k : ℕ → ℕ} {x : ∀ n, Fin (k n) → E}
    {S : ℕ → ℕ → (ℕ → E) → ℝ}
    (h : ∀ n, Feedback (R.future (k n)) (R.futureSmoothing (k n)) (a + k n) c g (x n) (S n))
    (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun n => R.predictiveMean g (k n) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => restartLaw R g (k n) (x n)) atTop (𝓝 (clippedNormal c)) ∧
    Tendsto (fun n => wassersteinTwo (restartLaw R g (k n) (x n) : Measure ℝ) (clippedNormal c))
      atTop (𝓝 0) := by
  have hrow (n : ℕ) := (h n).signRow (R.harmonicSteps _) (by positivity) hc hg hg1
  have hx' : Tendsto (fun n => ∫ z, g z ∂R.future (k n) 0 (start (x n))) atTop (𝓝 0) := by
    simp_rw [R.future_zero]
    exact hx
  let L := fun n (ω : ℕ → E) => limsup (fun i => S n i ω) atTop
  have hL (n : ℕ) : Measurable (L n) := Measurable.limsup fun i =>
    (((h n).adapted i).mono ((futureFiltration E (x n)).le i)).measurable
  have hl (n : ℕ) : ∀ᵐ ω ∂continuation (R.future (k n)) (x n),
      Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω)) := by
    obtain ⟨T, _, ht, _⟩ := (hrow n).clock.has_terminal (hrow n).clock.controlled
    filter_upwards [ht] with ω hω
    rw [show L n ω = T ω from hω.limsup_eq]
    exact hω
  have hT (n : ℕ) : Measurable (finalError (R.future (k n)) (a + k n) g (x n)) :=
    measurable_finalError hg
  have ht (n : ℕ) := tendsto_finalError (R.harmonicSteps (k n)) (by positivity) hg hg1 (x n)
  refine ⟨terminal_clipped_at_repeat hrow ha hk hx' hL hT hl ht, ?_⟩
  simp only [restartLaw, Measure.coe_toProbabilityMeasure]
  exact terminal_wasserstein hrow ha hk hx' hL hT hl ht

end CovarianceLoss.GaussianInterval.Clipped
