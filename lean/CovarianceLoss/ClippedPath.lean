import CovarianceLoss.ClippedInnovation
import CovarianceLoss.ClippedWasserstein

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

universe u

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  {q : (i : ℕ) → Kernel (History H E i) E} [∀ i, IsMarkovKernel (q i)]
  {g : E → ℝ} {s c : ℝ}
  {r : (i : ℕ) → Kernel (History H E i × E) E} [∀ i, IsMarkovKernel (r i)]
  {h : H} {S : ℕ → (ℕ → E) → ℝ}

structure Feedback (q : (i : ℕ) → Kernel (History H E i) E)
    (r : (i : ℕ) → Kernel (History H E i × E) E) (s c : ℝ) (g : E → ℝ)
    (h : H) (S : ℕ → (ℕ → E) → ℝ) : Prop where
  initial : ∀ ω, S 0 ω = 0
  adapted : ∀ i, StronglyMeasurable[futureFiltration E h i] (S i)
  increment : ∀ i ω, S (i+1) ω - S i ω = drawDelta s i (pathMean q g h i ω) (g (ω i))
  smoothing : ∀ i ω, (∫ z, g z ∂r i (withStart h i ω, ω i)) - pathMean q g h i ω =
    slope c (remaining s i) (S i ω) * (g (ω i) - pathMean q g h i ω)

noncomputable def pathError (q : (i : ℕ) → Kernel (History H E i) E) (s : ℝ)
    (g : E → ℝ) (h : H) (i : ℕ) (ω : ℕ → E) : ℝ :=
  √s * (pathMean q g h i ω - ∫ z, g z ∂q 0 (start h))

noncomputable def finalError (q : (i : ℕ) → Kernel (History H E i) E) (s : ℝ)
    (g : E → ℝ) (h : H) (ω : ℕ → E) : ℝ :=
  √s * (pathTerminal q g h ω - ∫ z, g z ∂q 0 (start h))

variable [StandardBorelSpace E] [Nonempty E]

omit [∀ i, IsMarkovKernel (r i)] in
theorem Feedback.signRow (hd : Feedback q r s c g h S) (hq : HarmonicSteps q r s)
    (hs : 0 < s) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) :
    SignRow (continuation q h) (futureFiltration E h) S (pathError q s g h) s
      (∫ z, g z ∂q 0 (start h)) c := by
  have hb := HarmonicRule.abs_le_one_of_sq_eq_one hg1
  refine ⟨hs, hc, ae_of_all _ hd.initial, hd.adapted, ae_of_all _ fun ω => ?_, fun i => ?_,
    fun i => ae_of_all _ fun ω => ?_, fun i => ?_, fun i => ?_, fun i => ae_of_all _ fun ω => ?_⟩
  · have he : withStart h 0 ω = start h := Prod.ext rfl (Subsingleton.elim _ _)
    rw [pathError, pathMean, he, sub_self, mul_zero]
  · exact ((HarmonicSteps.stronglyMeasurable_pathMean (q := q) hg h i).sub
      stronglyMeasurable_const).const_mul _
  · rw [hd.increment]
    exact drawDelta_bound hs i (abs_integral_le_of_abs_le hb) (hb _)
  · simp_rw [hd.increment]
    exact drawDelta_centered hs hg hg1 h i
  · simp_rw [hd.increment]
    refine (drawDelta_variance (q := q) hs hg hg1 h i).trans (ae_of_all _ fun ω => ?_)
    rw [bracket, opinion, pathError, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs).ne',
      add_sub_cancel]
  · rw [pathError, pathError, ← mul_sub, sub_sub_sub_cancel_right,
      hq.pathMean_step hs.le hg hb, hd.smoothing, hd.increment, drawDelta]
    ring

omit [∀ i, IsMarkovKernel (q i)] [StandardBorelSpace E] [Nonempty E] in
theorem measurable_finalError (hg : Measurable g) :
    Measurable (finalError q s g h) :=
  ((measurable_pathTerminal_right q hg h).sub measurable_const).const_mul _

theorem tendsto_finalError (hq : HarmonicSteps q r s) (hs : 0 < s)
    (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (h : H) :
    ∀ᵐ ω ∂continuation q h, Tendsto (fun i => pathError q s g h i ω) atTop
      (𝓝 (finalError q s g h ω)) := by
  filter_upwards [hq.ae_tendsto_pathTerminal hs.le hg
    (HarmonicRule.abs_le_one_of_sq_eq_one hg1) h] with ω hω
  exact tendsto_const_nhds.mul (hω.sub tendsto_const_nhds)

end CovarianceLoss.GaussianInterval.Clipped
