import CovarianceLoss.GaussianInterval.RepeatExit
import CovarianceLoss.RestartLaw

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

open scoped BoundedContinuousFunction

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) {g : E → ℝ}

noncomputable def lastMean (R : HarmonicRule E a) (g : E → ℝ) (ω : ℕ → E) : ℝ :=
  limsup (fun n => R.predictiveMean g n (samplePrefix n ω)) atTop

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_lastMean (hg : Measurable g) : Measurable (lastMean R g) :=
  Measurable.limsup fun i => (R.measurable_predictiveMean hg i).comp (measurable_samplePrefix i)

theorem terminalLaw_specified (hg : Measurable g) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw g n x = (R.specifiedContinuation n x).map (lastMean R g) := by
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [R.terminalLaw_apply hg, R.specifiedContinuation_apply, Measure.map_map
    (measurable_lastMean R hg) hm]
  congr 1
  funext ω
  rw [Function.comp_apply, lastMean, ← limsup_nat_add _ n, pathTerminal]
  congr 1
  funext i
  rw [Nat.add_comm i n, prefix_joinedPath]
  rfl

theorem terminalLaw_mixture (hg : Measurable g) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw g n x = (R.terminalLaw g (n+1) ∘ₖ R.opinionStep n) x := by
  have h := R.restart_mixture n.le_succ x
  have he : (R.specifiedContinuation n x).map (samplePrefix (n+1)) = R.opinionStep n x := by
    have hs := R.specifiedPrefix_step n 0 x
    simpa only [Nat.add_zero, R.specifiedPrefix_start,
      Measure.dirac_bind (R.opinionStep n).measurable] using hs
  dsimp only at h
  rw [he] at h
  rw [terminalLaw_specified R hg, ← h, Measure.map_bind (Kernel.aemeasurable _)
    (measurable_lastMean R hg).aemeasurable, Kernel.comp_apply]
  simp_rw [← terminalLaw_specified R hg]

omit [StandardBorelSpace E] [Nonempty E] in
theorem opinionStep_snoc (n : ℕ) (x : Fin n → E) :
    R.opinionStep n x = (R.opinion n x).map (fun y => Fin.snoc (α := fun _ => E) x y) := by
  rw [opinionStep, Kernel.map_apply _ (measurable_prefixStep n), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (measurable_prefixStep n) measurable_prodMk_left]
  rfl

theorem terminalLaw_integral (hg : Measurable g) (n : ℕ) (x : Fin n → E) (f : ℝ →ᵇ ℝ) :
    (∫ z, f z ∂R.terminalLaw g n x) =
      ∫ y, ∫ z, f z ∂R.terminalLaw g (n+1) (Fin.snoc (α := fun _ => E) x y) ∂R.opinion n x := by
  have := R.isMarkovKernel_terminalLaw hg
  have hi := f.integrable (μ := R.terminalLaw g n x)
  rw [terminalLaw_mixture R hg] at hi ⊢
  rw [Kernel.integral_comp hi, opinionStep_snoc]
  exact integral_map ((measurable_prefixStep n).comp measurable_prodMk_left).aemeasurable
    (f.continuous.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable)

end CovarianceLoss.GaussianInterval.Clipped
