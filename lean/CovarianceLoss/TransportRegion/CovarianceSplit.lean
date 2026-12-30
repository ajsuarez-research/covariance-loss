import CovarianceLoss.TransportRegion.LowerBoundary
import CovarianceLoss.TraceClass.ReverseLoss
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut













open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section General

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {U V : Ω → H}

 
theorem covarianceOperator_map_eq_integral_tensor (hU : MemLp U 2 μ) :
    covarianceOperator (μ.map U) =
      ((∫ ω, TraceClass.Operator.tensor (U ω) (U ω) ∂μ : TraceClass.Operator H) :
        H →L[ℝ] H) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [covarianceOperator_map_inner hU, TraceClass.inner_integral (TraceClass.integrable_tensor hU hU)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  rw [TraceClass.Operator.tensor_apply, real_inner_smul_left, real_inner_comm (U ω) x,
    real_inner_comm (U ω) y]



theorem covarianceOperator_eq_add_of_condExp [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hV : MemLp V 2 μ) (hUV : U =ᵐ[μ] μ[V | m]) :
    covarianceOperator (μ.map V) =
      covarianceOperator (μ.map U) + covarianceOperator (μ.map fun ω ↦ V ω - U ω) := by
  have hU : MemLp U 2 μ := (memLp_congr_ae hUV).2 (hV.condExp (by norm_num))
  have hW : MemLp (fun ω ↦ V ω - U ω) 2 μ := hV.sub hU
  rw [covarianceOperator_map_eq_integral_tensor hV, covarianceOperator_map_eq_integral_tensor hU,
    covarianceOperator_map_eq_integral_tensor hW, TraceClass.integral_tensor_eq_add_of_condExp hm hV hUV]
  exact map_add (TraceClass.Operator.toCLM (H := H)) _ _

end General

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}



theorem covariance_initial_eq_add (n : ℕ) (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    covarianceOperator ((R.jointLaw ha n x).map (centeredInitial R Φ n x)) =
      covarianceOperator ((R.jointLaw ha n x).map (centeredTerminal R ha Φ n x)) +
        covarianceOperator ((R.jointLaw ha n x).map fun ω ↦
          centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) := by
  obtain ⟨hv, -⟩ := initial_mean R ha n x hi
  have hle : (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) ≤
      (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le fun k ↦ (observed (Fin n → E) E (ProbabilityMeasure E)).le k
  refine covarianceOperator_eq_add_of_condExp hle (memLp_centeredInitial R ha n x hi) ?_
  have hs := condExp_sub (hv.integrable (by norm_num))
    (integrable_const (∫ y, Φ y ∂R.opinion n x))
    (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k)
  rw [condExp_const hle] at hs
  exact hs.symm

end Rule

end CovarianceLoss.TransportRegion
