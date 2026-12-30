import ProbabilityApproximation.ChenShao.UniformBerryEsseen
import StatLean.HypothesisTesting.ForMathlib.QuantileFunction









namespace CovarianceLoss.Readiness

theorem berry_esseen_available : True := by
  have _ := @ProbabilityTheory.uniformBerryEsseen_thirdMoment.{0, 0}
  trivial

theorem quantile_pushforward_available : True := by
  have _ := @StatLean.HypothesisTesting.map_quantile_uniform
  trivial

end CovarianceLoss.Readiness
