import CovarianceLoss.QuadraticTransport

open MeasureTheory
open scoped ENNReal

namespace CovarianceLoss

theorem quadraticTransportSq_comm_of_opensMeasurable {H : Type*} [MeasurableSpace H]
    [PseudoEMetricSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H] (P Q : Measure H) :
    quadraticTransportSq P Q = quadraticTransportSq Q P := by
  have key : ∀ P Q : Measure H, quadraticTransportSq Q P ≤ quadraticTransportSq P Q := by
    intro P Q
    refine le_iInf fun π ↦ le_iInf fun _ ↦ le_iInf fun h₁ ↦ le_iInf fun h₂ ↦ ?_
    refine iInf_le_of_le (π.map Prod.swap) <|
      iInf_le_of_le inferInstance <|
      iInf_le_of_le ?_ <| iInf_le_of_le ?_ ?_
    · rw [Measure.map_map measurable_fst measurable_swap]
      exact h₂
    · rw [Measure.map_map measurable_snd measurable_swap]
      exact h₁
    · rw [lintegral_map (by fun_prop) measurable_swap]
      refine le_of_eq (lintegral_congr fun z ↦ ?_)
      rw [Prod.fst_swap, Prod.snd_swap, edist_comm]
  exact le_antisymm (key Q P) (key P Q)

theorem quadraticTransportSq_comm {H : Type*} [MeasurableSpace H] [PseudoMetricSpace H]
    [BorelSpace H] [SecondCountableTopology H] (P Q : Measure H) :
    quadraticTransportSq P Q = quadraticTransportSq Q P := by
  exact quadraticTransportSq_comm_of_opensMeasurable P Q

end CovarianceLoss
