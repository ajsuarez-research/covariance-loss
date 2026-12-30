import CovarianceLoss.CellStreams.UrnRealization















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cell : E → J} {a c : ℝ} {R : HarmonicRule E a}




theorem map_label_continuation (h : SmoothsWithinCells R cell c) (hcell : Measurable cell)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a) {n : ℕ} (x : Fin n → E) :
    (continuation (R.future n) x).map (fun ω i => cell (ω i)) =
      urnLaw (R := R) hcell ha x := by
  have hl : Measurable fun ω : ℕ → E => fun i => cell (ω i) :=
    Measurable.of_eval fun i => hcell.comp (measurable_pi_apply i)
  have h1 : (fun p : (ℕ → J) × (J → ℕ → E) => fun i => cell (realize p.1 p.2 i)) =ᵐ[
      (urnLaw (R := R) hcell ha x).prod (processesLaw h hc0 hc1 ha x)] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_mem_cells_process h hcell hc0 hc1 ha x)] with p hp
    exact funext fun i => cell_realize hp i
  rw [← map_realize_continuation h hcell hc0 hc1 ha x, Measure.map_map hl measurable_realize]
  refine (Measure.map_congr h1).trans ?_
  rw [Measure.map_fst_prod, measure_univ, one_smul]

end CovarianceLoss.CellStreams
