import CovarianceLoss.TransportRegion.LowerBoundary
import CovarianceLoss.TransportRegion.MonotoneSupport
import CovarianceLoss.TransportRegion.Triangle















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section General

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {U V : Ω → H}




theorem monotonePairs_support_of_attained (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (h : ENNReal.ofReal (∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) ≤ quadraticTransportSq (μ.map U) (μ.map V)) :
    MonotonePairs (μ.map fun ω ↦ (U ω, V ω)).support := by
  have hm := hU.aestronglyMeasurable.aemeasurable.prodMk hV.aestronglyMeasurable.aemeasurable
  have hfst : (μ.map (fun ω ↦ (U ω, V ω))).map Prod.fst = μ.map U :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm
  have hsnd : (μ.map (fun ω ↦ (U ω, V ω))).map Prod.snd = μ.map V :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm
  have hc : Measurable (fun z : H × H ↦ edist z.1 z.2 ^ 2) :=
    (measurable_fst.edist measurable_snd).pow_const 2
  have hcost : (∫⁻ z, edist z.1 z.2 ^ 2 ∂μ.map fun ω ↦ (U ω, V ω)) =
      ENNReal.ofReal (∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) := by
    rw [lintegral_map' hc.aemeasurable hm]
    exact squared_cost_integral hU hV
  refine monotonePairs_support_of_optimal ?_ ?_
  · rw [hcost]
    exact ENNReal.ofReal_ne_top
  · rw [hcost, hfst, hsnd]
    exact h

omit [IsProbabilityMeasure μ] in


theorem monotonePairs_support_of_smul {t : ℝ} (ht : 0 < t)
    (hUV : AEMeasurable (fun ω ↦ (U ω, V ω)) μ)
    (h : MonotonePairs (μ.map fun ω ↦ (t • U ω, t • V ω)).support) :
    MonotonePairs (μ.map fun ω ↦ (U ω, V ω)).support := by
  have hg : Continuous fun z : H × H ↦ (t • z.1, t • z.2) := by fun_prop
  have key : ∀ z ∈ (μ.map fun ω ↦ (U ω, V ω)).support,
      (t • z.1, t • z.2) ∈ (μ.map fun ω ↦ (t • U ω, t • V ω)).support := by
    intro z hz
    rw [Measure.mem_support_iff_forall] at hz ⊢
    intro N hN
    have h₁ := hz _ (hg.continuousAt.preimage_mem_nhds hN)
    have e : (μ.map fun ω ↦ (t • U ω, t • V ω)) =
        (μ.map fun ω ↦ (U ω, V ω)).map fun z : H × H ↦ (t • z.1, t • z.2) :=
      (AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable hUV).symm
    rw [e]
    exact h₁.trans_le (Measure.le_map_apply hg.measurable.aemeasurable N)
  intro z hz z' hz'
  have i : 0 ≤ ⟪t • z.1 - t • z'.1, t • z.2 - t • z'.2⟫ := h _ (key z hz) _ (key z' hz')
  rw [← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right] at i
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right i ht) ht

end General

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}



theorem monotonePairs_of_lower_boundary (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    MonotonePairs ((R.jointLaw ha n x).map fun ω ↦
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)).support := by
  have hF : Measurable fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨hfin, -, -⟩ := R.observed_transport ha n x hΦ hi
  have hV₀ := memLp_centeredInitial R ha n x hi
  have hU₀ := memLp_centeredTerminal R ha n x hi
  have hV := hV₀.const_smul (Real.sqrt n)
  have hU := hU₀.const_smul (Real.sqrt n)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine monotonePairs_support_of_smul hs
    (hV₀.aestronglyMeasurable.aemeasurable.prodMk hU₀.aestronglyMeasurable.aemeasurable) ?_
  refine monotonePairs_support_of_attained hV hU ?_
  have hL : quadraticTransportSq
      ((continuation (R.future n) x).map
        ((fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)) ∘ R.terminalFeature Φ n x))
      ((stickLaw (a + n) (by positivity) (R.opinion n x)).map
        ((fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)) ∘
          fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))) =
      quadraticTransportSq
        ((R.jointLaw ha n x).map (Real.sqrt n • centeredInitial R Φ n x))
        ((R.jointLaw ha n x).map (Real.sqrt n • centeredTerminal R ha Φ n x)) := by
    rw [R.terminalFeature_map ha n x hΦ hi hF, R.initialFeature_map ha n x hΦ hF,
      quadraticTransportSq_comm]
    rfl
  have hW' : Real.sqrt (quadraticTransportSq
      ((R.jointLaw ha n x).map (Real.sqrt n • centeredInitial R Φ n x))
      ((R.jointLaw ha n x).map (Real.sqrt n • centeredTerminal R ha Φ n x))).toReal ^ 2 =
      R.featureLoss Φ n x := by
    rw [← hL]
    exact hW
  have hfin' : quadraticTransportSq
      ((R.jointLaw ha n x).map (Real.sqrt n • centeredInitial R Φ n x))
      ((R.jointLaw ha n x).map (Real.sqrt n • centeredTerminal R ha Φ n x)) ≠ ∞ := by
    rw [← hL]
    exact hfin
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hW'
  refine le_of_eq ?_
  change ENNReal.ofReal _ = quadraticTransportSq
    ((R.jointLaw ha n x).map (Real.sqrt n • centeredInitial R Φ n x))
    ((R.jointLaw ha n x).map (Real.sqrt n • centeredTerminal R ha Φ n x))
  rw [← ENNReal.ofReal_toReal hfin', hW', featureLoss_eq_residual R ha n x hΦ hi,
    ← integral_const_mul]
  refine congrArg ENNReal.ofReal (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
  change ‖Real.sqrt n • centeredInitial R Φ n x ω -
    Real.sqrt n • centeredTerminal R ha Φ n x ω‖ ^ 2 = _
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

end Rule

end CovarianceLoss.TransportRegion
