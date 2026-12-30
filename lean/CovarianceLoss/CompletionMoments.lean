import CovarianceLoss.CompletionTransport

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

theorem scaledCompletion_second (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    (∫ z, ‖z‖ ^ 2 ∂(R.scaledCompletionLaw ha Φ n x k : Measure H)) =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.prefixLoss Φ n x k := by
  obtain ⟨_, _, he, _⟩ := R.jointLaw_scaled_completion ha n x hΦ hi k
  have hpow (P : Measure H) : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 2) P :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hz : Measurable ((fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)) ∘
      fun ω ↦ ∫ y, Φ y ∂latentMeasure n k ω) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable.comp
      (hΦ.integral_kernel (κ := latentMeasure n k)).measurable
  rw [R.scaledCompletionLaw_map ha n x hΦ k, integral_map hz.aemeasurable (hpow _)]
  exact he

theorem scaledCompletion_fourth (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ) :
    let L := (R.scaledCompletionLaw ha Φ n x k : Measure H)
    MemLp id 4 L ∧
      (∫ z, ‖z‖ ^ 4 ∂L) + R.prefixLoss Φ n x k ^ 2 ≤ 3 * B ^ 4 := by
  intro L
  let μ := R.jointLaw ha n x
  let c := ∫ z, Φ z ∂R.opinion n x
  let F := fun u : H ↦ Real.sqrt n • (u - c)
  let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
  let Z := fun i ↦ F ∘ Y i
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hp : Y k =ᵐ[μ] μ[Y 0 | completionSpace n k] :=
    R.jointLaw_completion_projection ha n x hΦ (hi.integrable (by norm_num)) k
  have hmap : L = μ.map (Z k) := R.scaledCompletionLaw_map ha n x hΦ k
  obtain ⟨hV, hT, hD⟩ := R.jointLaw_stick_fourth ha n x hΦ hb
  have hV' : MemLp (Y 0) 4 μ := hV
  have hZ : MemLp (Z 0) 4 μ := (hV'.sub (memLp_const c)).const_smul _
  have hZk : Z k =ᵐ[μ] μ[Z 0 | completionSpace n k] :=
    centered_condExp (completionSpace_le n k) (hV'.integrable (by norm_num)) hp c _
  have hk : MemLp (Z k) 4 μ := (hZ.condExp (by norm_num)).ae_eq hZk.symm
  have hm := hk.aestronglyMeasurable.aemeasurable
  have hpow : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 4) (μ.map (Z k)) :=
    (continuous_norm.pow 4).aestronglyMeasurable
  rw [hmap, integral_map hm hpow]
  refine ⟨(memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hm).2 hk, ?_⟩
  have he : (∫ ω, ‖Z 0 ω - Z k ω‖ ^ 2 ∂μ) = R.prefixLoss Φ n x k := by
    simp_rw [norm_sub_rev (Z 0 _) (Z k _)]
    exact (R.jointLaw_scaled_completion ha n x hΦ hi k).2.2.2
  rw [← he]
  exact (projected_fourth_moment (completionSpace_le n k) hZ hZk).trans (hT.trans hD)

end CovarianceLoss.GaussianInterval.HarmonicRule
