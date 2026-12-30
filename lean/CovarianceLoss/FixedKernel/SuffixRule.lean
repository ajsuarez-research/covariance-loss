import CovarianceLoss.FixedKernel.FeatureLoss
import CovarianceLoss.FixedKernel.HistoryRestart
import CovarianceLoss.TransportRegion.Collinear




















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {K : Kernel E E} {n : ℕ}
  {x : Fin n → E}




def UsesKernelAfter (R : HarmonicRule E a) (K : Kernel E E) {n : ℕ} (x : Fin n → E) : Prop :=
  ∀ k (z : Fin k → E) y, R.smoothing (n + k) (Fin.append x z, y) = K y

 
theorem UsesKernelAfter.usesKernel (h : UsesKernelAfter R K x) : UsesKernel (R.restartAt x) K := h

 
theorem UsesKernel.usesKernelAfter (h : UsesKernel R K) (x : Fin n → E) : UsesKernelAfter R K x :=
  fun k z y => h (n + k) (Fin.append x z) y

 
theorem UsesKernelAfter.append (h : UsesKernelAfter R K x) {m : ℕ} (z : Fin m → E) :
    UsesKernelAfter R K (Fin.append x z) := fun k w y => by
  rw [← h (m + k) (Fin.append z w) y]
  exact R.smoothing_cast (Nat.add_assoc n m k) _ _ (append_append_apply x z w) y

 
theorem continuesWith_iff :
    TransportRegion.ContinuesWith R n K ↔ ∀ x : Fin n → E, UsesKernelAfter R K x := by
  constructor
  · intro h x k z y
    have h1 := congrArg (fun κ : Kernel E E => κ y) (h k (x, z))
    exact h1
  · intro h k z
    ext y : 1
    exact h z.1 k z.2 y

section Reduction

 
theorem UsesKernelAfter.comp_opinion (h : UsesKernelAfter R K x) :
    K ∘ₘ R.opinion n x = R.opinion n x := by
  have h1 := h.usesKernel.comp_opinion 0 Fin.elim0
  rwa [R.restartAt_opinion_zero] at h1

 
theorem UsesKernelAfter.comp_row (h : UsesKernelAfter R K x) (hs : 0 < a + n) (y : E) :
    K ∘ₘ K y = K y := h.usesKernel.comp_row hs y



theorem UsesKernelAfter.opinion_append (h : UsesKernelAfter R K x) (hs : 0 < a + n) (k : ℕ)
    (z : Fin k → E) :
    R.opinion (n + k) (Fin.append x z) = cellOpinion (R.opinion n x) K (a + n) k z := by
  have h1 := h.usesKernel.opinion_eq hs k z
  rwa [R.restartAt_opinion_zero] at h1

variable [IsMarkovKernel K]




theorem UsesKernelAfter.restartAt_eq (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    R.restartAt x = ofFixedKernel hs h.comp_opinion (h.comp_row hs) :=
  HarmonicRule.ext_apply (fun k z => h.opinion_append hs k z) fun k p => h k p.1 p.2

variable [StandardBorelSpace E] [Nonempty E]



theorem UsesKernelAfter.continuation_eq (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    continuation (R.future n) x =
      (ofFixedKernel hs h.comp_opinion (h.comp_row hs)).workingLaw := by
  rw [← h.restartAt_eq hs, R.workingLaw_restartAt]

 
theorem UsesKernelAfter.continuation_eq_mixture (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    continuation (R.future n) x = drawSequence E ∘ₘ rowStickLaw K (a + n) hs (R.opinion n x) := by
  rw [← R.workingLaw_restartAt, h.usesKernel.workingLaw_eq_mixture hs]
  exact congrArg (fun μ => drawSequence E ∘ₘ μ)
    (rowStickLaw_congr K rfl (R.restartAt_opinion_zero x _))

 
theorem UsesKernelAfter.map_reindex_continuation (h : UsesKernelAfter R K x) (hs : 0 < a + n)
    {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    (continuation (R.future n) x).map (fun y i => y (σ i)) = continuation (R.future n) x := by
  rw [← R.workingLaw_restartAt]
  exact h.usesKernel.map_reindex_workingLaw hs hσ

end Reduction

section Coupling

variable [IsMarkovKernel K] [StandardBorelSpace E] [Nonempty E]



theorem UsesKernelAfter.map_rowCoupling_draws (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    (rowCoupling K (a + n) (R.opinion n x)).map (fun p => p.2.1) = continuation (R.future n) x := by
  rw [map_draws hs (R.opinion n x), h.continuation_eq_mixture hs]

 
theorem UsesKernelAfter.map_rowCoupling_atomDraw (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    (rowCoupling K (a + n) (R.opinion n x)).map (fun p => atomDraw p.1 p.2.2) =
      stickLaw (a + n) hs (R.opinion n x) :=
  map_atomDraw _ _ h.comp_opinion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
theorem UsesKernelAfter.integral_norm_sq_rowCoupling (h : UsesKernelAfter R K x) (hs : 0 < a + n)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫ p, ‖∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) - ∫ z, Φ z ∂(directing K p.1 : Measure E)‖ ^ 2
        ∂(rowCoupling K (a + n) (R.opinion n x)) =
      kernelLoss (R.opinion n x) K Φ / (a + n + 1) :=
  integral_norm_sq_coupling hs h.comp_opinion hΦ hi



theorem UsesKernelAfter.condExp_rowCoupling_prefix [TopologicalSpace E] [PolishSpace E]
    [BorelSpace E] (h : UsesKernelAfter R K x) (hs : 0 < a + n) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (N : ℕ) :
    (rowCoupling K (a + n) (R.opinion n x))[
        fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap
          (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => samplePrefix N p.2.1) inferInstance]
      =ᵐ[rowCoupling K (a + n) (R.opinion n x)]
        fun p => ∫ z, Φ z ∂(R.opinion (n + N) (Fin.append x (samplePrefix N p.2.1))) := by
  refine (condExp_atomDraw_prefix hs h.comp_opinion (h.comp_row hs) hΦ hi N).trans ?_
  refine Eventually.of_forall fun p => ?_
  exact congrArg (fun μ : Measure E => ∫ z, Φ z ∂μ) (h.opinion_append hs N _).symm



theorem UsesKernelAfter.condExp_rowCoupling [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (h : UsesKernelAfter R K x) (hs : 0 < a + n) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    (rowCoupling K (a + n) (R.opinion n x))[
        fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1) inferInstance]
      =ᵐ[rowCoupling K (a + n) (R.opinion n x)]
        fun p => ∫ z, Φ z ∂(R.occupation (joinedPath x p.2.1) : Measure E) := by
  refine (condExp_atomDraw_continuation hs h.comp_opinion (h.comp_row hs) hΦ hi).trans ?_
  filter_upwards [ae_directing_eq hs (R.opinion n x) R x] with p hp
  rw [hp]

end Coupling

section Terminal

variable [IsMarkovKernel K] [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E]
  [PolishSpace E] [BorelSpace E]

 
theorem UsesKernelAfter.occupationPosterior_eq (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    R.occupationPosterior n x = rowStickLaw K (a + n) hs (R.opinion n x) := by
  rw [← R.occupationPosterior_restartAt x hs, h.usesKernel.occupationPosterior_eq hs 0 Fin.elim0]
  exact rowStickLaw_congr K (by rw [Nat.cast_zero, add_zero]) (R.restartAt_opinion_zero x _)



theorem UsesKernelAfter.map_occupation_future (h : UsesKernelAfter R K x) (hs : 0 < a + n) :
    (continuation (R.future n) x).map (fun y => (R.occupation (joinedPath x y), y)) =
      rowStickLaw K (a + n) hs (R.opinion n x) ⊗ₘ drawSequence E := by
  have h1 := h.usesKernel.map_occupation_future hs 0 Fin.elim0
  rw [← workingLaw_eq_continuation, R.workingLaw_restartAt x] at h1
  have h2 : (fun y => (R.occupation (joinedPath x y), y)) =ᵐ[continuation (R.future n) x]
      fun y => ((R.restartAt x).occupation (joinedPath Fin.elim0 y), y) := by
    filter_upwards [R.ae_occupation_restartAt x hs] with y hy
    rw [hy, joinedPath_elim0]
  rw [Measure.map_congr h2, h1]
  exact congrArg (· ⊗ₘ drawSequence E)
    (rowStickLaw_congr K (by rw [Nat.cast_zero, add_zero]) (R.restartAt_opinion_zero x _))

end Terminal

section Loss

variable [IsMarkovKernel K] [StandardBorelSpace E] [Nonempty E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
theorem UsesKernelAfter.integral_stepDeficit (h : UsesKernelAfter R K x) (hs : 0 < a + n)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂(continuation (R.future n) x) =
      kernelLoss (R.opinion n x) K Φ := by
  have h0 := R.restartAt_opinion_zero x Fin.elim0
  have h1 := h.usesKernel.integral_stepDeficit hs 0 Fin.elim0 hΦ (by rw [h0]; exact hi) k
  rw [← workingLaw_eq_continuation, R.workingLaw_restartAt x, h0] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (R.stepDeficit_restartAt Φ x k fun i => y i).symm)

 
theorem UsesKernelAfter.featureLoss_eq (h : UsesKernelAfter R K x) (hs : 0 < a + n)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    R.featureLoss Φ n x = n * (kernelLoss (R.opinion n x) K Φ / (a + n + 1)) := by
  have hb : 0 < a + n + 1 := by linarith
  rw [HarmonicRule.featureLoss, pathLoss]
  simp_rw [h.integral_stepDeficit hs hΦ hi]
  congr 1
  have h1 := ((SpectralCollapse.hasSum_inv_mul_inv_succ hb).mul_left
    (kernelLoss (R.opinion n x) K Φ)).tsum_eq
  rw [div_eq_mul_inv, ← h1]
  refine tsum_congr fun k => ?_
  rw [div_eq_mul_inv, mul_inv, show a + n + k + 1 = a + n + 1 + k by ring,
    show a + n + k + 2 = a + n + 1 + k + 1 by ring]

 
theorem UsesKernelAfter.featureLoss_eq_coupling (h : UsesKernelAfter R K x) (hs : 0 < a + n)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    R.featureLoss Φ n x = n * ∫ p, ‖∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) -
      ∫ z, Φ z ∂(directing K p.1 : Measure E)‖ ^ 2 ∂(rowCoupling K (a + n) (R.opinion n x)) := by
  rw [h.featureLoss_eq hs hΦ hi, h.integral_norm_sq_rowCoupling hs hΦ hi]

end Loss

end CovarianceLoss.FixedKernel
