import CovarianceLoss.FixedKernel.SquaredWeights















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {K : Kernel E E}
  [IsMarkovKernel K] {a : ℝ} {R : HarmonicRule E a}

 
theorem UsesKernel.map_rowCoupling_draws (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) :
    (rowCoupling K (a + n) (R.opinion n x)).map (fun p => p.2.1) = continuation (R.future n) x := by
  have hs : 0 < a + n := by positivity
  rw [map_draws hs (R.opinion n x), h.continuation_eq_mixture ha n x]

 
theorem UsesKernel.map_rowCoupling_atomDraw (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) :
    (rowCoupling K (a + n) (R.opinion n x)).map (fun p => atomDraw p.1 p.2.2) =
      stickLaw (a + n) (by positivity) (R.opinion n x) :=
  map_atomDraw _ _ (h.comp_opinion n x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
theorem UsesKernel.integral_norm_sq_rowCoupling (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫ p, ‖∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) - ∫ z, Φ z ∂(directing K p.1 : Measure E)‖ ^ 2
        ∂(rowCoupling K (a + n) (R.opinion n x)) =
      kernelLoss (R.opinion n x) K Φ / (a + n + 1) :=
  integral_norm_sq_coupling (by positivity) (h.comp_opinion n x) hΦ hi

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem ae_directing_rowCoupling (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ p ∂(rowCoupling K (a + n) (R.opinion n x)),
      directing K p.1 = R.occupation (joinedPath x p.2.1) :=
  ae_directing_eq (by positivity) _ R x



theorem UsesKernel.condExp_rowCoupling (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    (rowCoupling K (a + n) (R.opinion n x))[
        fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1) inferInstance]
      =ᵐ[rowCoupling K (a + n) (R.opinion n x)]
        fun p => ∫ z, Φ z ∂(R.occupation (joinedPath x p.2.1) : Measure E) := by
  refine (condExp_atomDraw_continuation (by positivity) (h.comp_opinion n x) (h.comp_row ha)
    hΦ hi).trans ?_
  filter_upwards [ae_directing_rowCoupling R ha n x] with p hp
  rw [hp]

 
theorem UsesKernel.condExp_rowCoupling_prefix (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (N : ℕ) :
    (rowCoupling K (a + n) (R.opinion n x))[
        fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap
          (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => samplePrefix N p.2.1) inferInstance]
      =ᵐ[rowCoupling K (a + n) (R.opinion n x)]
        fun p => ∫ z, Φ z ∂(R.future n N (x, samplePrefix N p.2.1)) := by
  have hs : 0 < a + n := by positivity
  refine (condExp_atomDraw_prefix hs (h.comp_opinion n x) (h.comp_row ha) hΦ hi N).trans ?_
  refine Filter.Eventually.of_forall fun p => ?_
  have h1 := h.restart_opinion ha n x N (samplePrefix N p.2.1)
  exact congrArg (fun μ : Measure E => ∫ z, Φ z ∂μ) h1

end CovarianceLoss.FixedKernel
