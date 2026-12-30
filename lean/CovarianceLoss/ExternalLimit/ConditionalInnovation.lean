import CovarianceLoss.ExternalLimit.InnovationMoment

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace NNReal Matrix.Norms.Elementwise

namespace CovarianceLoss.ExternalLimit

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m]
  {a : ℝ} {U : Matrix E m ℝ} [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)

omit [DecidableEq E] in
theorem condExp_finite_next (P : Measure E) [IsProbabilityMeasure P]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F]
    {n : ℕ} (g : (Fin n → E) → E → F) :
    (Measure.infinitePi fun _ : ℕ ↦ P)[fun ω ↦ g (samplePrefix n ω) (ω n) |
        prefixFiltration E n] =ᵐ[Measure.infinitePi fun _ : ℕ ↦ P]
      fun ω ↦ ∫ y, g (samplePrefix n ω) y ∂P := by
  let := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨C, hC⟩ := Finite.bddAbove_range (fun z : (Fin n → E) × E ↦ ‖g z.1 z.2‖)
  exact condExp_prefix_next P (g := g)
    (measurable_of_countable _).stronglyMeasurable (C := C) fun x y ↦ hC ⟨(x, y), rfl⟩

noncomputable def samplingInnovation (U : Matrix E m ℝ) (S : PersistentSmoother E) (ha : 0 < a)
    (q₀ p : openSimplex E) (n : ℕ) (ω : ℕ → E) : EuclideanSpace ℝ m :=
  innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n)

theorem condExp_innovation_outer (U : Matrix E m ℝ) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E))[
      fun ω ↦ vecMulVec (samplingInnovation U S ha q₀ p n ω).ofLp
        (samplingInnovation U S ha q₀ p n ω).ofLp | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E)]
      fun ω ↦ Uᵀ * (S.kernel (S.state ha q₀ n (samplePrefix n ω)))ᵀ *
        probabilityCovariance (p : EuclideanSpace ℝ E) *
          S.kernel (S.state ha q₀ n (samplePrefix n ω)) * U := by
  let g := fun (x : Fin n → E) (y : E) ↦ (innovation U S p (S.state ha q₀ n x) y).ofLp
  exact (condExp_finite_next (vecLaw (p : EuclideanSpace ℝ E))
    (fun x y ↦ vecMulVec (g x y) (g x y))).trans
      (ae_of_all _ fun ω ↦ integral_innovation_outer S p (S.state ha q₀ n (samplePrefix n ω)))

theorem ae_tendsto_condExp_innovation_outer [DecidableEq m]
    (hP : U * Uᵀ = simplexProjector E) (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n ↦ (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E))[
        fun z ↦ vecMulVec (samplingInnovation U S ha q₀ p n z).ofLp
          (samplingInnovation U S ha q₀ p n z).ofLp | prefixFiltration E n] ω) atTop
        (𝓝 (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) := by
  filter_upwards [ae_tendsto_innovationCovariance S ha q₀ p hP hcont hq,
      ae_all_iff.2 (condExp_innovation_outer S ha q₀ p U)] with ω hω he
  exact hω.congr' (Eventually.of_forall fun n ↦ (he n).symm)

end CovarianceLoss.ExternalLimit
