import CovarianceLoss.ExternalLimit.ConditionalInnovation
import CovarianceLoss.ExternalLimit.Innovation

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace NNReal Matrix.Norms.Elementwise

namespace CovarianceLoss.ExternalLimit

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m]
  {a : ℝ} {U : Matrix E m ℝ} [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)

theorem measurable_samplingInnovation (U : Matrix E m ℝ) (n : ℕ) :
    StronglyMeasurable[prefixFiltration E (n + 1)] (samplingInnovation U S ha q₀ p n) := by
  exact ((measurable_of_countable fun z : (Fin n → E) × E ↦
    innovation U S p (S.state ha q₀ n z.1) z.2).comp
      (measurable_prefix_next (Nat.lt_succ_self n))).stronglyMeasurable

theorem integrable_samplingInnovation (hP : U * Uᵀ = simplexProjector E) (n : ℕ) :
    Integrable (samplingInnovation U S ha q₀ p n)
      (Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E)) :=
  integrable_prefix_next _ (g := fun x y ↦ innovation U S p (S.state ha q₀ n x) y)
    (measurable_of_countable _).stronglyMeasurable (C := 2)
    fun x y ↦ norm_innovation_le S hP p (S.state ha q₀ n x) y

theorem condExp_samplingInnovation [DecidableEq m] (hP : U * Uᵀ = simplexProjector E) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E))[
      samplingInnovation U S ha q₀ p n | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E)] 0 :=
  (condExp_finite_next (vecLaw (p : EuclideanSpace ℝ E))
    (fun x y ↦ innovation U S p (S.state ha q₀ n x) y)).trans
      (ae_of_all _ fun ω ↦ integral_innovation S hP p (S.state ha q₀ n (samplePrefix n ω)))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem norm_samplingGain_le [DecidableEq m] (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (n : ℕ) (ω : ℕ → E) :
    ‖toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentGain (S.kernel (S.state ha q₀ n (samplePrefix n ω))) U)‖ ≤ √(Fintype.card E) := by
  have := nonempty_of_openSimplex q₀
  exact norm_toEuclideanCLM_tangentGain_le (S.rowStochastic _) hU hP

theorem measurable_samplingGain [DecidableEq m] (U : Matrix E m ℝ) (n : ℕ) :
    StronglyMeasurable[prefixFiltration E n] (fun ω ↦ toEuclideanCLM (n := m) (𝕜 := ℝ)
      (tangentGain (S.kernel (S.state ha q₀ n (samplePrefix n ω))) U)) :=
  ((measurable_of_countable fun x : Fin n → E ↦ toEuclideanCLM (n := m) (𝕜 := ℝ)
    (tangentGain (S.kernel (S.state ha q₀ n x)) U)).comp
      (comap_measurable (samplePrefix n))).stronglyMeasurable

omit [DecidableEq E] in
theorem integrable_finite_next (P : Measure E) [IsProbabilityMeasure P]
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {n : ℕ} (g : (Fin n → E) → E → F) :
    Integrable (fun ω ↦ g (samplePrefix n ω) (ω n)) (Measure.infinitePi fun _ : ℕ ↦ P) := by
  let := borel F
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨C, hC⟩ := Finite.bddAbove_range (fun z : (Fin n → E) × E ↦ ‖g z.1 z.2‖)
  exact integrable_prefix_next P (g := g)
    (measurable_of_countable _).stronglyMeasurable (C := C) fun x y ↦ hC ⟨(x, y), rfl⟩

theorem integrable_innovation_outer (U : Matrix E m ℝ) (n : ℕ) :
    @Integrable (Matrix m m ℝ) _
      (@SeminormedAddGroup.toESeminormedAddMonoid _ inferInstance).toContinuousENorm _ _
      (fun ω ↦ vecMulVec (samplingInnovation U S ha q₀ p n ω).ofLp
        (samplingInnovation U S ha q₀ p n ω).ofLp)
      (Measure.infinitePi fun _ : ℕ ↦ vecLaw (p : EuclideanSpace ℝ E)) := by
  let v := fun (x : Fin n → E) (y : E) ↦ (innovation U S p (S.state ha q₀ n x) y).ofLp
  exact integrable_finite_next (vecLaw (p : EuclideanSpace ℝ E))
    (fun x y ↦ vecMulVec (v x y) (v x y))

end CovarianceLoss.ExternalLimit
