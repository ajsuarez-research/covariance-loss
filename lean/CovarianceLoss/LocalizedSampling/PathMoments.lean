import CovarianceLoss.LocalizedSampling.TangentScheme

















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {a : ℝ} {U : Matrix E m ℝ} (S : PersistentSmoother E)

 
noncomputable def meanField (p q : openSimplex E) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ (p : EuclideanSpace ℝ E).ofLp - (q : EuclideanSpace ℝ E).ofLp)

 
theorem meanField_eq (p q : openSimplex E) :
    meanField S p q = -WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ
      ((q : EuclideanSpace ℝ E).ofLp - (p : EuclideanSpace ℝ E).ofLp)) := by
  rw [meanField, external_meanField]
  rfl

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem integral_innovation_mul (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (p q : openSimplex E) (i j : m) :
    ∫ y, innovation U S p q y i * innovation U S p q y j ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      (Uᵀ * (S.kernel q)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) *
        S.kernel q * U) i j := by
  set M := Uᵀ * (S.kernel q)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) *
    S.kernel q * U with hM
  have hs : M j i = M i j := by
    have h := ((tangentCovariance_posDef_openSimplex p hU hP).posSemidef.mul_mul_conjTranspose_same
      (tangentGain (S.kernel q) U)).isHermitian
    rw [conjTranspose_eq_transpose_of_trivial] at h
    have h1 : M.IsHermitian := by
      rw [hM, ← tangentContinuationCovariance_eq p _ hP]
      exact h
    have h2 := congrFun (congrFun h1 i) j
    simpa [conjTranspose_apply] using h2
  have hint (f : E → ℝ) : Integrable f (vecLaw (p : EuclideanSpace ℝ E)) := Integrable.of_finite
  have h1 := integral_inner_innovation_sq S p hU hP q
    (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
  have h2 := integral_inner_innovation_sq S p hU hP q (EuclideanSpace.single i (1 : ℝ))
  have h3 := integral_inner_innovation_sq S p hU hP q (EuclideanSpace.single j (1 : ℝ))
  rw [← hM] at h1 h2 h3
  simp only [inner_add_left, EuclideanSpace.inner_single_left, map_one, one_mul, WithLp.ofLp_add,
    PiLp.ofLp_single, mulVec_add, mulVec_single_one, add_dotProduct, dotProduct_add,
    single_dotProduct, col_apply] at h1 h2 h3
  have e (y : E) : (innovation U S p q y i + innovation U S p q y j) ^ 2 =
      innovation U S p q y i ^ 2 + 2 * (innovation U S p q y i * innovation U S p q y j) +
        innovation U S p q y j ^ 2 := by ring
  simp only [e] at h1
  rw [integral_add (hint _) (hint _), integral_add (hint _) (hint _), integral_const_mul,
    h2, h3, hs] at h1
  linarith

variable (ha : 0 < a) (q₀ p : openSimplex E)




theorem condExp_increment (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))[fun ω : ℕ → E =>
        (a + n + 1) • ((S.state ha q₀ (n + 1) (samplePrefix (n + 1) ω) : EuclideanSpace ℝ E) -
          S.state ha q₀ n (samplePrefix n ω)) | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)]
        fun ω => meanField S p (S.state ha q₀ n (samplePrefix n ω)) := by
  have := nonempty_of_openSimplex p
  have hpos : (a + n + 1 : ℝ) ≠ 0 := by positivity
  have e : (fun ω : ℕ → E =>
      (a + n + 1) • ((S.state ha q₀ (n + 1) (samplePrefix (n + 1) ω) : EuclideanSpace ℝ E) -
        S.state ha q₀ n (samplePrefix n ω))) = fun ω =>
      S.row (S.state ha q₀ n (samplePrefix n ω)) (ω n) -
        (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) := by
    funext ω
    rw [samplePrefix_succ, S.state_snoc, PersistentSmoother.step, add_sub_cancel_left, smul_smul,
      mul_inv_cancel₀ hpos, one_smul]
  rw [e]
  have h := condExp_prefix_next (vecLaw (p : EuclideanSpace ℝ E)) (n := n)
    (g := fun x y => S.row (S.state ha q₀ n x) y - (S.state ha q₀ n x : EuclideanSpace ℝ E))
    StronglyMeasurable.of_discrete (C := 2) fun x y => by
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_le_one_of_sum_eq_one (S.row_nonneg (S.state ha q₀ n x) y)
        (S.sum_row (S.state ha q₀ n x) y), norm_openSimplex_le_one (S.state ha q₀ n x)]
  filter_upwards [h] with ω hω
  rw [hω, integral_row_sub S _ p]
  rfl

 
theorem condExp_innovation (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))[fun ω : ℕ → E =>
        innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n) | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)] 0 :=
  (tangentScheme S ha q₀ p hU hP).centred n




theorem condExp_innovation_mul (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) (n : ℕ)
    (i j : m) :
    (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))[fun ω : ℕ → E =>
        innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n) i *
          innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n) j | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)]
        fun ω => (Uᵀ * (S.kernel (S.state ha q₀ n (samplePrefix n ω)))ᵀ *
          probabilityCovariance (p : EuclideanSpace ℝ E) *
            S.kernel (S.state ha q₀ n (samplePrefix n ω)) * U) i j := by
  have := nonempty_of_openSimplex p
  have h := condExp_prefix_next (vecLaw (p : EuclideanSpace ℝ E)) (n := n)
    (g := fun x y => innovation U S p (S.state ha q₀ n x) y i *
      innovation U S p (S.state ha q₀ n x) y j)
    StronglyMeasurable.of_discrete (C := 2 * 2) fun x y => by
      rw [norm_mul]
      exact mul_le_mul ((PiLp.norm_apply_le _ i).trans (norm_innovation_le S hP p _ y))
        ((PiLp.norm_apply_le _ j).trans (norm_innovation_le S hP p _ y)) (norm_nonneg _)
        zero_le_two
  filter_upwards [h] with ω hω
  rw [hω, integral_innovation_mul S hU hP p]




theorem ae_tendsto_condExp_innovation_mul (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hcont : ContinuousAt S.kernel p)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n : ℕ => Matrix.of fun i j =>
        ((Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))[fun ω : ℕ → E =>
          innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n) i *
            innovation U S p (S.state ha q₀ n (samplePrefix n ω)) (ω n) j |
              prefixFiltration E n]) ω) atTop
        (𝓝 (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) := by
  have h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      ∀ (n : ℕ) (i j : m), _ := ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    condExp_innovation_mul S ha q₀ p hU hP n i j
  filter_upwards [h, ae_tendsto_innovationCovariance S ha q₀ p hP hcont hq] with ω hω hlim
  refine hlim.congr fun n => ?_
  ext i j
  exact (hω n i j).symm

end CovarianceLoss.LocalizedSampling
