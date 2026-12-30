import CovarianceLoss.ContinuationLimit.LocalLimit
import CovarianceLoss.ContinuationLimit.Restart
import CovarianceLoss.SpectralCollapse.RefreshLimit
import CovarianceLoss.SpectralCollapse.TangentRecursion




















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.CovarianceOrder
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Covariance

variable {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]



def continuationCov (K : Matrix E E ℝ) (q : E → ℝ) (W : Matrix E ι ℝ) : Matrix ι ι ℝ :=
  Wᵀ * Kᵀ * probabilityCovariance q * K * W

theorem dotProduct_continuationCov (K : Matrix E E ℝ) (q : E → ℝ) (W : Matrix E ι ℝ) (t : ι → ℝ) :
    t ⬝ᵥ (continuationCov K q W *ᵥ t) =
      (K *ᵥ (W *ᵥ t)) ⬝ᵥ (probabilityCovariance q *ᵥ (K *ᵥ (W *ᵥ t))) := by
  simp only [continuationCov, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq E] [Fintype ι] in
theorem _root_.Matrix.PosSemidef.transpose_mul_mul_same {M : Matrix E E ℝ} (hM : M.PosSemidef)
    (W : Matrix E ι ℝ) : (Wᵀ * M * W).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same W

omit [Fintype ι] in
theorem continuationCov_posSemidef (K : Matrix E E ℝ) (q : openSimplex E) (W : Matrix E ι ℝ) :
    (continuationCov K (q : EuclideanSpace ℝ E) W).PosSemidef := by
  have h1 := probabilityCovariance_posSemidef (fun i => (q.2.1 i).le) q.2.2
  have h2 := (h1.transpose_mul_mul_same K).transpose_mul_mul_same W
  simpa only [continuationCov, Matrix.mul_assoc] using h2

omit [Fintype ι] in
theorem continuous_continuationCov {X : Type*} [TopologicalSpace X] {k : X → Matrix E E ℝ}
    {v : X → E → ℝ} (hk : Continuous k) (hv : Continuous v) (W : Matrix E ι ℝ) :
    Continuous fun z => continuationCov (k z) (v z) W :=
  (((continuous_const.matrix_mul hk.matrix_transpose).matrix_mul
    (hv.matrix_diagonal.sub (hv.matrix_vecMulVec hv))).matrix_mul hk).matrix_mul continuous_const

omit [Fintype ι] in
 
theorem continuousAt_continuationCov (S : PersistentSmoother E) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) :
    ContinuousAt (fun q : openSimplex E => continuationCov (S.kernel q) (q : EuclideanSpace ℝ E) W)
      p :=
  ContinuousAt.comp₂ (f := fun z : Matrix E E ℝ × (E → ℝ) => continuationCov z.1 z.2 W)
    (continuous_continuationCov continuous_fst continuous_snd W).continuousAt hcont
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal).continuousAt

variable [DecidableEq ι]




theorem continuationCov_eq_tangent (K : Matrix E E ℝ) {q : E → ℝ} (hq : ∑ i, q i = 1)
    {U : Matrix E ι ℝ} (hP : U * Uᵀ = simplexProjector E) :
    continuationCov K q U = tangentContinuationCovariance q K U := by
  have h1 := covariance_factorization_of_projector hq hP
  rw [continuationCov]
  conv_lhs => rw [h1]
  simp only [tangentContinuationCovariance, tangentGain, tangentCovariance, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

end Covariance

section Feature

variable {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]

 
noncomputable def coordFeature (W : Matrix E ι ℝ) (y : E) : EuclideanSpace ℝ ι :=
  tangentCoord W (EuclideanSpace.single y 1)

theorem norm_coordFeature_le (W : Matrix E ι ℝ) (y : E) :
    ‖coordFeature W y‖ ≤ ‖tangentCoord W‖ := by
  refine ((tangentCoord W).le_opNorm _).trans (le_of_eq ?_)
  rw [PiLp.norm_single, norm_one, mul_one]

theorem inner_coordFeature (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι) (y : E) :
    ⟪t, coordFeature W y⟫ = (W *ᵥ t.ofLp) y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, coordFeature, ofLp_tangentCoord,
    dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  change (W *ᵥ t.ofLp) ⬝ᵥ Pi.single y (1 : ℝ) = _
  rw [dotProduct_single, mul_one]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem stronglyMeasurable_coordFeature (W : Matrix E ι ℝ) :
    StronglyMeasurable (coordFeature W) :=
  StronglyMeasurable.of_discrete

theorem integral_single_vecLaw (q : openSimplex E) :
    ∫ y, EuclideanSpace.single y (1 : ℝ) ∂(vecLaw (q : EuclideanSpace ℝ E)) = q := by
  rw [← massVec_eq_integral, massVec_vecLaw fun j => (q.2.1 j).le]

theorem integral_coordFeature_vecLaw (W : Matrix E ι ℝ) (q : openSimplex E) :
    ∫ y, coordFeature W y ∂(vecLaw (q : EuclideanSpace ℝ E)) = tangentCoord W q := by
  unfold coordFeature
  rw [(tangentCoord W).integral_comp_comm Integrable.of_finite, integral_single_vecLaw]

end Feature

section Rule

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) {a : ℝ} {ι : Type*} [Fintype ι]

 
theorem smoothedVariance_rule (ha : 0 < a) (q₀ : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) (n : ℕ) (x : Fin n → E) :
    smoothedVariance (S.rule ha q₀) (fun y => ⟪t, coordFeature W y⟫) n x =
      t.ofLp ⬝ᵥ (continuationCov (S.kernel (S.state ha q₀ n x))
        (S.state ha q₀ n x : EuclideanSpace ℝ E) W *ᵥ t.ofLp) := by
  obtain ⟨q, hq⟩ : ∃ q, q = S.state ha q₀ n x := ⟨_, rfl⟩
  have h1 : smoothedVariance (S.rule ha q₀) (fun y => ⟪t, coordFeature W y⟫) n x =
      Var[fun y => ∫ z, (W *ᵥ t.ofLp) z ∂(vecLaw (S.row q y));
        vecLaw (q : EuclideanSpace ℝ E)] := by
    simp only [inner_coordFeature, hq]
    rfl
  have h2 (y : E) : ∫ z, (W *ᵥ t.ofLp) z ∂(vecLaw (S.row q y)) =
      (S.kernel q *ᵥ (W *ᵥ t.ofLp)) y := by
    rw [integral_eq_sum_massVec, massVec_vecLaw (S.row_nonneg q y)]
    simp only [S.row_apply, smul_eq_mul]
    rfl
  rw [h1, ← hq]
  simp only [h2]
  rw [dotProduct_continuationCov]
  exact variance_vecLaw_eq_quadratic q (S.kernel q *ᵥ (W *ᵥ t.ofLp))



theorem exists_smoothedVariance_sub_le {p : openSimplex E} (hcont : ContinuousAt S.kernel p)
    (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (x : Fin n → E),
      ‖∫ y, EuclideanSpace.single y (1 : ℝ) ∂(S.rule ha q₀).opinion n x - p‖ ≤ δ →
        |smoothedVariance (S.rule ha q₀) (fun y => ⟪t, coordFeature W y⟫) n x -
          t.ofLp ⬝ᵥ (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp)| ≤ ε := by
  have h1 : ContinuousAt (fun q : openSimplex E => t.ofLp ⬝ᵥ
      (continuationCov (S.kernel q) (q : EuclideanSpace ℝ E) W *ᵥ t.ofLp)) p := by
    have h2 : Continuous fun M : Matrix ι ι ℝ => t.ofLp ⬝ᵥ (M *ᵥ t.ofLp) := by fun_prop
    exact h2.continuousAt.comp (continuousAt_continuationCov S hcont W)
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 h1 ε hε
  refine ⟨δ / 2, half_pos hδ, fun a ha q₀ n x hx => ?_⟩
  rw [smoothedVariance_rule]
  have h4 : ∫ y, EuclideanSpace.single y (1 : ℝ) ∂(S.rule ha q₀).opinion n x =
      (S.state ha q₀ n x : EuclideanSpace ℝ E) := integral_single_vecLaw _
  rw [h4] at hx
  have h5 := h3 (x := S.state ha q₀ n x) (by
    rw [Subtype.dist_eq, dist_eq_norm]
    linarith)
  rw [Real.dist_eq] at h5
  exact h5.le

variable [DecidableEq ι]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem charFun_continuationGaussian (K : Matrix E E ℝ) (p : openSimplex E) (W : Matrix E ι ℝ)
    (t : EuclideanSpace ℝ ι) :
    charFun (multivariateGaussian 0 (continuationCov K (p : EuclideanSpace ℝ E) W)) t =
      (Real.exp (-(t.ofLp ⬝ᵥ
        (continuationCov K (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp) / 2)) : ℂ) := by
  rw [charFun_multivariateGaussian (continuationCov_posSemidef K p W)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]






theorem tendsto_wassersteinTwo_start (ha : 0 < a) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) {u : ℕ → openSimplex E}
    (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => wassersteinTwo
      (errorLaw (S.rule (a := a + n) (by positivity) (u n)) (coordFeature W) n 0 Fin.elim0)
      (multivariateGaussian 0 (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W)))
      atTop (𝓝 0) := by
  have : Nonempty E := nonempty_of_openSimplex p
  refine tendsto_wassersteinTwo_errorLaw_of_local
    (fun n : ℕ => S.rule (a := a + n) (by positivity) (u n)) (fun n => by positivity)
    (stronglyMeasurable_coordFeature W) (norm_coordFeature_le W)
    (Ψ := fun y : E => EuclideanSpace.single y (1 : ℝ)) StronglyMeasurable.of_discrete (C := 1)
    (fun y => by simp) (ψ := (p : EuclideanSpace ℝ E)) (n := fun _ => 0) (m := fun n => n)
    (fun _ => Fin.elim0) (fun n => by simpa using ha.le) ?_ ?_ ?_
    (charFun_continuationGaussian (S.kernel p) p W) fun t ε hε => ?_
  · simpa using tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
  · simpa using tendsto_natCast_mul_inv_add a
  · refine hu.congr fun n => ?_
    exact (integral_single_vecLaw (u n)).symm
  · obtain ⟨δ, hδ, h⟩ := exists_smoothedVariance_sub_le S hcont W t hε
    exact ⟨δ, hδ, Eventually.of_forall fun j k z hz => h _ _ _ _ z hz⟩






theorem tendsto_wassersteinTwo_history (ha : 0 < a) (q₀ : openSimplex E) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) {x : ∀ n : ℕ, Fin n → E}
    (hx : Tendsto (fun n => (S.state ha q₀ n (x n) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => wassersteinTwo
      ((S.rule ha q₀).scaledFeatureLaw (coordFeature W) n (x n) : Measure (EuclideanSpace ℝ ι))
      (multivariateGaussian 0 (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W)))
      atTop (𝓝 0) := by
  refine (tendsto_wassersteinTwo_start S ha hcont W hx).congr fun n => ?_
  rw [errorLaw_self _ (stronglyMeasurable_coordFeature W),
    errorLaw_rule_eq_start S ha q₀ (coordFeature W) n n (by positivity) (x n)]

omit [DecidableEq ι] in
 
theorem settlesAt_rule (ha : 0 < a) (q₀ : openSimplex E) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) (t : EuclideanSpace ℝ ι) :
    SettlesAt (S.rule ha q₀) (fun y => ⟪t, coordFeature W y⟫)
      (fun y => EuclideanSpace.single y (1 : ℝ)) (p : EuclideanSpace ℝ E)
      (t.ofLp ⬝ᵥ (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W *ᵥ t.ofLp)) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_smoothedVariance_sub_le S hcont W t hε
  exact ⟨δ, hδ, 0, fun n _ x hx => h a ha q₀ n x hx⟩




theorem exists_wassersteinTwo_history_le (ha : 0 < a) (q₀ : openSimplex E) {p : openSimplex E}
    (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E,
      ‖(S.state ha q₀ n x : EuclideanSpace ℝ E) - p‖ ≤ δ → wassersteinTwo
        ((S.rule ha q₀).scaledFeatureLaw (coordFeature W) n x : Measure (EuclideanSpace ℝ ι))
        (multivariateGaussian 0 (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W)) ≤ ε := by
  have : Nonempty E := nonempty_of_openSimplex p
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_scaledFeatureLaw_le (S.rule ha q₀) ha
    (stronglyMeasurable_coordFeature W) (norm_coordFeature_le W)
    (Ψ := fun y : E => EuclideanSpace.single y (1 : ℝ)) StronglyMeasurable.of_discrete (C := 1)
    (fun y => by simp) (charFun_continuationGaussian (S.kernel p) p W)
    (settlesAt_rule S ha q₀ hcont W) hε
  refine ⟨δ, hδ, N, fun n hn x hx => hN n hn x ?_⟩
  rwa [show ∫ z, EuclideanSpace.single z (1 : ℝ) ∂(S.rule ha q₀).opinion n x =
    (S.state ha q₀ n x : EuclideanSpace ℝ E) from integral_single_vecLaw _]




theorem tendsto_measure_lt_wassersteinTwo_history (ha : 0 < a) (q₀ : openSimplex E)
    {p : openSimplex E} (hcont : ContinuousAt S.kernel p) (W : Matrix E ι ℝ) {P : Measure (ℕ → E)}
    (hq : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      P {ω | δ < ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖}) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε < wassersteinTwo
      ((S.rule ha q₀).scaledFeatureLaw (coordFeature W) n (samplePrefix n ω) :
        Measure (EuclideanSpace ℝ ι))
      (multivariateGaussian 0 (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W))})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_history_le S ha q₀ hcont W hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  exact absurd (hN n hn _ (not_lt.1 hcon)) hω.not_ge

end Rule

end CovarianceLoss.ContinuationLimit
