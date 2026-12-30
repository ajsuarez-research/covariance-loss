import CovarianceLoss.PersistentCoverage.SmoothingCoverage
import CovarianceLoss.PersistentCoverage.SymmetricProposal
import CovarianceLoss.SpectralCollapse.TangentSpectrum


















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.GaussianInterval.PersistentSmoother
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Basis



theorem exists_tangentBasis (E : Type u) [Fintype E] [DecidableEq E] [Nonempty E] :
    ∃ U : Matrix E (Fin (Fintype.card E - 1)) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = simplexProjector E := by
  have hd : 0 < Fintype.card E := Fintype.card_pos
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ E, v = WithLp.toLp 2 fun _ => 1 := ⟨_, rfl⟩
  have hvi (i : E) : v i = 1 := by rw [hv]
  have hv0 : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty E›
    intro h
    have h1 := hvi i
    rw [h] at h1
    simp at h1
  have hvn : ‖v‖ ^ 2 = Fintype.card E := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hvi]
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ E) = (Fintype.card E - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace]; omega⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (Fintype.card E - 1) hv0
  refine ⟨Matrix.of fun i j => (b j : EuclideanSpace ℝ E) i, ?_, ?_⟩
  · ext i j
    have h1 := b.inner_eq_ite j i
    rw [Submodule.coe_inner, PiLp.inner_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, of_apply]
    simp only [RCLike.inner_apply, conj_trivial] at h1
    rw [h1]
    simp only [eq_comm]
  · have h2 (j : E) : (ℝ ∙ v)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.single j (1 : ℝ) - (Fintype.card E : ℝ)⁻¹ • v := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
      have h3 : ⟪v, EuclideanSpace.single j (1 : ℝ)⟫ = 1 := by
        rw [EuclideanSpace.inner_single_right]
        simp [hvi]
      rw [h3]
      simp [hvn]
    have h4 (j : E) : (ℝ ∙ v)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) =
        ∑ k, (b k : EuclideanSpace ℝ E) j • (b k : EuclideanSpace ℝ E) := by
      rw [b.starProjection_eq_sum_rankOne, _root_.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_right]
      simp
    ext i j
    have h5 := congrArg (fun w : EuclideanSpace ℝ E => w i) ((h4 j).symm.trans (h2 j))
    simp only [PiLp.sub_apply, PiLp.smul_apply, hvi, smul_eq_mul, mul_one, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply] at h5
    rw [Matrix.mul_apply, simplexProjector, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Matrix.one_apply]
    simp only [transpose_apply, of_apply, simplexOnes, mul_one, smul_eq_mul]
    rw [← Finset.sum_congr rfl fun k _ => mul_comm _ _] at h5
    rw [h5]
    simp

end Basis

section Positivity

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
 
theorem weightedChiSq_real_Iic_pos (w : m → ℝ) {c : ℝ} (hc : 0 < c) :
    0 < (weightedChiSq w).real (Set.Iic c) := by
  have _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hcont : Continuous fun z : m → ℝ => ∑ j, w j * z j ^ 2 := by fun_prop
  have hne : {z : m → ℝ | ∑ j, w j * z j ^ 2 < c}.Nonempty := ⟨0, by simpa using hc⟩
  have h1 := (isOpen_lt hcont continuous_const).measure_pos
    (Measure.pi fun _ : m => gaussianReal 0 1) hne
  rw [weightedChiSq_real_Iic]
  exact (ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)).trans_le
    (measureReal_mono fun z (hz : ∑ j, w j * z j ^ 2 < c) => hz.le)

 
theorem lawQuantile_weightedChiSq_pos [Nonempty m] {G : Matrix m m ℝ} (hG : G.PosDef)
    (hGh : G.IsHermitian) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lawQuantile (weightedChiSq hGh.eigenvalues) (1 - α) := by
  rw [lawQuantile_weightedChiSq hG.posSemidef hα]
  exact pow_pos (normQuantile_pos integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef hG) hα) 2

 
theorem lawQuantile_chiSq_pos [Nonempty m] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lawQuantile (weightedChiSq fun _ : m => 1) (1 - α) := by
  rw [lawQuantile_chiSq hα]
  exact pow_pos (normQuantile_pos integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef PosDef.one) hα) 2

end Positivity

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {U : Matrix E m ℝ}

 
theorem ne_one_of_isIrreducible [Nonempty E] [Nonempty m] {K : Matrix E E ℝ} (hK : K ∈ rowStochastic ℝ E)
    (hirr : K.IsIrreducible) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) : K ≠ 1 := by
  rintro rfl
  obtain ⟨j⟩ := ‹Nonempty m›
  have h1 := (transpose_mulVec_eq_zero_iff hU hP fun i => U i j).2
    ((mulVec_eq_self_iff hK hirr _).1 (one_mulVec _))
  have h2 : (Uᵀ * U) j j = 0 := congrFun h1 j
  rw [hU, Matrix.one_apply_eq] at h2
  exact one_ne_zero h2

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E] {a α : ℝ}





def StrictlyUndercovers (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (U : Matrix E m ℝ) (α : ℝ) : Prop :=
  (∀ f : E → ℝ, (∃ i j, f i ≠ f j) → ∃ L ∈ Set.Ioo 0 (1 - α),
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop (𝓝 L)) ∧
  (∃ L ∈ Set.Ioo 0 (1 - α),
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | (p : EuclideanSpace ℝ E) ∈
        (S.rule ha q₀).credibleBall (coordinate E) α n (samplePrefix n ω)}) atTop (𝓝 L)) ∧
  ∀ M : ∀ n, (Fin n → E) → Matrix m m ℝ, (∀ n, 0 < n → ∀ x, (M n x).PosDef) →
    (∀ i j, ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E)) (fun n x => M n x i j)
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U i j)) →
    ∃ L ∈ Set.Ioo 0 (1 - α),
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈
          continuationEllipsoid (S.rule ha q₀) U M α n (samplePrefix n ω)}) atTop (𝓝 L)

variable [Nonempty m]

section Irreducible

variable (S : PersistentSmoother E) {p : openSimplex E} (ha : 0 < a) (q₀ : openSimplex E)





theorem irreducible_undercoverage (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    (hirr : (S.kernel p).IsIrreducible) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictlyUndercovers S ha q₀ p U α := by
  have hK := S.rowStochastic p
  have hne := ne_one_of_isIrreducible hK hirr hU hP
  obtain ⟨V, hV, -⟩ := existsUnique_samplingCovariance S hA
  refine ⟨fun f hf => ?_, ?_, fun M hpd hM => ?_⟩
  · obtain ⟨-, h1, -, -, h2⟩ := persistent_scalar_coverage S ha q₀ hcont hU hP hA hV hq hf hα
    obtain ⟨⟨h3, h4, h5⟩, -⟩ := scalar_calibration p.2.1 p.2.2
      (fun i j => nonneg_of_mem_rowStochastic hK) (sum_row_of_mem_rowStochastic hK) (S.invariant p)
      hU hP hA hV hf
    exact ⟨_, ⟨limitCoverage_pos hα (div_pos h3 (h3.trans_le (h4.trans h5))), h2 hirr⟩, h1⟩
  · obtain ⟨hG, hH, -, h1, -, h2⟩ := persistent_ball_coverage S ha q₀ hcont hU hP hA hV hq hα
    exact ⟨_, ⟨weightedChiSq_real_Iic_pos _ (lawQuantile_weightedChiSq_pos
      (continuation_order S hU hP hA hV).1 hG hα), h2.2 hne⟩, h1⟩
  · obtain ⟨-, -, -, hN, -, h1, -, h2⟩ :=
      persistent_ellipsoid_coverage S ha q₀ hcont hU hP hA hV hq hpd hM hα
    exact ⟨_, ⟨weightedChiSq_real_Iic_pos _ (lawQuantile_chiSq_pos hα), h2.2 hne⟩, h1⟩

end Irreducible

section Metropolis

variable {H : Matrix E E ℝ} (hH : H ∈ Matrix.rowStochastic ℝ E) (hsymm : Hᵀ = H)
  (ha : 0 < a) (q₀ p : openSimplex E)





theorem metropolis_undercoverage (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hirr : H.IsIrreducible) (hρ : maxOffDiagonal H < 1 / 2)
    (hspec : ∀ lam, IsTangentEigenvalue ((metropolis H hH hsymm).kernel p) lam → 1 / 2 < lam.re)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictlyUndercovers (metropolis H hH hsymm) ha q₀ p U α := by
  refine irreducible_undercoverage _ ha q₀
    (continuous_kernel_metropolis hH hsymm).continuousAt hU hP (fun z hz => ?_) ?_
    (isIrreducible_metropolisMatrix hH hirr p) hα
  · have h1 := hspec z ((isTangentEigenvalue_iff_mem_spectrum
      ((metropolis H hH hsymm).rowStochastic p) hU hP).2 hz)
    rwa [one_div] at h1
  · filter_upwards [ae_tendsto_metropolis hH hsymm ha q₀ p hρ] with ω hω
    exact (continuous_subtypeVal.tendsto p).comp hω

 
theorem metropolis_undercoverage_of_lt_quarter (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) (hirr : H.IsIrreducible) (hρ : maxOffDiagonal H < 1 / 4)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictlyUndercovers (metropolis H hH hsymm) ha q₀ p U α :=
  metropolis_undercoverage hH hsymm ha q₀ p hU hP hirr (by linarith)
    (fun lam hlam => by
      linarith [(tangentEigenvalue_metropolis hH hsymm hirr p hlam).2.1]) hα

end Metropolis

end CovarianceLoss.PersistentCoverage
