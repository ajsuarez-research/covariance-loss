import Mathlib.Analysis.CStarAlgebra.Matrix
import CovarianceLoss.SimplexTangent
import CovarianceLoss.SpectralCollapse.PersistentRule
import CovarianceLoss.SpectralCollapse.StateRecursion
import CovarianceLoss.SpectralCollapse.WindowDecomposition












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
open CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace

universe u

section Coordinates

variable {E m : Type*} [Fintype E] [DecidableEq E] [Fintype m] [DecidableEq m] {K : Matrix E E ℝ}
  {U : Matrix E m ℝ}

 
noncomputable def tangentCoord (U : Matrix E m ℝ) :
    EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Uᵀ)

omit [DecidableEq m] in
theorem ofLp_tangentCoord (v : EuclideanSpace ℝ E) :
    (tangentCoord U v).ofLp = Uᵀ *ᵥ v.ofLp :=
  rfl

theorem simplexProjector_mulVec {v : E → ℝ} (hv : ∑ i, v i = 0) :
    simplexProjector E *ᵥ v = v := by
  have h1 : simplexOnes E ⬝ᵥ v = 0 := by simpa [simplexOnes, dotProduct] using hv
  rw [simplexProjector, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, h1]
  simp

omit [DecidableEq m] in
 
theorem mulVec_transpose_mulVec (hP : U * Uᵀ = simplexProjector E) {v : E → ℝ}
    (hv : ∑ i, v i = 0) : U *ᵥ (Uᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, hP, simplexProjector_mulVec hv]

omit [DecidableEq m] in
 
theorem norm_tangentCoord (hP : U * Uᵀ = simplexProjector E) {v : EuclideanSpace ℝ E}
    (hv : ∑ i, v i = 0) : ‖tangentCoord U v‖ = ‖v‖ := by
  have h1 : ‖tangentCoord U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_tangentCoord, star_trivial, star_trivial]
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_transpose_mulVec hP hv]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem sum_transpose_mulVec_real (hK : K ∈ rowStochastic ℝ E) (v : E → ℝ) :
    ∑ j, (Kᵀ *ᵥ v) j = ∑ i, v i := by
  simp only [mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hK i, one_mul]

 
theorem l1_transpose_mulVec_le (hK : K ∈ rowStochastic ℝ E) (v : EuclideanSpace ℝ E) :
    l1 (WithLp.toLp 2 (Kᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ E) ≤ l1 v := by
  rw [l1_apply, l1_apply]
  calc ∑ j, |(Kᵀ *ᵥ v.ofLp) j| ≤ ∑ j, ∑ i, K i j * |v i| := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [mulVec, dotProduct, transpose_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hK)]
    _ = ∑ i, |v i| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hK i, one_mul]

theorem sum_mulVec_eq_zero [Nonempty E] (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (x : m → ℝ) : ∑ i, (U *ᵥ x) i = 0 := by
  have h1 := tangent_transpose_mul_ones hU hP
  have h2 : simplexOnes E ⬝ᵥ (U *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h1, zero_dotProduct]
  simpa [simplexOnes, dotProduct] using h2

 
theorem toEuclideanCLM_tangentGain_tangentCoord (hP : U * Uᵀ = simplexProjector E)
    {v : EuclideanSpace ℝ E} (hv : ∑ i, v i = 0) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain K U) (tangentCoord U v) =
      tangentCoord U (WithLp.toLp 2 (Kᵀ *ᵥ v.ofLp)) := by
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_toEuclideanCLM, ofLp_tangentCoord, ofLp_tangentCoord, tangentGain, ← mulVec_mulVec,
    mulVec_transpose_mulVec hP hv, ← mulVec_mulVec]

 
theorem norm_toEuclideanCLM_tangentGain_le [Nonempty E] (hK : K ∈ rowStochastic ℝ E)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) :
    ‖toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain K U)‖ ≤ √(Fintype.card E) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set v : EuclideanSpace ℝ E := WithLp.toLp 2 (U *ᵥ x.ofLp) with hv
  have hsum : ∑ i, v i = 0 := sum_mulVec_eq_zero hU hP x.ofLp
  have hx : tangentCoord U v = x := by
    refine WithLp.ofLp_injective 2 ?_
    rw [ofLp_tangentCoord, hv, mulVec_mulVec, hU, one_mulVec]
  have hsum' : ∑ i, (WithLp.toLp 2 (Kᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ E) i = 0 :=
    (sum_transpose_mulVec_real hK _).trans hsum
  calc ‖toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain K U) x‖
      = ‖(WithLp.toLp 2 (Kᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ E)‖ := by
        rw [← hx, toEuclideanCLM_tangentGain_tangentCoord hP hsum, norm_tangentCoord hP hsum']
    _ ≤ l1 v := (norm_le_l1 _).trans (l1_transpose_mulVec_le hK v)
    _ ≤ √(Fintype.card E) * ‖v‖ := l1_le_sqrt_card_mul_norm v
    _ = √(Fintype.card E) * ‖x‖ := by rw [← norm_tangentCoord hP hsum, hx]

end Coordinates

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {a : ℝ} {U : Matrix E m ℝ}

omit [DecidableEq E] in
theorem sum_sub_openSimplex (q p : openSimplex E) :
    ∑ i, ((q : EuclideanSpace ℝ E) - p) i = 0 := by
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, q.2.2, p.2.2, sub_self]

theorem sum_single_sub_openSimplex (y : E) (p : openSimplex E) :
    ∑ i, (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E)) i = 0 := by
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, p.2.2, PiLp.single_apply]
  simp

omit [DecidableEq E] in
theorem nonempty_of_openSimplex (p : openSimplex E) : Nonempty E := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := p.2.2
  simp at h1

omit [DecidableEq E] in
theorem norm_openSimplex_le_one (p : openSimplex E) : ‖(p : EuclideanSpace ℝ E)‖ ≤ 1 := by
  refine (norm_le_l1 _).trans (le_of_eq ?_)
  rw [l1_apply, ← p.2.2]
  exact Finset.sum_congr rfl fun i _ => abs_of_pos (p.2.1 i)

theorem norm_single_sub_openSimplex_le (y : E) (p : openSimplex E) :
    ‖EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_openSimplex_le_one p
  rw [PiLp.norm_single, norm_one]
  linarith

section Recursion

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem integral_single_sub (p : openSimplex E) :
    ∫ y, (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E))
      ∂(vecLaw (p : EuclideanSpace ℝ E)) = 0 := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => (p.2.1 j).le]
  ext i
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p.2.2, one_smul]
  simp [Finset.sum_apply, Pi.single_apply]




noncomputable def tangentRecursion (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) :
    GainRecursion (vecLaw (p : EuclideanSpace ℝ E)) (EuclideanSpace ℝ m) where
  state n x := tangentCoord U ((S.state ha q₀ n x : EuclideanSpace ℝ E) - p)
  gain n x := toEuclideanCLM (n := m) (𝕜 := ℝ)
    ((((n : ℝ) + 1) / (a + n + 1)) • tangentGain (S.kernel (S.state ha q₀ n x)) U)
  noise y := tangentCoord U (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E))
  gainBound := √(Fintype.card E)
  noiseBound := 2
  norm_gain_le n x := by
    have := nonempty_of_openSimplex p
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (norm_toEuclideanCLM_tangentGain_le (S.rowStochastic _) hU hP)
    rw [div_le_one h1]
    linarith
  norm_noise_le y := by
    rw [norm_tangentCoord hP (sum_single_sub_openSimplex y p)]
    exact norm_single_sub_openSimplex_le y p
  integral_noise := by
    rw [(tangentCoord U).integral_comp_comm Integrable.of_finite, integral_single_sub, map_zero]
  step n x y := by
    set q := S.state ha q₀ n x with hq
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsum : ∑ i, (EuclideanSpace.single y (1 : ℝ) - (q : EuclideanSpace ℝ E)) i = 0 :=
      sum_single_sub_openSimplex y q
    have hK : (WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ (EuclideanSpace.single y (1 : ℝ) -
        (q : EuclideanSpace ℝ E)).ofLp) : EuclideanSpace ℝ E) = S.row q y - q := by
      refine WithLp.ofLp_injective 2 ?_
      simp only [WithLp.ofLp_sub, mulVec_sub, S.invariant q, PersistentSmoother.row]
      rfl
    have hdiff : tangentCoord U (EuclideanSpace.single y 1 - (p : EuclideanSpace ℝ E)) -
        tangentCoord U ((q : EuclideanSpace ℝ E) - p) =
          tangentCoord U (EuclideanSpace.single y 1 - (q : EuclideanSpace ℝ E)) := by
      rw [← map_sub]
      congr 1
      abel
    rw [S.state_snoc ha q₀ n x y, ← hq, hdiff, map_smul, _root_.smul_apply,
      toEuclideanCLM_tangentGain_tangentCoord hP hsum, hK, smul_smul, PersistentSmoother.step,
      add_sub_right_comm, map_add, map_smul]
    congr 2
    field_simp

variable (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E) (hU : Uᵀ * U = 1)
  (hP : U * Uᵀ = simplexProjector E)

theorem tangentRecursion_path (n : ℕ) (ω : ℕ → E) :
    (tangentRecursion S ha q₀ p hU hP).path n ω =
      tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p) :=
  rfl

 
theorem norm_tangentRecursion_path (n : ℕ) (ω : ℕ → E) :
    ‖(tangentRecursion S ha q₀ p hU hP).path n ω‖ =
      ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ :=
  norm_tangentCoord hP (sum_sub_openSimplex _ p)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem continuousAt_gain (hcont : ContinuousAt S.kernel p) :
    ContinuousAt (fun z : openSimplex E × ℝ =>
      toEuclideanCLM (n := m) (𝕜 := ℝ) (z.2 • tangentGain (S.kernel z.1) U)) (p, 1) := by
  have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
    (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  refine h1.continuousAt.comp ?_
  have h2 : ContinuousAt (fun z : openSimplex E × ℝ => S.kernel z.1) (p, 1) :=
    ContinuousAt.comp (f := Prod.fst) (x := ((p, 1) : openSimplex E × ℝ)) hcont continuousAt_fst
  have h3 : ContinuousAt (fun z : openSimplex E × ℝ => tangentGain (S.kernel z.1) U) (p, 1) := by
    have h4 : Continuous fun M : Matrix E E ℝ => tangentGain M U := by
      unfold tangentGain
      fun_prop
    exact h4.continuousAt.comp h2
  exact continuousAt_snd.smul h3

omit [MeasurableSpace E] [MeasurableSingletonClass E] in


theorem exists_gain_sub_le (hcont : ContinuousAt S.kernel p) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ N : ℕ, ∀ i, N ≤ i → ∀ q : openSimplex E, ‖(q : EuclideanSpace ℝ E) - p‖ ≤ ρ →
      ‖toEuclideanCLM (n := m) (𝕜 := ℝ) ((((i : ℝ) + 1) / (a + i + 1)) • tangentGain (S.kernel q) U) -
        toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U)‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (continuousAt_gain (U := U) S p hcont) ε hε
  have h1 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) / (a + i + 1)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun i : ℕ => 1 - a * (a + i + 1 : ℝ)⁻¹) atTop (𝓝 (1 - a * 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.const_mul a ?_)
      refine Tendsto.inv_tendsto_atTop ?_
      refine tendsto_atTop_add_const_right _ _ ?_
      exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    rw [mul_zero, sub_zero] at h2
    refine h2.congr fun i => ?_
    have h3 : a + (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 h1 δ hδ)
  refine ⟨δ / 2, by positivity, N, fun i hi q hq => ?_⟩
  have h2 : dist ((q, ((i : ℝ) + 1) / (a + i + 1)) : openSimplex E × ℝ) (p, 1) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hN i hi⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    linarith
  have h3 := h h2
  simp only [one_smul] at h3
  rw [dist_eq_norm] at h3
  exact h3.le

 
theorem hasLocalGain_tangentRecursion (hcont : ContinuousAt S.kernel p) :
    (tangentRecursion S ha q₀ p hU hP).HasLocalGain
      (toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U)) := by
  intro ε hε
  obtain ⟨ρ, hρ, N, hN⟩ := exists_gain_sub_le (U := U) S p hcont ha hε
  refine ⟨ρ, hρ, N, fun i hi x hx => hN i hi _ ?_⟩
  exact (norm_tangentCoord hP (sum_sub_openSimplex _ p)).symm.le.trans hx




noncomputable def gainModulus (U : Matrix E m ℝ) (a : ℝ) (k n : ℕ) (M : ℝ) : ℝ :=
  sSup {r | ∃ i q, k ≤ i ∧ i < n ∧ ‖((q : openSimplex E) : EuclideanSpace ℝ E) - p‖ ≤ M / √n ∧
    r = ‖toEuclideanCLM (n := m) (𝕜 := ℝ)
        ((((i : ℕ) + 1 : ℝ) / (a + i + 1)) • tangentGain (S.kernel q) U) -
      toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel p) U)‖}

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem tendsto_gainModulus (hcont : ContinuousAt S.kernel p) (ha : 0 < a) {L : ℝ} (hL : 1 ≤ L)
    (M : ℝ) :
    Tendsto (fun n : ℕ => gainModulus S p U a ⌊(n : ℝ) / L⌋₊ n M) atTop (𝓝 0) := by
  have h0 (n : ℕ) : 0 ≤ gainModulus S p U a ⌊(n : ℝ) / L⌋₊ n M := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨i, q, -, -, -, rfl⟩
    exact norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, N, hN⟩ := exists_gain_sub_le (U := U) S p hcont ha (half_pos hε)
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_floor_div hL).eventually_ge_atTop N, h1.eventually_ge_atTop (M / ρ),
    h1.eventually_gt_atTop 0] with n hn hMρ hpos
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 n)]
  refine lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
  rintro r ⟨i, q, hi, -, hq, rfl⟩
  refine hN i (hn.trans hi) q (hq.trans ?_)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hρ] at hMρ
  linarith

 
theorem integral_inner_noise_sq (M : Matrix m m ℝ) (t : EuclideanSpace ℝ m) :
    ∫ y, ⟪t, toEuclideanCLM (n := m) (𝕜 := ℝ) M
        ((tangentRecursion S ha q₀ p hU hP).noise y)⟫ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      t.ofLp ⬝ᵥ ((M * tangentCovariance (p : EuclideanSpace ℝ E) U * Mᵀ) *ᵥ t.ofLp) := by
  set u : E → ℝ := U *ᵥ (Mᵀ *ᵥ t.ofLp) with hu
  have h1 : ∀ y, ⟪t, toEuclideanCLM (n := m) (𝕜 := ℝ) M
      ((tangentRecursion S ha q₀ p hU hP).noise y)⟫ =
        u y - ∑ j, (p : EuclideanSpace ℝ E) j * u j := by
    intro y
    rw [inner_toEuclideanCLM]
    change t.ofLp ⬝ᵥ M *ᵥ (Uᵀ *ᵥ (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E)).ofLp) = _
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose,
      transpose_transpose, ← hu, WithLp.ofLp_sub, dotProduct_sub]
    congr 1
    · change u ⬝ᵥ Pi.single y (1 : ℝ) = _
      rw [dotProduct_single, mul_one]
    · rw [dotProduct_comm]
      rfl
  simp only [h1]
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => (p.2.1 j).le]
  simp only [smul_eq_mul]
  rw [← probabilityCovariance_quadratic _ _ p.2.2, star_trivial, hu, tangentCovariance,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [dotProduct_mulVec t.ofLp, ← mulVec_transpose, dotProduct_mulVec (Mᵀ *ᵥ t.ofLp),
    ← mulVec_transpose, transpose_transpose]

end Recursion

end CovarianceLoss.SpectralCollapse
