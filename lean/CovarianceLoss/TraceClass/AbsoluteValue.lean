import CovarianceLoss.TraceClass.Space















namespace CovarianceLoss.TraceClass

open Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention CovarianceLoss.GaussianInterval
open scoped Topology ENNReal RealInnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A S : H →L[ℝ] H}

 
theorem traceENorm_le_of_norm_le {D : H →L[ℝ] H} (h : ∀ x, ‖D x‖ ≤ ‖A x‖) :
    traceENorm D ≤ traceENorm A := by
  by_cases hA : traceENorm A = ∞
  · rw [hA]
    exact le_top
  obtain ⟨ι, e, -, h1⟩ := exists_singular_basis hA
  have h2 : Summable fun i => ‖D (e i)‖ :=
    h1.summable.of_nonneg_of_le (fun i => norm_nonneg _) fun i => h (e i)
  have h3 : TraceNormLE D (traceENorm A).toReal := fun d x y hx hy =>
    (traceNormLE_tsum e h2 d x y hx hy).trans
      ((h2.tsum_le_tsum (fun i => h (e i)) h1.summable).trans_eq h1.tsum_eq)
  rw [← ENNReal.ofReal_toReal hA]
  exact (traceENorm_le_iff ENNReal.toReal_nonneg).2 h3

 
theorem norm_apply_eq_of_sq_eq (hS : S.IsPositive) (h : S ∘L S = A.adjoint ∘L A) (x : H) :
    ‖S x‖ = ‖A x‖ := by
  have h1 : ‖S x‖ ^ 2 = ‖A x‖ ^ 2 := by
    have h2 : ⟪S x, S x⟫ = ⟪(S ∘L S) x, x⟫ := (hS.1 (S x) x).symm
    rw [← real_inner_self_eq_norm_sq, h2, h, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

section Diagonal

variable {ι : Type*}

 
private noncomputable def compression (S : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (s : Finset ι) :
    Operator H :=
  ∑ i ∈ s, ∑ j ∈ s, ⟪S (b j), b i⟫ • Operator.tensor (b i) (b j)

omit [CompleteSpace H] in
private theorem inner_compression (S : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (s : Finset ι)
    (x y : H) : ⟪(compression S b s : H →L[ℝ] H) x, y⟫ =
      ⟪S (∑ j ∈ s, ⟪b j, x⟫ • b j), ∑ i ∈ s, ⟪b i, y⟫ • b i⟫ := by
  rw [compression, map_sum, map_sum, sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, sum_apply, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_apply, Operator.tensor_apply,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem trace_compression (S : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (s : Finset ι) :
    Operator.trace (compression S b s) = ∑ i ∈ s, ⟪S (b i), b i⟫ := by
  classical
  rw [compression, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, Operator.trace_tensor, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, Operator.trace_tensor, b.orthonormal.2 hj.symm, smul_zero]
  · exact fun h => absurd hi h

omit [CompleteSpace H] in
private theorem compression_isPositive (hS : S.IsPositive) (b : HilbertBasis ι ℝ H)
    (s : Finset ι) : (compression S b s : H →L[ℝ] H).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have h1 := inner_compression S b s x y
    have h2 := inner_compression S b s y x
    rw [real_inner_comm] at h2
    exact h1.trans ((hS.1 _ _).trans ((real_inner_comm _ _).trans h2.symm))
  · have h1 := inner_compression S b s x x
    exact (hS.inner_nonneg_left _).trans_eq h1.symm



theorem traceNormLE_of_diagonal (hS : S.IsPositive) (b : HilbertBasis ι ℝ H) {C : ℝ}
    (h : HasSum (fun i => ⟪S (b i), b i⟫) C) : TraceNormLE S C := by
  have h1 : ∀ x : H, Tendsto (fun s : Finset ι => ∑ i ∈ s, ⟪b i, x⟫ • b i) atTop (𝓝 x) :=
    fun x => (b.hasSum_repr x).congr_fun fun i => by rw [b.repr_apply_apply]
  refine traceNormLE_of_tendsto_inner (l := atTop)
    (F := fun s : Finset ι => (compression S b s : H →L[ℝ] H)) (fun x y => ?_)
    (Eventually.of_forall fun s => ?_)
  · simp only [inner_compression]
    exact ((S.continuous.tendsto x).comp (h1 x)).inner (h1 y)
  · refine Operator.norm_le_iff.1 ?_
    rw [Operator.norm_eq_trace (compression_isPositive hS b s), trace_compression]
    exact sum_le_hasSum s (fun i _ => hS.inner_nonneg_left (b i)) h



theorem traceENorm_eq_tsum (hS : S.IsPositive) (b : HilbertBasis ι ℝ H) :
    traceENorm S = ∑' i, ENNReal.ofReal ⟪S (b i), b i⟫ := by
  have h0 : ∀ i, 0 ≤ ⟪S (b i), b i⟫ := fun i => hS.inner_nonneg_left (b i)
  refine le_antisymm ?_ ?_
  · by_cases h : ∑' i, ENNReal.ofReal ⟪S (b i), b i⟫ = ∞
    · rw [h]
      exact le_top
    · have h1 : Summable fun i => ⟪S (b i), b i⟫ := by
        have h2 := ENNReal.summable_toReal h
        simpa only [ENNReal.toReal_ofReal (h0 _)] using h2
      rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1]
      exact (traceENorm_le_iff (tsum_nonneg h0)).2 (traceNormLE_of_diagonal hS b h1.hasSum)
  · by_cases h : traceENorm S = ∞
    · rw [h]
      exact le_top
    · have h1 := traceNormLE_toReal h
      have h2 := Operator.hasSum_trace b (Operator.ofLE S h1)
      rw [Operator.coe_ofLE] at h2
      rw [← ENNReal.ofReal_tsum_of_nonneg h0 h2.summable, ← ENNReal.ofReal_toReal h]
      exact ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (h1.diagonal b.orthonormal h2.summable.hasSum))



theorem traceENorm_eq_tsum_of_sq_eq (hS : S.IsPositive) (h : S ∘L S = A.adjoint ∘L A)
    (b : HilbertBasis ι ℝ H) : traceENorm A = ∑' i, ENNReal.ofReal ⟪S (b i), b i⟫ := by
  rw [← traceENorm_eq_tsum hS b]
  exact le_antisymm (traceENorm_le_of_norm_le fun x => (norm_apply_eq_of_sq_eq hS h x).ge)
    (traceENorm_le_of_norm_le fun x => (norm_apply_eq_of_sq_eq hS h x).le)

end Diagonal

section SquareRoot

omit [CompleteSpace H] in


theorem apply_eq_smul_of_sq_apply_eq (hS : S.IsPositive) {x : H} {r : ℝ} (hr : 0 ≤ r)
    (h : S (S x) = r ^ 2 • x) : S x = r • x := by
  rcases hr.eq_or_lt with rfl | hr
  · have h1 : ⟪S x, S x⟫ = 0 := by
      have h2 : ⟪S (S x), x⟫ = ⟪S x, S x⟫ := hS.1 (S x) x
      rw [← h2, h, zero_pow two_ne_zero, zero_smul, inner_zero_left]
    rw [inner_self_eq_zero.1 h1, zero_smul]
  · set y := S x - r • x with hy
    have h1 : S y + r • y = 0 := by
      rw [hy, map_sub, map_smul, h, smul_sub, smul_smul, pow_two]
      abel
    have h2 : ⟪S y, y⟫ + r * ‖y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← inner_add_left, h1,
        inner_zero_left]
    have h3 : r * ‖y‖ ^ 2 = 0 :=
      le_antisymm (by linarith [hS.inner_nonneg_left y]) (by positivity)
    have h4 : y = 0 := by
      simpa [hr.ne'] using h3
    exact sub_eq_zero.1 h4

 
theorem adjoint_apply_apply_of_orthogonal {ι : Type*} (e : HilbertBasis ι ℝ H)
    (ho : Pairwise fun i j => ⟪A (e i), A (e j)⟫ = 0) (i : ι) :
    A.adjoint (A (e i)) = ‖A (e i)‖ ^ 2 • e i := by
  refine e.repr.injective (lp.ext (funext fun j => ?_))
  rw [e.repr_apply_apply, e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_smul_right]
  by_cases hij : j = i
  · rw [hij, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one]
  · rw [ho hij, e.orthonormal.2 hij, mul_zero]

end SquareRoot

namespace Operator

private theorem exists_sqrt (A : Operator H) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℝ H) (S : Operator H), (S : H →L[ℝ] H).IsPositive ∧
      (∀ i, (S : H →L[ℝ] H) (e i) = ‖(A : H →L[ℝ] H) (e i)‖ • e i) ∧
      ∀ i, (A : H →L[ℝ] H).adjoint ((A : H →L[ℝ] H) (e i)) =
        ‖(A : H →L[ℝ] H) (e i)‖ ^ 2 • e i := by
  obtain ⟨ι, e, ho, h1⟩ := exists_singular_basis A.traceENorm_coe_ne_top
  have h2 : Summable fun i => ‖(A : H →L[ℝ] H) (e i)‖ • tensor (e i) (e i) := by
    refine Summable.of_norm (h1.summable.congr fun i => ?_)
    rw [norm_smul, norm_tensor, e.orthonormal.1 i, mul_one, mul_one, norm_norm]
  obtain ⟨S, hS⟩ := h2
  have h3 : ∀ x, HasSum (fun i => (‖(A : H →L[ℝ] H) (e i)‖ * ⟪e i, x⟫) • e i)
      ((S : H →L[ℝ] H) x) := fun x =>
    (((ContinuousLinearMap.apply ℝ H x).comp toCLML).hasSum hS).congr_fun fun i => by
      rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, mul_smul]
      exact congrArg _ (tensor_apply _ _ _).symm
  have h4 : ∀ x y, HasSum (fun i => ‖(A : H →L[ℝ] H) (e i)‖ * (⟪e i, x⟫ * ⟪e i, y⟫))
      ⟪(S : H →L[ℝ] H) x, y⟫ := fun x y => by
    rw [real_inner_comm]
    refine ((innerSL ℝ y).hasSum (h3 x)).congr_fun fun i => ?_
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (e i) y, mul_assoc]
  refine ⟨ι, e, S, ⟨fun x y => ?_, fun x => ?_⟩, fun j => ?_,
    adjoint_apply_apply_of_orthogonal e ho⟩
  · have h5 := h4 y x
    rw [real_inner_comm] at h5
    exact (h4 x y).unique (h5.congr_fun fun i => by rw [mul_comm ⟪e i, x⟫])
  · exact (h4 x x).nonneg fun i => mul_nonneg (norm_nonneg _) (mul_self_nonneg _)
  · refine (h3 (e j)).unique ?_
    have h5 := hasSum_single (f := fun i => (‖(A : H →L[ℝ] H) (e i)‖ * ⟪e i, e j⟫) • e i) j
      fun i hi => by rw [e.orthonormal.2 hi, mul_zero, zero_smul]
    rwa [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one] at h5



theorem exists_abs (A : Operator H) : ∃ S : Operator H, (S : H →L[ℝ] H).IsPositive ∧
    (S : H →L[ℝ] H) ∘L (S : H →L[ℝ] H) = (A : H →L[ℝ] H).adjoint ∘L (A : H →L[ℝ] H) ∧
    ∀ T : H →L[ℝ] H, T.IsPositive → T ∘L T = (A : H →L[ℝ] H).adjoint ∘L (A : H →L[ℝ] H) →
      T = S := by
  obtain ⟨ι, e, S, hS, h1, h2⟩ := exists_sqrt A
  have hd : Dense (Submodule.span ℝ (Set.range e) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span
  refine ⟨S, hS, ContinuousLinearMap.ext_on hd ?_, fun T hT h => ContinuousLinearMap.ext_on hd ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, h1, map_smul, h1,
      smul_smul, pow_two]
  · rintro _ ⟨i, rfl⟩
    rw [h1]
    refine apply_eq_smul_of_sq_apply_eq hT (norm_nonneg _) ?_
    rw [← h2 i]
    exact DFunLike.congr_fun h (e i)

 
noncomputable def absValue (A : Operator H) : Operator H := (exists_abs A).choose

theorem absValue_isPositive (A : Operator H) : (absValue A : H →L[ℝ] H).IsPositive :=
  (exists_abs A).choose_spec.1

 
theorem absValue_comp_absValue (A : Operator H) :
    (absValue A : H →L[ℝ] H) ∘L (absValue A : H →L[ℝ] H) =
      (A : H →L[ℝ] H).adjoint ∘L (A : H →L[ℝ] H) :=
  (exists_abs A).choose_spec.2.1

 
theorem eq_absValue (A : Operator H) {T : H →L[ℝ] H} (hT : T.IsPositive)
    (h : T ∘L T = (A : H →L[ℝ] H).adjoint ∘L (A : H →L[ℝ] H)) : T = absValue A :=
  (exists_abs A).choose_spec.2.2 T hT h

 
theorem norm_eq_trace_absValue (A : Operator H) : ‖A‖ = trace (absValue A) := by
  rw [← norm_eq_trace (absValue_isPositive A), norm_def, norm_def]
  exact congrArg ENNReal.toReal (le_antisymm
    (traceENorm_le_of_norm_le fun x =>
      (norm_apply_eq_of_sq_eq (absValue_isPositive A) (absValue_comp_absValue A) x).ge)
    (traceENorm_le_of_norm_le fun x =>
      (norm_apply_eq_of_sq_eq (absValue_isPositive A) (absValue_comp_absValue A) x).le))

end Operator

end CovarianceLoss.TraceClass
