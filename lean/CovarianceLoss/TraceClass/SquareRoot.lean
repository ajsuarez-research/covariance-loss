import CovarianceLoss.TraceClass.AbsoluteValue
import CovarianceLoss.TraceClass.Compression




















namespace CovarianceLoss.TraceClass

open MeasureTheory Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling
open Operator
open scoped Topology RealInnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section HilbertSchmidt

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]



theorem sum_norm_sq_le_of_hasSum {ι : Type*} (b : HilbertBasis ι ℝ H) {A : H →L[ℝ] F} {α : ℝ}
    (hA : HasSum (fun i => ‖A (b i)‖ ^ 2) α) {d : ℕ} {u : Fin d → H} (hu : Orthonormal ℝ u) :
    ∑ i, ‖A (u i)‖ ^ 2 ≤ α := by
  have h1 (x : H) : ⟪(A.adjoint ∘L A) x, x⟫ = ‖A x‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have h2 : TraceNormLE (A.adjoint ∘L A) α :=
    traceNormLE_of_diagonal (ContinuousLinearMap.isPositive_adjoint_comp_self A) b
      (hA.congr_fun fun i => h1 (b i))
  refine (Finset.sum_le_sum fun i _ => ?_).trans (h2 d u u hu hu)
  rw [h1]
  exact le_abs_self _

 
theorem traceNormLE_adjoint_comp {ι κ : Type*} (b : HilbertBasis ι ℝ H) (c : HilbertBasis κ ℝ H)
    {A D : H →L[ℝ] F} {α δ : ℝ} (hA : HasSum (fun i => ‖A (b i)‖ ^ 2) α)
    (hD : HasSum (fun i => ‖D (c i)‖ ^ 2) δ) : TraceNormLE (A.adjoint ∘L D) (√α * √δ) := by
  intro d x y hx hy
  calc ∑ i, ‖⟪(A.adjoint ∘L D) (x i), y i⟫‖ ≤ ∑ i, ‖A (y i)‖ * ‖D (x i)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, mul_comm]
        exact norm_inner_le_norm _ _
    _ ≤ √(∑ i, ‖A (y i)‖ ^ 2) * √(∑ i, ‖D (x i)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √α * √δ := mul_le_mul (Real.sqrt_le_sqrt (sum_norm_sq_le_of_hasSum b hA hy))
        (Real.sqrt_le_sqrt (sum_norm_sq_le_of_hasSum c hD hx)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)

end HilbertSchmidt

section SquareRoot



theorem exists_positive_sqrt {C : Operator H} (hC : (C : H →L[ℝ] H).IsPositive) :
    ∃ S : H →L[ℝ] H, S.IsPositive ∧ S ∘L S = C ∧
      ∀ T : H →L[ℝ] H, T.IsPositive → T ∘L T = C → T = S := by
  obtain ⟨ι, e, l, he⟩ := exists_hilbertBasis_eigenvectors
    (isCompactOperator_of_traceENorm C.traceENorm_coe_ne_top) hC.1
  have h1 (i : ι) : ⟪(C : H →L[ℝ] H) (e i), e i⟫ = l i := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have hl0 (i : ι) : 0 ≤ l i := (hC.inner_nonneg_left (e i)).trans_eq (h1 i)
  have hsum : Summable l := (hasSum_trace e C).summable.congr h1
  have h2 : Summable fun i => √(l i) • (rankOne ℝ (e i) (e i) : H →L[ℝ] H) := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsum (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h3 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hl0 i)] at h3
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg (∑ i ∈ t, l i))
      fun x => ?_) ((Real.sqrt_lt' hε).2 h3)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hl0 i), sum_apply]
    have h4 : ‖∑ i ∈ t, (√(l i) • (rankOne ℝ (e i) (e i) : H →L[ℝ] H)) x‖ ^ 2 =
        ∑ i ∈ t, l i * ⟪e i, x⟫ ^ 2 := by
      have h5 : ∑ i ∈ t, (√(l i) • (rankOne ℝ (e i) (e i) : H →L[ℝ] H)) x =
          ∑ i ∈ t, (√(l i) * ⟪e i, x⟫) • e i := Finset.sum_congr rfl fun i _ => by
        rw [smul_apply, rankOne_apply, smul_smul]
      rw [h5, ← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conj_trivial, ← sq, mul_pow, Real.sq_sqrt (hl0 i)]
    rw [h4, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hl0 i)
    have h6 := abs_real_inner_le_norm (e i) x
    rw [e.orthonormal.1 i, one_mul] at h6
    exact sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2
  obtain ⟨S, hS⟩ := h2
  have h3 (x : H) : HasSum (fun i => (√(l i) * ⟪e i, x⟫) • e i) (S x) :=
    ((ContinuousLinearMap.apply ℝ H x).hasSum hS).congr_fun fun i => by
      rw [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply, smul_smul]
  have h4 (x y : H) : HasSum (fun i => √(l i) * (⟪e i, x⟫ * ⟪e i, y⟫)) ⟪S x, y⟫ := by
    rw [real_inner_comm]
    refine ((innerSL ℝ y).hasSum (h3 x)).congr_fun fun i => ?_
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (e i) y, mul_assoc]
  have h5 (j : ι) : S (e j) = √(l j) • e j := by
    refine (h3 (e j)).unique ?_
    have h6 := hasSum_single (f := fun i => (√(l i) * ⟪e i, e j⟫) • e i) j
      fun i hi => by rw [e.orthonormal.2 hi, mul_zero, zero_smul]
    rwa [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one] at h6
  have hd : Dense (Submodule.span ℝ (Set.range e) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span
  refine ⟨S, ⟨fun x y => ?_, fun x => ?_⟩, ContinuousLinearMap.ext_on hd ?_,
    fun T hT h => ContinuousLinearMap.ext_on hd ?_⟩
  · have h6 := h4 y x
    rw [real_inner_comm] at h6
    exact (h4 x y).unique (h6.congr_fun fun i => by rw [mul_comm ⟪e i, x⟫])
  · exact (h4 x x).nonneg fun i => mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · rintro _ ⟨i, rfl⟩
    rw [ContinuousLinearMap.comp_apply, h5, map_smul, h5, smul_smul, Real.mul_self_sqrt (hl0 i), he]
  · rintro _ ⟨i, rfl⟩
    rw [h5]
    refine apply_eq_smul_of_sq_apply_eq hT (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (hl0 i), ← he]
    exact DFunLike.congr_fun h (e i)

omit [CompleteSpace H] in
 
theorem norm_sq_of_sq_eq {C S : H →L[ℝ] H} (hS : S.IsPositive) (h : S ∘L S = C) (x : H) :
    ‖S x‖ ^ 2 = ⟪C x, x⟫ := by
  rw [← h, ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq]
  exact (hS.1 (S x) x).symm

end SquareRoot

section LeftComp

theorem exists_leftComp (A : H →L[ℝ] H) (T : Operator H) :
    ∃ S : Operator H, (S : H →L[ℝ] H) = A ∘L (T : H →L[ℝ] H) ∧ ‖S‖ ≤ ‖A‖ * ‖T‖ := by
  obtain ⟨ι, e, -, h1, -⟩ := exists_singular_expansion T
  have h2 (i : ι) : ‖(A ∘L (T : H →L[ℝ] H)) (e i)‖ ≤ ‖A‖ * ‖(T : H →L[ℝ] H) (e i)‖ :=
    A.le_opNorm _
  have h3 : HasSum (fun i => ‖A‖ * ‖(T : H →L[ℝ] H) (e i)‖) (‖A‖ * ‖T‖) := h1.mul_left _
  have h4 : Summable fun i => ‖(A ∘L (T : H →L[ℝ] H)) (e i)‖ :=
    h3.summable.of_nonneg_of_le (fun i => norm_nonneg _) h2
  have h5 := traceNormLE_tsum e h4
  exact ⟨ofLE _ h5, rfl, (norm_le_of_traceNormLE (A := ofLE _ h5) h5).trans
    (hasSum_le h2 h4.hasSum h3)⟩

 
noncomputable def leftCompFun (A : H →L[ℝ] H) (T : Operator H) : Operator H :=
  (exists_leftComp A T).choose

theorem coe_leftCompFun (A : H →L[ℝ] H) (T : Operator H) :
    (leftCompFun A T : H →L[ℝ] H) = A ∘L (T : H →L[ℝ] H) :=
  (exists_leftComp A T).choose_spec.1

 
noncomputable def leftComp (A : H →L[ℝ] H) : Operator H →L[ℝ] Operator H :=
  LinearMap.mkContinuous
    { toFun := leftCompFun A
      map_add' := fun T T' => toCLM_injective (by
        rw [map_add]
        simp only [coe_leftCompFun, map_add, ContinuousLinearMap.comp_add])
      map_smul' := fun r T => toCLM_injective (by
        rw [RingHom.id_apply, map_smul]
        simp only [coe_leftCompFun, map_smul, ContinuousLinearMap.comp_smul]) }
    ‖A‖ fun T => (exists_leftComp A T).choose_spec.2

theorem coe_leftComp (A : H →L[ℝ] H) (T : Operator H) :
    (leftComp A T : H →L[ℝ] H) = A ∘L (T : H →L[ℝ] H) :=
  coe_leftCompFun A T

 
theorem norm_leftComp_le (A : H →L[ℝ] H) (T : Operator H) : ‖leftComp A T‖ ≤ ‖A‖ * ‖T‖ :=
  (exists_leftComp A T).choose_spec.2

 
theorem leftComp_tensor (A : H →L[ℝ] H) (x y : H) :
    leftComp A (tensor x y) = tensor (A x) y := by
  refine toCLM_injective (ContinuousLinearMap.ext fun z => ?_)
  rw [coe_leftComp, ContinuousLinearMap.comp_apply, tensor_apply, tensor_apply, map_smul]

 
theorem inner_starProjection_left {P : H →L[ℝ] H} (hP : IsStarProjection P) (x y : H) :
    ⟪P x, y⟫ = ⟪x, P y⟫ := by
  have h1 : P.adjoint = P := hP.isSelfAdjoint
  rw [← ContinuousLinearMap.adjoint_inner_right, h1]

 
theorem trace_leftComp_eq {P : H →L[ℝ] H} (hP : IsStarProjection P) (T : Operator H) :
    trace (leftComp P T) = trace (compress P T) := by
  have h : trace ∘L leftComp P = trace ∘L compress P := ext_tensor fun x y => by
    have h1 : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, leftComp_tensor,
      compress_tensor, trace_tensor, trace_tensor, ← inner_starProjection_left hP, h1]
  exact DFunLike.congr_fun h T

end LeftComp

section Compression

variable {C : Operator H} {P : H →L[ℝ] H}

 
theorem compress_isPositive (hC : (C : H →L[ℝ] H).IsPositive) (A : H →L[ℝ] H) :
    (compress A C : H →L[ℝ] H).IsPositive := by
  rw [coe_compress]
  exact hC.conj_adjoint A

 
theorem trace_compress_le (hC : (C : H →L[ℝ] H).IsPositive) (hP : IsStarProjection P) :
    trace (compress P C) ≤ trace C := by
  rw [← norm_eq_trace (compress_isPositive hC P), ← norm_eq_trace hC]
  refine (norm_compress_le P C).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact pow_le_one₀ (norm_nonneg _) hP.norm_le

 
theorem hasSum_norm_sq_sqrt {S : H →L[ℝ] H} (hS : S.IsPositive) (h : S ∘L S = C)
    (hP : IsStarProjection P) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HasSum (fun i => ‖(S ∘L P) (b i)‖ ^ 2) (trace (compress P C)) := by
  refine (hasSum_trace b (compress P C)).congr_fun fun i => ?_
  rw [ContinuousLinearMap.comp_apply, norm_sq_of_sq_eq hS h, coe_compress_of_isStarProjection hP]
  exact (inner_starProjection_left hP _ _).symm



theorem traceNormLE_block (hC : (C : H →L[ℝ] H).IsPositive) {Q : H →L[ℝ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    TraceNormLE (Q ∘L (C : H →L[ℝ] H) ∘L P)
      (√(trace (compress Q C)) * √(trace (compress P C))) := by
  obtain ⟨S, hS, h, -⟩ := exists_positive_sqrt hC
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have h1 : (S ∘L Q).adjoint ∘L (S ∘L P) = Q ∘L (C : H →L[ℝ] H) ∘L P := by
    have h2 : S.adjoint = S := hS.isSelfAdjoint
    have h3 : Q.adjoint = Q := hQ.isSelfAdjoint
    rw [ContinuousLinearMap.adjoint_comp, h2, h3, ← h]
    rfl
  rw [← h1]
  exact traceNormLE_adjoint_comp b b (hasSum_norm_sq_sqrt hS h hQ b)
    (hasSum_norm_sq_sqrt hS h hP b)



theorem norm_sub_compress_le (hC : (C : H →L[ℝ] H).IsPositive) (hP : IsStarProjection P) :
    ‖C - compress P C‖ ≤
      trace (leftComp (1 - P) C) + 2 * √(trace C) * √(trace (leftComp (1 - P) C)) := by
  have hQ : IsStarProjection (1 - P) := hP.one_sub
  rw [trace_leftComp_eq hQ]
  have h1 := traceNormLE_norm (compress (1 - P) C)
  rw [norm_eq_trace (compress_isPositive hC _), coe_compress_of_isStarProjection hQ] at h1
  have h2 : √(trace (compress P C)) ≤ √(trace C) := Real.sqrt_le_sqrt (trace_compress_le hC hP)
  have h3 := (h1.add (traceNormLE_block hC hP hQ)).add (traceNormLE_block hC hQ hP)
  refine (norm_le_of_traceNormLE ?_).trans (b := trace (compress (1 - P) C) +
    √(trace (compress (1 - P) C)) * √(trace (compress P C)) +
      √(trace (compress P C)) * √(trace (compress (1 - P) C))) ?_
  · have h4 : ((C - compress P C : Operator H) : H →L[ℝ] H) =
        (1 - P) ∘L (C : H →L[ℝ] H) ∘L (1 - P) + (1 - P) ∘L (C : H →L[ℝ] H) ∘L P +
          P ∘L (C : H →L[ℝ] H) ∘L (1 - P) := by
      rw [map_sub, coe_compress_of_isStarProjection hP]
      ext x
      simp
    rw [h4]
    exact h3
  · nlinarith [Real.sqrt_nonneg (trace (compress (1 - P) C)),
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (trace (compress (1 - P) C)))]



theorem norm_sub_compress_le_of_trace_le (hC : (C : H →L[ℝ] H).IsPositive)
    (hP : IsStarProjection P) {B : ℝ} (hB : 0 ≤ B) (h : trace C ≤ B ^ 2) :
    ‖C - compress P C‖ ≤
      trace (leftComp (1 - P) C) + 2 * B * √(trace (leftComp (1 - P) C)) := by
  refine (norm_sub_compress_le hC hP).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((Real.sqrt_le_left hB).2 h)
    zero_le_two) (Real.sqrt_nonneg _)



theorem trace_leftComp_covariance {E : Type*} [MeasurableSpace E] {q : Measure E}
    [IsProbabilityMeasure q] {Φ : E → H} (hP : IsStarProjection P) (hi : MemLp Φ 2 q) :
    trace (leftComp (1 - P) (covariance q Φ)) = featureVariance q fun y => (1 - P) (Φ y) := by
  rw [trace_leftComp_eq hP.one_sub, ← covariance_comp _ hi]
  exact trace_covariance ((1 - P).comp_memLp' hi)

end Compression

end CovarianceLoss.TraceClass
