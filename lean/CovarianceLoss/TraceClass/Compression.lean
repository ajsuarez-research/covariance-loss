import CovarianceLoss.TraceClass.Covariance















namespace CovarianceLoss.TraceClass

open MeasureTheory Filter InnerProductSpace
open Operator
open scoped Topology RealInnerProductSpace

universe u v

section Compress

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem exists_compress (A : H →L[ℝ] F) (T : Operator H) :
    ∃ S : Operator F, (S : F →L[ℝ] F) = A ∘L (T : H →L[ℝ] H) ∘L A.adjoint ∧
      ‖S‖ ≤ ‖A‖ ^ 2 * ‖T‖ := by
  obtain ⟨ι, e, -, h1, h2⟩ := exists_singular_expansion T
  have h3 (i : ι) : ‖tensor (A ((T : H →L[ℝ] H) (e i))) (A (e i))‖ ≤
      ‖A‖ ^ 2 * ‖(T : H →L[ℝ] H) (e i)‖ := by
    rw [norm_tensor, pow_two, mul_right_comm]
    refine mul_le_mul (A.le_opNorm _) ?_ (norm_nonneg _) (by positivity)
    simpa [e.orthonormal.1 i] using A.le_opNorm (e i)
  have h4 : HasSum (fun i => ‖A‖ ^ 2 * ‖(T : H →L[ℝ] H) (e i)‖) (‖A‖ ^ 2 * ‖T‖) := h1.mul_left _
  have h5 : Summable fun i => tensor (A ((T : H →L[ℝ] H) (e i))) (A (e i)) :=
    Summable.of_norm_bounded h4.summable h3
  refine ⟨_, ContinuousLinearMap.ext fun x => ?_, tsum_of_norm_bounded h4 h3⟩
  have h6 := (h5.hasSum.mapL (toCLML (H := F))).mapL (ContinuousLinearMap.apply ℝ F x)
  have h7 := ((h2.mapL (toCLML (H := H))).mapL
    (ContinuousLinearMap.apply ℝ H (A.adjoint x))).mapL A
  refine h6.unique (h7.congr_fun fun i => ?_)
  change (tensor (A ((T : H →L[ℝ] H) (e i))) (A (e i)) : F →L[ℝ] F) x =
    A ((tensor ((T : H →L[ℝ] H) (e i)) (e i) : H →L[ℝ] H) (A.adjoint x))
  rw [tensor_apply, tensor_apply, map_smul, ContinuousLinearMap.adjoint_inner_right]

 
noncomputable def compressFun (A : H →L[ℝ] F) (T : Operator H) : Operator F :=
  (exists_compress A T).choose

theorem coe_compressFun (A : H →L[ℝ] F) (T : Operator H) :
    (compressFun A T : F →L[ℝ] F) = A ∘L (T : H →L[ℝ] H) ∘L A.adjoint :=
  (exists_compress A T).choose_spec.1

 
noncomputable def compress (A : H →L[ℝ] F) : Operator H →L[ℝ] Operator F :=
  LinearMap.mkContinuous
    { toFun := compressFun A
      map_add' := fun T T' => toCLM_injective (ContinuousLinearMap.ext fun x => by
        rw [map_add]
        simp only [coe_compressFun, map_add]
        simp)
      map_smul' := fun r T => toCLM_injective (ContinuousLinearMap.ext fun x => by
        rw [RingHom.id_apply, map_smul]
        simp only [coe_compressFun, map_smul]
        simp) } (‖A‖ ^ 2) fun T => (exists_compress A T).choose_spec.2

 
theorem coe_compress (A : H →L[ℝ] F) (T : Operator H) :
    (compress A T : F →L[ℝ] F) = A ∘L (T : H →L[ℝ] H) ∘L A.adjoint :=
  coe_compressFun A T

 
theorem norm_compress_le (A : H →L[ℝ] F) (T : Operator H) : ‖compress A T‖ ≤ ‖A‖ ^ 2 * ‖T‖ :=
  (exists_compress A T).choose_spec.2

 
theorem coe_compress_of_isStarProjection {P : H →L[ℝ] H} (hP : IsStarProjection P)
    (T : Operator H) : (compress P T : H →L[ℝ] H) = P ∘L (T : H →L[ℝ] H) ∘L P := by
  have h1 : P.adjoint = P := hP.isSelfAdjoint
  rw [coe_compress, h1]

 
theorem compress_tensor (A : H →L[ℝ] F) (x y : H) :
    compress A (tensor x y) = tensor (A x) (A y) := by
  refine toCLM_injective (ContinuousLinearMap.ext fun z => ?_)
  rw [coe_compress, tensor_apply]
  change A ((tensor x y : H →L[ℝ] H) (A.adjoint z)) = _
  rw [tensor_apply, map_smul, ContinuousLinearMap.adjoint_inner_right]

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}

 
theorem covariance_comp (A : H →L[ℝ] F) (hi : MemLp Φ 2 q) :
    covariance q (fun y => A (Φ y)) = compress A (covariance q Φ) := by
  rw [covariance, covariance, map_sub, compress_tensor,
    A.integral_comp_comm (hi.integrable one_le_two),
    ← (compress A).integral_comp_comm (integrable_tensor hi hi)]
  simp only [compress_tensor]

end Compress

section Complement

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*}



noncomputable def complProj (b : ι → H) (s : Finset ι) : H →L[ℝ] H :=
  1 - ∑ i ∈ s, rankOne ℝ (b i) (b i)

omit [CompleteSpace H] in
theorem complProj_apply (b : ι → H) (s : Finset ι) (x : H) :
    complProj b s x = x - ∑ i ∈ s, ⟪b i, x⟫ • b i := by
  simp [complProj]

 
theorem trace_compress_compl {b : ι → H} (hb : Orthonormal ℝ b) (s : Finset ι) (T : Operator H) :
    trace (compress (complProj b s) T) =
      trace T - ∑ i ∈ s, ⟪(T : H →L[ℝ] H) (b i), b i⟫ := by
  classical
  have h1 : trace ∘L compress (complProj b s) = trace - ∑ i ∈ s, coeff (b i) (b i) := by
    refine ext_tensor fun x y => ?_
    have h2 : ⟪complProj b s x, complProj b s y⟫ = ⟪x, y⟫ - ∑ i ∈ s, ⟪b i, x⟫ * ⟪b i, y⟫ := by
      have h3 (i : ι) (hi : i ∈ s) : ⟪b i, complProj b s y⟫ = 0 := by
        rw [complProj_apply, inner_sub_right, inner_sum]
        simp only [real_inner_smul_right, orthonormal_iff_ite.1 hb]
        simp [hi]
      rw [complProj_apply b s x, inner_sub_left, sum_inner]
      simp only [real_inner_smul_left]
      rw [Finset.sum_eq_zero fun i hi => by rw [h3 i hi, mul_zero], sub_zero, complProj_apply,
        inner_sub_right, inner_sum]
      simp only [real_inner_smul_right, real_inner_comm x, mul_comm]
    change trace (compress (complProj b s) (tensor x y)) = _
    rw [compress_tensor, trace_tensor, h2]
    simp only [sub_apply, sum_apply, trace_tensor, coeff_apply, tensor_apply,
      real_inner_smul_left]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [real_inner_comm y (b i), real_inner_comm x (b i), mul_comm]
  have h2 : trace (compress (complProj b s) T) =
      (trace - ∑ i ∈ s, coeff (b i) (b i) : Operator H →L[ℝ] ℝ) T :=
    congrArg (fun L : Operator H →L[ℝ] ℝ => L T) h1
  rw [h2]
  simp only [sub_apply, sum_apply, coeff_apply]



theorem tendsto_trace_compress_compl (b : HilbertBasis ι ℝ H) (T : Operator H) :
    Tendsto (fun s : Finset ι => trace (compress (complProj b s) T)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : Finset ι => trace T - ∑ i ∈ s, ⟪(T : H →L[ℝ] H) (b i), b i⟫) atTop
      (𝓝 (trace T - trace T)) := tendsto_const_nhds.sub (hasSum_trace b T)
  rw [sub_self] at h1
  exact h1.congr fun s => (trace_compress_compl b.orthonormal s T).symm

end Complement

end CovarianceLoss.TraceClass
