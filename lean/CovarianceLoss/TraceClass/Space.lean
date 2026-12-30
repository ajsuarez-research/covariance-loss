import CovarianceLoss.Intervention.CovarianceConsistency
import CovarianceLoss.TraceClass.SingularBasis
import CovarianceLoss.TraceVariance














namespace CovarianceLoss.TraceClass

open Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention CovarianceLoss.GaussianInterval
open scoped Topology ENNReal RealInnerProductSpace

universe u

section Definition

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
def traceClassSubmodule : Submodule ℝ (H →L[ℝ] H) where
  carrier := {A | traceENorm A ≠ ∞}
  add_mem' hA hD := traceENorm_ne_top ((traceNormLE_toReal hA).add (traceNormLE_toReal hD))
  zero_mem' := traceENorm_ne_top (C := 0) fun d x y _ _ => by simp
  smul_mem' r _ hA := traceENorm_ne_top (traceNormLE_smul_abs (traceNormLE_toReal hA) r)

 
def Operator : Type u := traceClassSubmodule H

end Definition

namespace Operator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance : AddCommGroup (Operator H) := inferInstanceAs (AddCommGroup (traceClassSubmodule H))

instance : Module ℝ (Operator H) := inferInstanceAs (Module ℝ (traceClassSubmodule H))

 
def toCLM : Operator H →ₗ[ℝ] H →L[ℝ] H := (traceClassSubmodule H).subtype

instance : CoeHead (Operator H) (H →L[ℝ] H) := ⟨toCLM⟩

theorem toCLM_injective : Function.Injective (toCLM (H := H)) := Subtype.val_injective

 
def ofLE (A : H →L[ℝ] H) {C : ℝ} (h : TraceNormLE A C) : Operator H := ⟨A, traceENorm_ne_top h⟩

@[simp]
theorem coe_ofLE (A : H →L[ℝ] H) {C : ℝ} (h : TraceNormLE A C) : (ofLE A h : H →L[ℝ] H) = A := rfl

theorem traceENorm_coe_ne_top (A : Operator H) : traceENorm (A : H →L[ℝ] H) ≠ ∞ := A.2

theorem traceNormLE_coe (A : Operator H) :
    TraceNormLE (A : H →L[ℝ] H) (traceENorm (A : H →L[ℝ] H)).toReal :=
  traceNormLE_toReal A.2

theorem toReal_traceENorm_le {A : H →L[ℝ] H} {C : ℝ} (h : TraceNormLE A C) :
    (traceENorm A).toReal ≤ C := by
  have h0 : 0 ≤ C := by
    simpa using h 0 Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
      ⟨fun i => i.elim0, fun i => i.elim0⟩
  exact ENNReal.toReal_le_of_le_ofReal h0 ((traceENorm_le_iff h0).2 h)

 
noncomputable instance : NormedAddCommGroup (Operator H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun A => (traceENorm (A : H →L[ℝ] H)).toReal
      map_zero' := by
        refine le_antisymm (toReal_traceENorm_le fun d x y _ _ => ?_) ENNReal.toReal_nonneg
        simp
      add_le' := fun A D => by
        rw [map_add]
        exact toReal_traceENorm_le ((traceNormLE_coe A).add (traceNormLE_coe D))
      neg' := fun A => by
        have h (D : Operator H) : (traceENorm ((-D : Operator H) : H →L[ℝ] H)).toReal ≤
            (traceENorm (D : H →L[ℝ] H)).toReal := by
          have h1 := traceNormLE_smul_abs (traceNormLE_coe D) (-1)
          rw [neg_one_smul, abs_neg, abs_one, one_mul] at h1
          rw [map_neg]
          exact toReal_traceENorm_le h1
        refine le_antisymm (h A) ?_
        have h2 := h (-A)
        rwa [neg_neg] at h2
      eq_zero_of_map_eq_zero' := fun A hA => by
        have h1 := traceNormLE_coe A
        rw [hA] at h1
        refine toCLM_injective (ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_)
        have h2 := h1.coeff x y
        rw [zero_mul, zero_mul] at h2
        rw [map_zero, zero_apply, inner_zero_left]
        exact norm_le_zero_iff.1 h2 }

theorem norm_def (A : Operator H) : ‖A‖ = (traceENorm (A : H →L[ℝ] H)).toReal := rfl

 
theorem eNorm_eq_traceNorm (A : Operator H) : ‖A‖ₑ = traceNorm (A : H →L[ℝ] H) := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal (traceENorm_coe_ne_top A),
    traceNorm_eq_traceENorm]

theorem traceNormLE_norm (A : Operator H) : TraceNormLE (A : H →L[ℝ] H) ‖A‖ := traceNormLE_coe A

theorem norm_le_of_traceNormLE {A : Operator H} {C : ℝ} (h : TraceNormLE (A : H →L[ℝ] H) C) :
    ‖A‖ ≤ C := toReal_traceENorm_le h

theorem norm_le_iff {A : Operator H} {C : ℝ} : ‖A‖ ≤ C ↔ TraceNormLE (A : H →L[ℝ] H) C :=
  ⟨fun h => traceNormLE_mono (traceNormLE_norm A) h, norm_le_of_traceNormLE⟩

noncomputable instance : NormedSpace ℝ (Operator H) where
  norm_smul_le r A := by
    refine norm_le_of_traceNormLE ?_
    rw [map_smul, Real.norm_eq_abs]
    exact traceNormLE_smul_abs (traceNormLE_norm A) r

 
theorem norm_coe_le (A : Operator H) : ‖(A : H →L[ℝ] H)‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  by_cases h0 : ‖(A : H →L[ℝ] H) x‖ = 0
  · rw [h0]
    positivity
  have h1 := (traceNormLE_norm A).coeff x ((A : H →L[ℝ] H) x)
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two] at h1
  exact le_of_mul_le_mul_right h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

 
noncomputable def toCLML : Operator H →L[ℝ] H →L[ℝ] H :=
  toCLM.mkContinuous 1 fun A => by
    rw [one_mul]
    exact norm_coe_le A

@[simp]
theorem toCLML_apply (A : Operator H) : toCLML A = (A : H →L[ℝ] H) := rfl

 
theorem tendsto_iff_traceNorm {α : Type*} {l : Filter α} {F : α → Operator H} {A : Operator H} :
    Tendsto F l (𝓝 A) ↔
      Tendsto (fun a => traceNorm ((F a : H →L[ℝ] H) - (A : H →L[ℝ] H))) l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_congr fun a => ?_
  rw [eDist_eq_eNorm_sub, eNorm_eq_traceNorm, map_sub]

 
instance [CompleteSpace H] : CompleteSpace (Operator H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete
    ((toCLML (H := H)).uniformContinuous.comp_cauchySeq hA)
  have h1 : ∀ ε > 0, ∃ N, ∀ n ≥ N, TraceNormLE ((A n : H →L[ℝ] H) - D) ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hA ε hε
    refine ⟨N, fun n hn => traceNormLE_of_tendsto (l := atTop)
      (F := fun m => (A n : H →L[ℝ] H) - (A m : H →L[ℝ] H)) (fun x => ?_) ?_⟩
    · exact tendsto_const_nhds.sub
        (((ContinuousLinearMap.apply ℝ H x).continuous.tendsto D).comp hD)
    · filter_upwards [eventually_ge_atTop N] with m hm
      rw [← map_sub]
      refine norm_le_iff.1 ?_
      rw [← dist_eq_norm]
      exact (hN n hn m hm).le
  obtain ⟨C, hC⟩ : ∃ C, TraceNormLE D C := by
    obtain ⟨N, hN⟩ := h1 1 one_pos
    have h3 := traceNormLE_sub (traceNormLE_norm (A N)) (hN N le_rfl)
    rw [sub_sub_cancel] at h3
    exact ⟨_, h3⟩
  refine ⟨ofLE D hC, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_of_traceNormLE (A := A n - ofLE D hC) ?_).trans_lt (half_lt_self hε)
  rw [map_sub]
  exact hN n hn

 

 
noncomputable def tensor : H →L[ℝ] H →L[ℝ] Operator H :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ofLE (rankOne ℝ x y) (traceNormLE_rankOne x y))
      (fun x x' y => toCLM_injective (by simp [map_add]))
      (fun r x y => toCLM_injective (by simp [map_smul]))
      (fun x y y' => toCLM_injective (by simp [map_add]))
      (fun r x y => toCLM_injective (by simp [map_smul]))) 1
    fun x y => by
      rw [one_mul]
      exact norm_le_of_traceNormLE (traceNormLE_rankOne x y)

@[simp]
theorem coe_tensor (x y : H) : (tensor x y : H →L[ℝ] H) = rankOne ℝ x y := rfl

theorem tensor_apply (x y w : H) : (tensor x y : H →L[ℝ] H) w = ⟪y, w⟫ • x := rfl

 
theorem norm_tensor (x y : H) : ‖tensor x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm (norm_le_of_traceNormLE (traceNormLE_rankOne x y)) ?_
  have h1 := norm_coe_le (tensor x y)
  rwa [coe_tensor, norm_rankOne] at h1

section Expansion

variable [CompleteSpace H]



theorem hasSum_tensor (A : Operator H) {ι : Type*} (e : HilbertBasis ι ℝ H)
    (hs : Summable fun i => ‖(A : H →L[ℝ] H) (e i)‖) :
    HasSum (fun i => tensor ((A : H →L[ℝ] H) (e i)) (e i)) A := by
  have h1 : Summable fun i => tensor ((A : H →L[ℝ] H) (e i)) (e i) := by
    refine Summable.of_norm (hs.congr fun i => ?_)
    rw [norm_tensor, e.orthonormal.1 i, mul_one]
  have h2 : ∑' i, tensor ((A : H →L[ℝ] H) (e i)) (e i) = A := by
    refine toCLM_injective (ContinuousLinearMap.ext fun x => ?_)
    have h3 := (h1.hasSum.mapL (toCLML (H := H))).mapL (ContinuousLinearMap.apply ℝ H x)
    have h4 := (e.hasSum_repr x).mapL (A : H →L[ℝ] H)
    refine h3.unique (h4.congr_fun fun i => ?_)
    rw [map_smul, e.repr_apply_apply]
    rfl
  have h5 := h1.hasSum
  rwa [h2] at h5



theorem exists_singular_expansion (A : Operator H) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℝ H),
      (Pairwise fun i j => ⟪(A : H →L[ℝ] H) (e i), (A : H →L[ℝ] H) (e j)⟫ = 0) ∧
      HasSum (fun i => ‖(A : H →L[ℝ] H) (e i)‖) ‖A‖ ∧
      HasSum (fun i => tensor ((A : H →L[ℝ] H) (e i)) (e i)) A := by
  obtain ⟨ι, e, h1, h2⟩ := exists_singular_basis (traceENorm_coe_ne_top A)
  exact ⟨ι, e, h1, h2, hasSum_tensor A e h2.summable⟩

 
theorem dense_span_tensor :
    Dense (Submodule.span ℝ (Set.range fun p : H × H => tensor p.1 p.2) : Set (Operator H)) := by
  intro A
  obtain ⟨ι, e, -, -, h⟩ := exists_singular_expansion A
  exact mem_closure_of_tendsto h (Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(_, _), rfl⟩)

 
theorem ext_tensor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S T : Operator H →L[ℝ] F}
    (h : ∀ x y, S (tensor x y) = T (tensor x y)) : S = T := by
  refine ContinuousLinearMap.ext fun A => ?_
  obtain ⟨ι, e, -, -, h1⟩ := exists_singular_expansion A
  exact (h1.mapL S).unique ((h1.mapL T).congr_fun fun i => h _ _)

 
instance [TopologicalSpace.SeparableSpace H] : TopologicalSpace.SeparableSpace (Operator H) := by
  have h1 : Continuous fun p : H × H => tensor p.1 p.2 :=
    (tensor.continuous.comp continuous_fst).clm_apply continuous_snd
  have h2 := (TopologicalSpace.isSeparable_range h1).span (R := ℝ) |>.closure
  rw [dense_span_tensor.closure_eq] at h2
  exact TopologicalSpace.isSeparable_univ_iff.1 h2

end Expansion

 

section Trace

variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem summable_norm_diagonal (A : Operator H) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    Summable fun i => ‖⟪(A : H →L[ℝ] H) (b i), b i⟫‖ := by
  refine summable_of_sum_le (c := ‖A‖) (fun i => norm_nonneg _) fun s => ?_
  have h1 := b.orthonormal.comp (fun i : s => (i : ι)) Subtype.val_injective
  rw [← Finset.sum_coe_sort]
  exact sum_norm_inner_le (traceNormLE_norm A) h1 h1

 
noncomputable def diagonalSum {ι : Type*} (b : HilbertBasis ι ℝ H) : Operator H →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => ∑' i, ⟪(A : H →L[ℝ] H) (b i), b i⟫
      map_add' := fun A D => by
        rw [← (summable_norm_diagonal A b).of_norm.tsum_add (summable_norm_diagonal D b).of_norm]
        exact tsum_congr fun i => by rw [map_add, add_apply, inner_add_left]
      map_smul' := fun r A => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by rw [map_smul, smul_apply, real_inner_smul_left] } 1
    fun A => by
      rw [one_mul]
      have h1 := summable_norm_diagonal A b
      refine (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_of_sum_le fun s => ?_)
      have h2 := b.orthonormal.comp (fun i : s => (i : ι)) Subtype.val_injective
      rw [← Finset.sum_coe_sort]
      exact sum_norm_inner_le (traceNormLE_norm A) h2 h2

omit [CompleteSpace H] in
theorem hasSum_diagonalSum {ι : Type*} (b : HilbertBasis ι ℝ H) (A : Operator H) :
    HasSum (fun i => ⟪(A : H →L[ℝ] H) (b i), b i⟫) (diagonalSum b A) :=
  (summable_norm_diagonal A b).of_norm.hasSum

omit [CompleteSpace H] in
theorem diagonalSum_tensor {ι : Type*} (b : HilbertBasis ι ℝ H) (x y : H) :
    diagonalSum b (tensor x y) = ⟪x, y⟫ := by
  refine (hasSum_diagonalSum b (tensor x y)).unique ((b.hasSum_inner_mul_inner x y).congr_fun
    fun i => ?_)
  rw [tensor_apply, real_inner_smul_left, mul_comm, real_inner_comm y]

 
theorem diagonalSum_eq {ι κ : Type*} (b : HilbertBasis ι ℝ H) (b' : HilbertBasis κ ℝ H) :
    diagonalSum b = diagonalSum b' :=
  ext_tensor fun x y => by rw [diagonalSum_tensor, diagonalSum_tensor]

 
noncomputable def trace : Operator H →L[ℝ] ℝ :=
  diagonalSum (exists_hilbertBasis ℝ H).choose_spec.choose

 
theorem hasSum_trace {ι : Type*} (b : HilbertBasis ι ℝ H) (A : Operator H) :
    HasSum (fun i => ⟪(A : H →L[ℝ] H) (b i), b i⟫) (trace A) := by
  rw [trace, diagonalSum_eq _ b]
  exact hasSum_diagonalSum b A

 
@[simp]
theorem trace_tensor (x y : H) : trace (tensor x y) = ⟪x, y⟫ := diagonalSum_tensor _ x y

 
theorem abs_trace_le (A : Operator H) : |trace A| ≤ ‖A‖ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  exact (traceNormLE_norm A).diagonal b.orthonormal (hasSum_trace b A)

 
theorem norm_eq_trace {A : Operator H} (hA : (A : H →L[ℝ] H).IsPositive) : ‖A‖ = trace A := by
  refine le_antisymm ?_ ((le_abs_self _).trans (abs_trace_le A))
  obtain ⟨ι, e, s, hs⟩ := exists_hilbertBasis_eigenvectors
    (isCompactOperator_of_traceENorm A.traceENorm_coe_ne_top) hA.1
  have h1 : ∀ i, ⟪(A : H →L[ℝ] H) (e i), e i⟫ = s i := fun i => by
    rw [hs, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have h2 : ∀ i, 0 ≤ s i := fun i => (hA.inner_nonneg_left (e i)).trans_eq (h1 i)
  have h3 : ∀ i, ‖(A : H →L[ℝ] H) (e i)‖ = s i := fun i => by
    rw [hs, norm_smul, e.orthonormal.1 i, mul_one, Real.norm_of_nonneg (h2 i)]
  have h4 : HasSum (fun i => ‖(A : H →L[ℝ] H) (e i)‖) (trace A) :=
    (hasSum_trace e A).congr_fun fun i => by rw [h3, h1]
  exact norm_le_of_traceNormLE (h4.tsum_eq ▸ traceNormLE_tsum e h4.summable)

end Trace

end Operator

end CovarianceLoss.TraceClass
