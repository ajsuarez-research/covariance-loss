import CovarianceLoss.RankOneLimit
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
















namespace CovarianceLoss.TraceClass

open Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal RealInnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {C : ℝ}

 
theorem sum_norm_inner_le (h : TraceNormLE A C) {ι : Type*} [Fintype ι] {x y : ι → H}
    (hx : Orthonormal ℝ x) (hy : Orthonormal ℝ y) : ∑ i, ‖⟪A (x i), y i⟫‖ ≤ C := by
  let e := (Fintype.equivFin ι).symm
  have h1 := h _ (x ∘ e) (y ∘ e) (hx.comp e e.injective) (hy.comp e e.injective)
  rw [← e.sum_comp fun i => ‖⟪A (x i), y i⟫‖]
  exact h1

 
theorem traceNormLE_toReal (hA : traceENorm A ≠ ∞) : TraceNormLE A (traceENorm A).toReal :=
  (traceENorm_le_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal hA).ge

theorem traceENorm_ne_top (h : TraceNormLE A C) : traceENorm A ≠ ∞ := by
  have h0 : 0 ≤ C := by
    have h1 := h 0 Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    simpa using h1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((traceENorm_le_iff h0).2 h)

 
theorem traceNormLE_of_tendsto_inner {α : Type*} {l : Filter α} [l.NeBot] {F : α → H →L[ℝ] H}
    (hF : ∀ x y, Tendsto (fun a => ⟪F a x, y⟫) l (𝓝 ⟪A x, y⟫))
    (hb : ∀ᶠ a in l, TraceNormLE (F a) C) : TraceNormLE A C := by
  intro d x y hx hy
  refine le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ => (hF (x i) (y i)).norm) ?_
  exact hb.mono fun a ha => ha d x y hx hy

 
theorem traceNormLE_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {F : α → H →L[ℝ] H}
    (hF : ∀ x, Tendsto (fun a => F a x) l (𝓝 (A x))) (hb : ∀ᶠ a in l, TraceNormLE (F a) C) :
    TraceNormLE A C :=
  traceNormLE_of_tendsto_inner (fun x _ => (hF x).inner tendsto_const_nhds) hb

section Compact

 
theorem exists_small_form_off (hA : traceENorm A ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (x y : Fin d → H), ∀ z w : H, (∀ i, ⟪z, x i⟫ = 0) → (∀ i, ⟪w, y i⟫ = 0) →
      ‖⟪A z, w⟫‖ ≤ ε * ‖z‖ * ‖w‖ := by
  set T := (traceENorm A).toReal with hT
  have h1 := traceNormLE_toReal hA
  obtain ⟨d, x, y, hx, hy, h2⟩ : ∃ (d : ℕ) (x y : Fin d → H), Orthonormal ℝ x ∧ Orthonormal ℝ y ∧
      T - ε < ∑ i, ‖⟪A (x i), y i⟫‖ := by
    by_contra! h3
    have h4 : TraceNormLE A (T - ε) := fun d x y hx hy => h3 d x y hx hy
    have h5 : 0 ≤ T - ε := by
      simpa using h4 0 Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
        ⟨fun i => i.elim0, fun i => i.elim0⟩
    have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((traceENorm_le_iff h5).2 h4)
    rw [ENNReal.toReal_ofReal h5, ← hT] at h6
    linarith
  refine ⟨d, x, y, fun z w hz hw => ?_⟩
  by_cases hz0 : z = 0
  · simp [hz0]
  by_cases hw0 : w = 0
  · simp [hw0]
  have hz1 := norm_pos_iff.2 hz0
  have hw1 := norm_pos_iff.2 hw0
  have h3 : Orthonormal ℝ (Matrix.vecCons (‖z‖⁻¹ • z) x) := by
    rw [orthonormal_vecCons_iff]
    refine ⟨?_, fun i => ?_, hx⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz1.ne']
    · rw [real_inner_smul_left, hz, mul_zero]
  have h4 : Orthonormal ℝ (Matrix.vecCons (‖w‖⁻¹ • w) y) := by
    rw [orthonormal_vecCons_iff]
    refine ⟨?_, fun i => ?_, hy⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw1.ne']
    · rw [real_inner_smul_left, hw, mul_zero]
  have h5 := h1 _ _ _ h3 h4
  rw [Fin.sum_univ_succ] at h5
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_mul, norm_inv, norm_norm] at h5
  have h6 : ‖z‖⁻¹ * (‖w‖⁻¹ * ‖⟪A z, w⟫‖) ≤ ε := by linarith
  calc ‖⟪A z, w⟫‖ = ‖z‖⁻¹ * (‖w‖⁻¹ * ‖⟪A z, w⟫‖) * (‖z‖ * ‖w‖) := by field_simp
    _ ≤ ε * (‖z‖ * ‖w‖) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

 
theorem isCompactOperator_of_traceENorm [CompleteSpace H] (hA : traceENorm A ≠ ∞) :
    IsCompactOperator A := by
  have hcl : A ∈ closure {F : H →L[ℝ] H | IsCompactOperator F} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨d, x, y, h1⟩ := exists_small_form_off hA (half_pos hε)
    set X := Submodule.span ℝ (Set.range x) with hX
    set Y := Submodule.span ℝ (Set.range y) with hY
    have : FiniteDimensional ℝ X := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    have : FiniteDimensional ℝ Y := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
    have hc (V : Submodule ℝ H) [FiniteDimensional ℝ V] : IsCompactOperator V.starProjection := by
      have : ProperSpace V := FiniteDimensional.proper_real V
      exact (isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto).clm_comp
        V.subtypeL
    set F := Y.starProjection ∘L A + (A - Y.starProjection ∘L A) ∘L X.starProjection with hF
    refine ⟨F, ?_, ?_⟩
    · refine IsCompactOperator.add ((hc Y).comp_clm A) ?_
      exact (hc X).clm_comp (A - Y.starProjection ∘L A)
    · have h2 (z : H) : (A - F) z =
          A (z - X.starProjection z) - Y.starProjection (A (z - X.starProjection z)) := by
        simp only [hF, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun z => ?_)
        (half_lt_self hε)
      set z' := z - X.starProjection z with hz'
      set w := (A - F) z with hw
      have hw2 : w = A z' - Y.starProjection (A z') := h2 z
      have h3 : ∀ i, ⟪z', x i⟫ = 0 := fun i =>
        X.starProjection_inner_eq_zero _ _ (Submodule.subset_span (Set.mem_range_self i))
      have h4 : ∀ i, ⟪w, y i⟫ = 0 := fun i => by
        rw [hw2]
        exact Y.starProjection_inner_eq_zero _ _ (Submodule.subset_span (Set.mem_range_self i))
      have h5 : ⟪A z', w⟫ = ‖w‖ ^ 2 := by
        have h6 : ⟪Y.starProjection (A z'), w⟫ = 0 := by
          rw [real_inner_comm, hw2]
          exact Y.starProjection_inner_eq_zero _ _ (Y.starProjection_apply_mem _)
        have h7 : A z' = w + Y.starProjection (A z') := by
          rw [hw2, sub_add_cancel]
        rw [h7, inner_add_left, h6, add_zero, real_inner_self_eq_norm_sq]
      have h8 : ‖z'‖ ≤ ‖z‖ := by
        rw [hz', ← X.starProjection_orthogonal_val]
        exact (Xᗮ.starProjection.le_of_opNorm_le Xᗮ.starProjection_norm_le z).trans_eq (one_mul _)
      have h10 := h1 z' w h3 h4
      rw [h5, Real.norm_of_nonneg (sq_nonneg _)] at h10
      by_cases h11 : ‖w‖ = 0
      · rw [h11]
        positivity
      have h12 : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h11)
      have h13 : ‖w‖ ≤ ε / 2 * ‖z'‖ := by
        refine le_of_mul_le_mul_right ?_ h12
        rw [← pow_two]
        exact h10
      exact h13.trans (mul_le_mul_of_nonneg_left h8 (half_pos hε).le)
  rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hcl

end Compact

section Basis

variable [CompleteSpace H]

 
theorem exists_hilbertBasis_eigenvectors {T : H →L[ℝ] H} (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℝ H) (s : ι → ℝ), ∀ i, T (e i) = s i • e i := by
  let V (μ : ℝ) : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) μ
  have hc (μ : ℝ) : CompleteSpace (V μ) :=
    inferInstanceAs (CompleteSpace (Module.End.eigenspace (T : Module.End ℝ H) μ))
  choose w b hb using fun μ : ℝ => exists_hilbertBasis ℝ (V μ)
  let f : (Σ μ, w μ) → H := fun a => (b a.1 a.2 : V a.1)
  have h1 : Orthonormal ℝ f :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (b μ).orthonormal
  have h2 : (Submodule.span ℝ (Set.range f))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs]
    intro x hx
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ
    rw [Submodule.mem_orthogonal]
    intro z hz
    have h3 := ((b μ).hasSum_repr (⟨z, hz⟩ : V μ)).mapL ((innerSL ℝ x).comp (V μ).subtypeL)
    have h4 (i : w μ) : ((innerSL ℝ x).comp (V μ).subtypeL)
        ((b μ).repr (⟨z, hz⟩ : V μ) i • b μ i) = 0 := by
      have h5 : ⟪f ⟨μ, i⟩, x⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
      rw [map_smul]
      change _ • ⟪x, f ⟨μ, i⟩⟫ = 0
      rw [real_inner_comm, h5, smul_zero]
    simp only [h4] at h3
    rw [real_inner_comm]
    exact h3.unique hasSum_zero
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot h1 h2, fun a => a.1, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.1 (b a.1 a.2).2

omit [CompleteSpace H] in


theorem sum_norm_apply_le (h : TraceNormLE A C) {ι : Type*} {e : ι → H} (he : Orthonormal ℝ e)
    (ho : Pairwise fun i j => ⟪A (e i), A (e j)⟫ = 0) (s : Finset ι) :
    ∑ i ∈ s, ‖A (e i)‖ ≤ C := by
  classical
  set t := s.filter fun i => A (e i) ≠ 0 with ht
  have h1 : ∑ i ∈ s, ‖A (e i)‖ = ∑ i ∈ t, ‖A (e i)‖ := by
    rw [ht, Finset.sum_filter_of_ne]
    exact fun i _ hi h0 => hi (by rw [h0, norm_zero])
  have h0 (i : t) : ‖A (e i)‖ ≠ 0 := norm_ne_zero_iff.2 (Finset.mem_filter.1 i.2).2
  have h2 : Orthonormal ℝ fun i : t => ‖A (e i)‖⁻¹ • A (e i) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 i)]
    · change ⟪‖A (e i)‖⁻¹ • A (e i), ‖A (e j)‖⁻¹ • A (e j)⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, ho fun h => hij (Subtype.ext h), mul_zero,
        mul_zero]
  have h3 := sum_norm_inner_le h (he.comp (fun i : t => (i : ι)) Subtype.val_injective) h2
  rw [h1, ← Finset.sum_coe_sort]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le h3
  rw [Function.comp_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
    inv_mul_cancel_left₀ (h0 i), norm_norm]

omit [CompleteSpace H] in
 
theorem traceNormLE_tsum {ι : Type*} (b : HilbertBasis ι ℝ H) (hs : Summable fun i => ‖A (b i)‖) :
    TraceNormLE A (∑' i, ‖A (b i)‖) := by
  classical
  refine traceNormLE_of_tendsto (l := atTop) (F := fun s : Finset ι =>
    ∑ i ∈ s, rankOne ℝ (A (b i)) (b i)) (fun x => ?_) (Eventually.of_forall fun s => ?_)
  · have h1 := (b.hasSum_repr x).mapL A
    simp only [sum_apply, rankOne_apply]
    refine h1.congr fun s => Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [map_smul, b.repr_apply_apply]
  · have h2 : TraceNormLE (∑ i ∈ s, rankOne ℝ (A (b i)) (b i)) (∑ i ∈ s, ‖A (b i)‖) := by
      induction s using Finset.induction_on with
      | empty =>
        intro d x y _ _
        simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have h3 := traceNormLE_rankOne (A (b i)) (b i)
        rw [b.orthonormal.1 i, mul_one] at h3
        exact h3.add ih
    exact fun d x y hx hy => (h2 d x y hx hy).trans (hs.sum_le_tsum s fun i _ => norm_nonneg _)



theorem exists_singular_basis (hA : traceENorm A ≠ ∞) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℝ H), (Pairwise fun i j => ⟪A (e i), A (e j)⟫ = 0) ∧
      HasSum (fun i => ‖A (e i)‖) (traceENorm A).toReal := by
  have hT : IsCompactOperator (A.adjoint ∘L A) :=
    (isCompactOperator_of_traceENorm hA).clm_comp A.adjoint
  obtain ⟨ι, e, s, he⟩ := exists_hilbertBasis_eigenvectors hT
    (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSymmetric
  have ho : Pairwise fun i j => ⟪A (e i), A (e j)⟫ = 0 := fun i j hij => by
    beta_reduce
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, he,
      real_inner_smul_left, e.orthonormal.2 hij, mul_zero]
  have h1 := sum_norm_apply_le (traceNormLE_toReal hA) e.orthonormal ho
  have h2 : Summable fun i => ‖A (e i)‖ :=
    summable_of_sum_le (fun i => norm_nonneg _) h1
  refine ⟨ι, e, ho, ?_⟩
  have h3 : ∑' i, ‖A (e i)‖ = (traceENorm A).toReal := by
    refine le_antisymm (h2.tsum_le_of_sum_le h1) ?_
    have h4 : 0 ≤ ∑' i, ‖A (e i)‖ := tsum_nonneg fun i => norm_nonneg _
    exact ENNReal.toReal_le_of_le_ofReal h4 ((traceENorm_le_iff h4).2 (traceNormLE_tsum e h2))
  rw [← h3]
  exact h2.hasSum

end Basis

end CovarianceLoss.TraceClass
