import CovarianceLoss.TraceNorm
import Mathlib.Analysis.InnerProductSpace.Spectrum
















namespace CovarianceLoss.CellStreams

open Filter InnerProductSpace Module
open scoped Topology RealInnerProductSpace

section Enumeration

variable {ι : Type*} {μ : ι → ℝ}

 
theorem exists_next (hf : ∀ t, 0 < t → {i | t ≤ μ i}.Finite) (F : Set ι) :
    ∃ o : Option ι, (∀ i, o = some i → i ∉ F ∧ 0 < μ i) ∧ ∀ i ∉ F, μ i ≤ o.elim 0 μ := by
  by_cases h : ∃ i ∉ F, 0 < μ i
  · obtain ⟨i₀, h1, h2⟩ := h
    have h3 : ({i | μ i₀ ≤ μ i} ∩ Fᶜ).Finite := (hf _ h2).inter_of_left _
    obtain ⟨i, hi, hmax⟩ := h3.exists_maximalFor μ _ ⟨i₀, le_refl (μ i₀), h1⟩
    refine ⟨some i, fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl := Option.some.inj hk
      exact ⟨hi.2, h2.trans_le hi.1⟩
    · rcases le_total (μ i) (μ k) with h4 | h4
      · exact hmax ⟨le_trans hi.1 h4, hk⟩ h4
      · exact h4
  · push Not at h
    exact ⟨none, fun i hi => (Option.some_ne_none i hi.symm).elim, h⟩




theorem exists_decreasing_enumeration (h0 : ∀ i, 0 ≤ μ i)
    (hf : ∀ t, 0 < t → {i | t ≤ μ i}.Finite) :
    ∃ s : ℕ → Option ι, (∀ j i, s j = some i → 0 < μ i) ∧
      (∀ j k i, s j = some i → s k = some i → j = k) ∧
      Antitone (fun j => (s j).elim 0 μ) ∧
      (∀ i, 0 < μ i → ∃ j, s j = some i) := by
  choose next h1 h2 using exists_next hf
  set used : ℕ → Set ι := fun j => Nat.rec ∅ (fun _ F => F ∪ {i | next F = some i}) j with hused
  have hu (j : ℕ) : used (j + 1) = used j ∪ {i | next (used j) = some i} := rfl
  have hmono : Monotone used := monotone_nat_of_le_succ fun j => by
    rw [hu]
    exact Set.subset_union_left
  have hanti : Antitone fun j => (next (used j)).elim 0 μ := antitone_nat_of_succ_le fun j => by
    rcases h3 : next (used (j + 1)) with _ | i
    · rcases h4 : next (used j) with _ | k
      · exact le_rfl
      · exact h0 k
    · exact h2 (used j) i fun h4 => (h1 _ i h3).1 (hmono j.le_succ h4)
  have hlt {j k : ℕ} {i : ι} (hj : next (used j) = some i) (hk : next (used k) = some i) :
      ¬ j < k := fun hjk =>
    (h1 _ i hk).1 (hmono (Nat.succ_le_of_lt hjk) (by
      rw [hu]
      exact Or.inr hj))
  refine ⟨fun j => next (used j), fun j i hj => (h1 _ i hj).2, fun j k i hj hk =>
    le_antisymm (not_lt.1 (hlt hk hj)) (not_lt.1 (hlt hj hk)), hanti, fun i hi => ?_⟩
  by_contra hne
  push Not at hne
  have h3 (j : ℕ) : i ∉ used j := by
    induction j with
    | zero => exact Set.notMem_empty i
    | succ j ih =>
      rw [hu]
      rintro (h4 | h4)
      · exact ih h4
      · exact hne j h4
  have h4 (j : ℕ) : ∃ k, next (used j) = some k ∧ μ i ≤ μ k := by
    have h5 := h2 (used j) i (h3 j)
    rcases h6 : next (used j) with _ | k
    · rw [h6] at h5
      exact absurd hi (not_lt.2 h5)
    · rw [h6] at h5
      exact ⟨k, rfl, h5⟩
  choose k hk1 hk2 using h4
  have hinj : Function.Injective k := fun a b hab => by
    have h5 := hk1 a
    rw [hab] at h5
    exact le_antisymm (not_lt.1 (hlt (hk1 b) h5)) (not_lt.1 (hlt h5 (hk1 b)))
  exact Set.infinite_of_injective_forall_mem hinj hk2 (hf _ hi)

 
theorem hasSum_enumeration {s : ℕ → Option ι} (hs : ∀ j k i, s j = some i → s k = some i → j = k)
    (hex : ∀ i, 0 < μ i → ∃ j, s j = some i) (h0 : ∀ i, 0 ≤ μ i) {F : ι → ℝ}
    (hF : ∀ i, μ i = 0 → F i = 0) {A : ℝ} (h : HasSum F A) :
    HasSum (fun j => (s j).elim 0 F) A := by
  have h1 (j : Function.support fun j => (s j).elim 0 F) : ∃ i, s j = some i := by
    rcases h2 : s j with _ | i
    · exact absurd (by simp only [h2, Option.elim]) j.2
    · exact ⟨i, rfl⟩
  choose i hi using h1
  refine (hasSum_iff_hasSum_of_ne_zero_bij i (fun a b hab => ?_) (fun k hk => ?_) fun j => ?_).1 h
  · exact Subtype.ext (hs _ _ _ (hi a) (by rw [hi b, hab]))
  · have h2 : 0 < μ k := lt_of_le_of_ne (h0 k) fun h3 => hk (hF k h3.symm)
    obtain ⟨j, hj⟩ := hex k h2
    have h3 : j ∈ Function.support fun j => (s j).elim 0 F := by
      simpa only [Function.mem_support, hj, Option.elim] using hk
    refine ⟨⟨j, h3⟩, Option.some.inj ?_⟩
    rw [← hi ⟨j, h3⟩, hj]
  · simp only [hi j, Option.elim]

end Enumeration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Eigenbasis



theorem exists_eigenbasis [CompleteSpace H] {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : (T : H →ₗ[ℝ] H).IsSymmetric) :
    ∃ (w : Set H) (e : HilbertBasis w ℝ H) (μ : w → ℝ), ∀ i, T (e i) = μ i • e i := by
  have h1 (m : ℝ) := exists_hilbertBasis ℝ (End.eigenspace (T : End ℝ H) m)
  choose w b hb using h1
  set v : (Σ m, w m) → H := fun k => (b k.1 k.2 : H) with hv
  have hon : Orthonormal ℝ v := by
    refine ⟨fun k => (b k.1).orthonormal.1 k.2, ?_⟩
    rintro ⟨m, i⟩ ⟨m', i'⟩ hne
    by_cases h2 : m = m'
    · subst h2
      exact (b m).orthonormal.2 fun h3 => hne (congrArg (Sigma.mk m) h3)
    · exact hs.orthogonalFamily_eigenspaces h2 (b m i) (b m' i')
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg ⊢
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem m y hy =>
      have h2 := ((b m).hasSum_repr ⟨y, hy⟩).mapL
        ((innerSL ℝ g).comp (End.eigenspace (T : End ℝ H) m).subtypeL)
      have h3 : (fun i => ((innerSL ℝ g).comp (End.eigenspace (T : End ℝ H) m).subtypeL)
          ((b m).repr ⟨y, hy⟩ i • b m i)) = fun _ => 0 := by
        funext i
        have h4 : ⟪(b m i : H), g⟫ = 0 := hg _ (Submodule.subset_span ⟨⟨m, i⟩, rfl⟩)
        rw [map_smul, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
        exact (congrArg _ h4).trans (smul_zero _)
      rw [h3] at h2
      have h4 := h2.unique hasSum_zero
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] at h4
      exact h4
    | zero => exact inner_zero_left _
    | add y z _ _ h2 h3 => rw [inner_add_left, h2, h3, add_zero]
  set f := HilbertBasis.mkOfOrthogonalEqBot hon hbot with hf
  have hfv : ⇑f = v := HilbertBasis.coe_mkOfOrthogonalEqBot hon hbot
  have hinj : Function.Injective v := hon.linearIndependent.injective
  set σ : Set.range v ≃ (Σ m, w m) := (Equiv.ofInjective v hinj).symm with hσ
  have hon' : Orthonormal ℝ fun i : Set.range v => v (σ i) := hon.comp σ σ.injective
  have hrange : Set.range (fun i : Set.range v => v (σ i)) = Set.range v :=
    σ.surjective.range_comp v
  refine ⟨Set.range v, HilbertBasis.mkOfOrthogonalEqBot hon' (by rw [hrange]; exact hbot),
    fun i => (σ i).1, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact End.mem_eigenspace_iff.1 (b (σ i).1 (σ i).2).2

end Eigenbasis

section Spectrum




structure IsOrderedSpectrum (T : H →L[ℝ] H) (v : ℕ → H) (lam : ℕ → ℝ) : Prop where
  antitone : Antitone lam
  nonneg : ∀ j, 0 ≤ lam j
  norm_eq_one : ∀ j, 0 < lam j → ‖v j‖ = 1
  eq_zero : ∀ j, lam j = 0 → v j = 0
  inner_eq_zero : ∀ j k, j ≠ k → ⟪v j, v k⟫ = 0
  apply_eq : ∀ j, T (v j) = lam j • v j
  hasSum_inner : ∀ x, HasSum (fun j => lam j * ⟪v j, x⟫ ^ 2) ⟪T x, x⟫

variable {S T : H →L[ℝ] H} {u v : ℕ → H} {g lam : ℕ → ℝ}

namespace IsOrderedSpectrum

 
theorem orthonormal (h : IsOrderedSpectrum T v lam) :
    Orthonormal ℝ fun j : {j // 0 < lam j} => v j :=
  ⟨fun j => h.norm_eq_one j j.2, fun j k hjk =>
    h.inner_eq_zero j k fun h1 => hjk (Subtype.ext h1)⟩

 
theorem sum_inner_sq_le (h : IsOrderedSpectrum T v lam) (F : Finset ℕ) (x : H) :
    ∑ j ∈ F, ⟪v j, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have h1 : ∑ j ∈ F, ⟪v j, x⟫ ^ 2 = ∑ j ∈ F.subtype fun j => 0 < lam j, ‖⟪v j, x⟫‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_subtype_eq_sum_filter (s := F) (p := fun j => 0 < lam j)
      fun j => ⟪v j, x⟫ ^ 2, Finset.sum_filter_of_ne]
    intro j _ hj
    refine lt_of_le_of_ne (h.nonneg j) fun h2 => hj ?_
    rw [h.eq_zero j h2.symm, inner_zero_left, zero_pow two_ne_zero]
  rw [h1]
  exact h.orthonormal.sum_inner_products_le x



theorem inner_le_of_orthogonal (h : IsOrderedSpectrum T v lam) (j : ℕ) {x : H}
    (hx : ∀ k < j, ⟪v k, x⟫ = 0) : ⟪T x, x⟫ ≤ lam j * ‖x‖ ^ 2 := by
  refine hasSum_le_of_sum_le (h.hasSum_inner x) fun F => ?_
  calc ∑ k ∈ F, lam k * ⟪v k, x⟫ ^ 2 ≤ ∑ k ∈ F, lam j * ⟪v k, x⟫ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rcases lt_or_ge k j with hk | hk
        · rw [hx k hk]
          simp
        · exact mul_le_mul_of_nonneg_right (h.antitone hk) (sq_nonneg _)
    _ = lam j * ∑ k ∈ F, ⟪v k, x⟫ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ lam j * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (h.sum_inner_sq_le F x) (h.nonneg j)



theorem le_iff (h : IsOrderedSpectrum T v lam) (j : ℕ) {c : ℝ} (hc : 0 < c) :
    c ≤ lam j ↔ ∃ W : Submodule ℝ H, finrank ℝ W = j + 1 ∧ ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  constructor
  · intro hj
    have hpos (k : Fin (j + 1)) : 0 < lam k :=
      hc.trans_le (hj.trans (h.antitone (Nat.lt_succ_iff.1 k.2)))
    have hon : Orthonormal ℝ fun k : Fin (j + 1) => v k :=
      h.orthonormal.comp (fun k : Fin (j + 1) => (⟨k, hpos k⟩ : {j // 0 < lam j}))
        fun a b hab => Fin.ext (Subtype.ext_iff.1 hab)
    refine ⟨Submodule.span ℝ (Set.range fun k : Fin (j + 1) => v k), ?_, fun x hx => ?_⟩
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
    · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
      set x := ∑ k : Fin (j + 1), a k • v k with hxdef
      have h1 (k : Fin (j + 1)) : ⟪v k, x⟫ = a k := hon.inner_right_fintype a k
      have h2 : ‖x‖ ^ 2 = ∑ k : Fin (j + 1), ⟪v k, x⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rewrite 1 [hxdef]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_left, h1, sq]
      calc c * ‖x‖ ^ 2 = ∑ k : Fin (j + 1), c * ⟪v k, x⟫ ^ 2 := by rw [h2, Finset.mul_sum]
        _ ≤ ∑ k : Fin (j + 1), lam k * ⟪v k, x⟫ ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
              (hj.trans (h.antitone (Nat.lt_succ_iff.1 k.2))) (sq_nonneg _)
        _ = ∑ k ∈ Finset.range (j + 1), lam k * ⟪v k, x⟫ ^ 2 :=
            Fin.sum_univ_eq_sum_range (fun k => lam k * ⟪v k, x⟫ ^ 2) (j + 1)
        _ ≤ ⟪T x, x⟫ := sum_le_hasSum _ (fun k _ => mul_nonneg (h.nonneg k) (sq_nonneg _))
            (h.hasSum_inner x)
  · rintro ⟨W, hW, h1⟩
    have hfin : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
    let f : W →ₗ[ℝ] (Fin j → ℝ) := LinearMap.pi fun k =>
      ((innerSL ℝ (v k)).comp W.subtypeL : W →ₗ[ℝ] ℝ)
    have h2 : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [finrank_fin_fun, hW]
      exact Nat.lt_succ_self j)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    have h3 (k : ℕ) (hk : k < j) : ⟪v k, (x : H)⟫ = 0 :=
      congrFun (LinearMap.mem_ker.1 hx) ⟨k, hk⟩
    have h4 : 0 < ‖(x : H)‖ ^ 2 := by
      have h5 : (x : H) ≠ 0 := fun h6 => hx0 (Subtype.ext h6)
      positivity
    exact le_of_mul_le_mul_right ((h1 x x.2).trans (h.inner_le_of_orthogonal j h3)) h4



theorem mono (hS : IsOrderedSpectrum S u g) (hT : IsOrderedSpectrum T v lam)
    (h : ∀ x, ⟪S x, x⟫ ≤ ⟪T x, x⟫) (j : ℕ) : g j ≤ lam j := by
  rcases (hS.nonneg j).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hT.nonneg j
  · obtain ⟨W, hW, h1⟩ := (hS.le_iff j h0).1 le_rfl
    exact (hT.le_iff j h0).2 ⟨W, hW, fun x hx => (h1 x hx).trans (h x)⟩

end IsOrderedSpectrum

end Spectrum

end CovarianceLoss.CellStreams
