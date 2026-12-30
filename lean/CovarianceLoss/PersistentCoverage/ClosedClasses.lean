import CovarianceLoss.PersistentCoverage.ContrastSpace
import CovarianceLoss.PersistentCoverage.IrreducibleKernel














namespace CovarianceLoss.PersistentCoverage

open Finset Matrix CovarianceLoss.CovarianceOrder

section Classes

variable {n : Type*} {K : Matrix n n ℝ}

 
def Reaches (K : Matrix n n ℝ) : n → n → Prop :=
  Relation.ReflTransGen fun i j => 0 < K i j

 
def communicates (K : Matrix n n ℝ) : Setoid n where
  r i j := Reaches K i j ∧ Reaches K j i
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

 
theorem eq_of_reaches {α : Type*} {f : n → α} (h : ∀ i j, 0 < K i j → f i = f j) {i j : n}
    (hij : Reaches K i j) : f i = f j := by
  induction hij with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

variable [Fintype n] {p : n → ℝ}



theorem eq_zero_of_closed (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) {C : Finset n}
    (hC : ∀ i ∈ C, ∀ j ∉ C, K i j = 0) {i j : n} (hi : i ∉ C) (hj : j ∈ C) : K i j = 0 := by
  classical
  have h1 : ∑ j ∈ C, p j = ∑ i, p i * ∑ j ∈ C, K i j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h2 := congrFun hstat j
    simp only [mulVec, dotProduct, transpose_apply] at h2
    rw [← h2]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have h2 (i : n) (hi : i ∈ C) : ∑ j ∈ C, K i j = 1 := by
    rw [← hrow i]
    exact sum_subset (subset_univ C) fun j _ hj => hC i hi j hj
  have h3 : ∑ i ∈ Cᶜ, p i * ∑ j ∈ C, K i j = 0 := by
    have h4 : ∑ i ∈ C, p i * ∑ j ∈ C, K i j = ∑ i ∈ C, p i :=
      sum_congr rfl fun i hi => by rw [h2 i hi, mul_one]
    rw [← sum_add_sum_compl C, h4] at h1
    linarith
  have h4 := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hp i).le (sum_nonneg fun j _ => hK i j)).1 h3 i (mem_compl.2 hi)
  have h5 := (mul_eq_zero.1 h4).resolve_left (hp i).ne'
  exact (sum_eq_zero_iff_of_nonneg fun j _ => hK i j).1 h5 j hj



theorem Reaches.symm_of_stationary (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) {i j : n} (h : Reaches K i j) :
    Reaches K j i := by
  classical
  by_contra hij
  set C : Finset n := univ.filter fun k => Reaches K j k with hCdef
  have hC : ∀ k ∈ C, ∀ l ∉ C, K k l = 0 := by
    intro k hk l hl
    by_contra h0
    refine hl (mem_filter.2 ⟨mem_univ l, ?_⟩)
    exact Relation.ReflTransGen.tail (mem_filter.1 hk).2 (lt_of_le_of_ne (hK k l) (Ne.symm h0))
  have h1 (k : n) (hk : Reaches K i k) : k ∉ C := by
    induction hk with
    | refl => exact fun h0 => hij (mem_filter.1 h0).2
    | tail _ hbc ih => exact fun hc => hbc.ne' (eq_zero_of_closed hp hK hrow hstat hC ih hc)
  exact h1 j h (mem_filter.2 ⟨mem_univ j, .refl⟩)

 
theorem communicates_iff (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) {i j : n} :
    (communicates K) i j ↔ Reaches K i j :=
  ⟨fun h => h.1, fun h => ⟨h, h.symm_of_stationary hp hK hrow hstat⟩⟩



theorem mulVec_eq_self_iff_of_stationary (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) (f : n → ℝ) :
    K *ᵥ f = f ↔ ∀ i j, 0 < K i j → f i = f j := by
  constructor
  · intro h i j hij
    have hKf (i : n) : ∑ j, K i j * f j = f i := by
      have h1 := congrFun h i
      simpa only [mulVec, dotProduct] using h1
    have hpK (j : n) : ∑ i, p i * K i j = p j := by
      have h1 := congrFun hstat j
      simp only [mulVec, dotProduct, transpose_apply] at h1
      rw [← h1]
      exact sum_congr rfl fun i _ => mul_comm _ _
    have h1 : ∑ i, ∑ j, p i * K i j * (f i - f j) ^ 2 = 0 := by
      have h2 (i : n) : ∑ j, p i * K i j * (f i - f j) ^ 2 =
          ∑ j, p i * K i j * f j ^ 2 - p i * f i ^ 2 := by
        have h3 (j : n) : p i * K i j * (f i - f j) ^ 2 = p i * K i j * f j ^ 2 +
            p i * f i ^ 2 * K i j - 2 * p i * f i * (K i j * f j) := by ring
        simp only [h3]
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hrow, hKf]
        ring
      simp only [h2]
      rw [sum_sub_distrib, sum_comm]
      simp only [← sum_mul, hpK, sub_self]
    have hterm (i j : n) : 0 ≤ p i * K i j * (f i - f j) ^ 2 :=
      mul_nonneg (mul_nonneg (hp i).le (hK i j)) (sq_nonneg _)
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hterm i j).1 h1 i
      (mem_univ i)
    have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1 h2 j (mem_univ j)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_pos (hp i) hij).ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  · intro h
    funext i
    simp only [mulVec, dotProduct]
    have h1 (j : n) : K i j * f j = K i j * f i := by
      rcases (hK i j).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul, zero_mul]
      · rw [h i j h2]
    rw [sum_congr rfl fun j _ => h1 j, ← sum_mul, hrow, one_mul]

 
noncomputable def fixedEquiv [DecidableEq n] (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) :
    (Quotient (communicates K) → ℝ) ≃ₗ[ℝ] LinearMap.ker (K - 1).mulVecLin where
  toFun g := ⟨fun i => g (Quotient.mk _ i), by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero,
      mulVec_eq_self_iff_of_stationary hp hK hrow hstat]
    intro i j hij
    exact congrArg g (Quotient.sound
      ((communicates_iff hp hK hrow hstat).2 (Relation.ReflTransGen.single hij)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Quotient.lift f.1 fun i j hij => by
    have h1 := f.2
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero,
      mulVec_eq_self_iff_of_stationary hp hK hrow hstat] at h1
    exact eq_of_reaches h1 hij.1
  left_inv g := by
    funext c
    induction c using Quotient.inductionOn with
    | h i => rfl
  right_inv f := rfl

 
theorem finrank_fixed [DecidableEq n] (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) :
    Module.finrank ℝ (LinearMap.ker (K - 1).mulVecLin) = Nat.card (Quotient (communicates K)) := by
  have _ : Fintype (Quotient (communicates K)) := Fintype.ofFinite _
  rw [← (fixedEquiv hp hK hrow hstat).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

 
theorem card_classes_of_irreducible [DecidableEq n] [Nonempty n] (hK : ∀ i j, 0 ≤ K i j)
    (hirr : K.IsIrreducible) : Nat.card (Quotient (communicates K)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c c' => ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary n)⟩⟩
  induction c using Quotient.inductionOn with
  | h i =>
    induction c' using Quotient.inductionOn with
    | h j =>
      have h1 := (isIrreducible_iff_transGen hK).1 hirr
      exact Quotient.sound ⟨(h1 i j).to_reflTransGen, (h1 j i).to_reflTransGen⟩

end Classes

section Rank

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
  {p : n → ℝ} {K : Matrix n n ℝ} {U : Matrix n m ℝ} {V : Matrix m m ℝ}

 
theorem card_tangent_add_one (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n) :
    Fintype.card m + 1 = Fintype.card n := by
  have h1 : (Fintype.card m : ℝ) = (Fintype.card n : ℝ) - 1 := by
    have h2 : trace (Uᵀ * U) = trace (U * Uᵀ) := trace_mul_comm _ _
    rw [hU, hP, trace_one, simplexProjector, trace_sub, trace_one, trace_smul, trace_vecMulVec] at h2
    have h3 : simplexOnes n ⬝ᵥ simplexOnes n = (Fintype.card n : ℝ) := by
      simp [simplexOnes, dotProduct]
    have h4 : (Fintype.card n : ℝ) ≠ 0 := by positivity
    rw [h2, h3, smul_eq_mul, inv_mul_cancel₀ h4]
  have h2 : ((Fintype.card m + 1 : ℕ) : ℝ) = (Fintype.card n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

 
theorem finrank_fixed_tangent (hpsum : ∑ i, p i = 1) (hrow : ∀ i, ∑ j, K i j = 1)
    (hstat : Kᵀ *ᵥ p = p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n) :
    Module.finrank ℝ (LinearMap.ker ((tangentGain K U)ᵀ - 1).mulVecLin) + 1 =
      Module.finrank ℝ (LinearMap.ker (K - 1).mulVecLin) := by
  have hmem (f : n → ℝ) : f ∈ LinearMap.ker (K - 1).mulVecLin ↔ K *ᵥ f = f := by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  have hmem' (u : m → ℝ) : u ∈ LinearMap.ker ((tangentGain K U)ᵀ - 1).mulVecLin ↔
      (tangentGain K U)ᵀ *ᵥ u = u := by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  let T : LinearMap.ker (K - 1).mulVecLin →ₗ[ℝ]
      LinearMap.ker ((tangentGain K U)ᵀ - 1).mulVecLin :=
    LinearMap.restrict Uᵀ.mulVecLin fun f hf => (hmem' _).2
      ((transpose_tangentGain_fixed_iff hrow hpsum hstat hU hP f).2 ((hmem f).1 hf))
  have hT (f : LinearMap.ker (K - 1).mulVecLin) : (T f : m → ℝ) = Uᵀ *ᵥ (f : n → ℝ) := rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have hsurj : LinearMap.range T = ⊤ := by
    refine LinearMap.range_eq_top.2 fun u => ?_
    have h2 : Uᵀ *ᵥ (U *ᵥ (u : m → ℝ)) = u := by rw [mulVec_mulVec, hU, one_mulVec]
    refine ⟨⟨U *ᵥ (u : m → ℝ), (hmem _).2 ?_⟩, Subtype.ext h2⟩
    rw [← transpose_tangentGain_fixed_iff hrow hpsum hstat hU hP, h2]
    exact (hmem' _).1 u.2
  have hone : simplexOnes n ∈ LinearMap.ker (K - 1).mulVecLin := by
    rw [hmem]
    funext i
    simp [mulVec, dotProduct, simplexOnes, hrow i]
  have hker : LinearMap.ker T = Submodule.span ℝ {⟨simplexOnes n, hone⟩} := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hf
      have h2 := (transpose_mulVec_eq_zero_iff hU hP (f : n → ℝ)).1 (congrArg Subtype.val hf)
      refine ⟨(f : n → ℝ) (Classical.arbitrary n), Subtype.ext (funext fun i => ?_)⟩
      simp [simplexOnes, h2 i (Classical.arbitrary n)]
    · rintro ⟨r, rfl⟩
      refine Subtype.ext ?_
      rw [hT]
      change Uᵀ *ᵥ (r • simplexOnes n) = 0
      rw [mulVec_smul, tangent_transpose_mul_ones hU hP, smul_zero]
  have hne : (⟨simplexOnes n, hone⟩ : LinearMap.ker (K - 1).mulVecLin) ≠ 0 := by
    intro h2
    have h3 := congrFun (congrArg Subtype.val h2) (Classical.arbitrary n)
    simp [simplexOnes] at h3
  rw [hsurj, finrank_top, hker, finrank_span_singleton hne] at h1
  exact h1

variable [Nonempty m]



theorem rank_excess (hp : ∀ i, 0 < p i) (hpsum : ∑ i, p i = 1) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector n)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentContinuationCovariance p K U) :
    (V - tangentContinuationCovariance p K U).rank + Nat.card (Quotient (communicates K)) =
        Fintype.card n ∧
      (V - tangentCovariance p U).rank + Nat.card (Quotient (communicates K)) =
        Fintype.card n := by
  have hS := tangentCovariance_posDef hp hpsum hU (tangent_transpose_mul_ones hU hP)
  obtain ⟨-, hSG, -⟩ :=
    sampling_resampling_covariance_order_simplex hp hpsum hK hrow hstat hU hP hA hV
  obtain ⟨h1, h2⟩ := ker_total_eq hA hS hV hSG
  have h3 := finrank_fixed_tangent hpsum hrow hstat hU hP
  rw [finrank_fixed hp hK hrow hstat] at h3
  have h4 := card_tangent_add_one hU hP
  have h5 (M : Matrix m m ℝ)
      (hM : LinearMap.ker M.mulVecLin = LinearMap.ker ((tangentGain K U)ᵀ - 1).mulVecLin) :
      M.rank + Nat.card (Quotient (communicates K)) = Fintype.card n := by
    have h6 := M.mulVecLin.finrank_range_add_finrank_ker
    rw [hM, Module.finrank_fintype_fun_eq_card, finrank_range_mulVecLin] at h6
    omega
  exact ⟨h5 _ (h1.trans h2), h5 _ h2⟩

 
theorem posDef_total_of_irreducible (hp : ∀ i, 0 < p i) (hpsum : ∑ i, p i = 1)
    (hK : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector n)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentContinuationCovariance p K U) (hirr : K.IsIrreducible) :
    (V - tangentContinuationCovariance p K U).PosDef := by
  have hS := tangentCovariance_posDef hp hpsum hU (tangent_transpose_mul_ones hU hP)
  obtain ⟨hVS, hSG, -⟩ :=
    sampling_resampling_covariance_order_simplex hp hpsum hK hrow hstat hU hP hA hV
  have h1 : (V - tangentContinuationCovariance p K U).PosSemidef := by
    have h2 := hVS.add hSG
    rwa [sub_add_sub_cancel] at h2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos h1.isHermitian fun u hu =>
    lt_of_le_of_ne (h1.dotProduct_mulVec_nonneg u) fun h0 => hu ?_
  have h2 := (mulVec_total_eq_zero_iff hA hS hV hSG).1 (h1.dotProduct_mulVec_zero_iff.1 h0.symm)
  have h3 : Uᵀ *ᵥ (U *ᵥ u) = u := by rw [mulVec_mulVec, hU, one_mulVec]
  rw [← h3, transpose_tangentGain_fixed_iff hrow hpsum hstat hU hP,
    mulVec_eq_self_iff (mem_rowStochastic_iff_sum.2 ⟨hK, hrow⟩) hirr] at h2
  rw [← h3, (transpose_mulVec_eq_zero_iff hU hP _).2 h2]

omit [DecidableEq n] [Nonempty n] in


theorem exists_fixed_nonconstant (hp : ∀ i, 0 < p i) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p)
    (hc : 1 < Nat.card (Quotient (communicates K))) :
    ∃ f : n → ℝ, K *ᵥ f = f ∧ ∃ i j, f i ≠ f j := by
  classical
  have _ : Finite (Quotient (communicates K)) := inferInstance
  obtain ⟨c, c', hcc⟩ := Finite.one_lt_card_iff_nontrivial.1 hc
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c'
  refine ⟨fun k => if (communicates K) i k then 1 else 0, ?_, i, j, ?_⟩
  · rw [mulVec_eq_self_iff_of_stationary hp hK hrow hstat]
    intro k l hkl
    have h1 : (communicates K) k l :=
      (communicates_iff hp hK hrow hstat).2 (Relation.ReflTransGen.single hkl)
    have h2 : (communicates K) i k ↔ (communicates K) i l :=
      ⟨fun h => (communicates K).trans h h1, fun h => (communicates K).trans h ((communicates K).symm h1)⟩
    simp only [h2]
  · have h1 : ¬ (communicates K) i j := fun h => hcc (Quotient.sound h)
    simp [h1]

end Rank

end CovarianceLoss.PersistentCoverage
