import Mathlib.Analysis.InnerProductSpace.Trace
import CovarianceLoss.PersistentCoverage.TangentCoverage




















namespace CovarianceLoss.PersistentCoverage

section CourantFischer

open Module
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] {S T : H →ₗ[𝕜] H} {n : ℕ}

 
theorem re_inner_eq_sum_eigenvalues (hT : T.IsSymmetric) (hn : finrank 𝕜 H = n) (x : H) :
    RCLike.re ⟪T x, x⟫_𝕜 =
      ∑ i, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hn, RCLike.inner_apply, (starRingEnd 𝕜).map_mul,
    RCLike.conj_ofReal, mul_left_comm, RCLike.mul_conj, RCLike.re_ofReal_mul]
  norm_cast

omit [FiniteDimensional 𝕜 H] in
theorem norm_sq_eq_sum_repr (b : OrthonormalBasis (Fin n) 𝕜 H) (x : H) :
    ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]



theorem exists_repr_eq_zero_of_lt (b : OrthonormalBasis (Fin n) 𝕜 H) (j : Fin n)
    (W : Submodule 𝕜 H) (hW : (j : ℕ) < finrank 𝕜 W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i < j, b.repr x i = 0 := by
  let f : W →ₗ[𝕜] (Fin j → 𝕜) :=
    { toFun := fun x i => b.repr (x : H) (Fin.castLE j.is_lt.le i)
      map_add' := fun x y => by
        ext i
        simp
      map_smul' := fun c x => by
        ext i
        simp }
  have h : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hW)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x, x.2, by simpa using hx0, fun i hi => congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩⟩

omit [FiniteDimensional 𝕜 H] in
 
theorem exists_finrank_eq_repr_eq_zero (b : OrthonormalBasis (Fin n) 𝕜 H) (j : Fin n) :
    ∃ W : Submodule 𝕜 H, finrank 𝕜 W = j + 1 ∧ ∀ x ∈ W, ∀ i, j < i → b.repr x i = 0 := by
  let v : Fin (j + 1) → H := fun i => b (Fin.castLE (Nat.succ_le_of_lt j.is_lt) i)
  have hv : LinearIndependent 𝕜 v :=
    b.orthonormal.linearIndependent.comp _ (Fin.castLE_injective _)
  refine ⟨Submodule.span 𝕜 (Set.range v), by rw [finrank_span_eq_card hv, Fintype.card_fin],
    fun x hx i hi => ?_⟩
  have h : Submodule.span 𝕜 (Set.range v) ≤ LinearMap.ker (b.toBasis.coord i) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h1 : (Fin.castLE (Nat.succ_le_of_lt j.is_lt) k) ≠ i := by
      intro h2
      have h3 := k.is_lt
      rw [← h2, Fin.lt_def, Fin.val_castLE] at hi
      omega
    simp [v, h1.symm]
  simpa using h hx




theorem isGreatest_eigenvalues (hT : T.IsSymmetric) (hn : finrank 𝕜 H = n) (j : Fin n) :
    IsGreatest {c : ℝ | ∃ W : Submodule 𝕜 H, finrank 𝕜 W = j + 1 ∧
      ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜} (hT.eigenvalues hn j) := by
  constructor
  · obtain ⟨W, hW, h⟩ := exists_finrank_eq_repr_eq_zero (hT.eigenvectorBasis hn) j
    refine ⟨W, hW, fun x hx => ?_⟩
    rw [re_inner_eq_sum_eigenvalues hT hn, norm_sq_eq_sum_repr (hT.eigenvectorBasis hn),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt i j with hi | hi
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hi) (sq_nonneg _)
    · simp [h x hx i hi]
  · rintro c ⟨W, hW, h⟩
    obtain ⟨x, hx, hx0, hx1⟩ := exists_repr_eq_zero_of_lt (hT.eigenvectorBasis hn) j W (by omega)
    refine le_of_mul_le_mul_right ((h x hx).trans ?_) (by positivity : 0 < ‖x‖ ^ 2)
    rw [re_inner_eq_sum_eigenvalues hT hn, norm_sq_eq_sum_repr (hT.eigenvectorBasis hn),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge i j with hi | hi
    · simp [hx1 i hi]
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hi) (sq_nonneg _)

 
theorem eigenvalues_mono (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : finrank 𝕜 H = n)
    (h : ∀ x, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜) (j : Fin n) :
    hS.eigenvalues hn j ≤ hT.eigenvalues hn j := by
  obtain ⟨W, hW, h1⟩ := (isGreatest_eigenvalues hS hn j).1
  exact (isGreatest_eigenvalues hT hn j).2 ⟨W, hW, fun x hx => (h1 x hx).trans (h x)⟩



theorem sum_eigenvalues_sub_pos (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : finrank 𝕜 H = n)
    (h : ∀ x, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜) (hne : S ≠ T) :
    ∑ j, (hT.eigenvalues hn j - hS.eigenvalues hn j) = RCLike.re ((T - S).trace 𝕜 H) ∧
      0 < ∑ j, (hT.eigenvalues hn j - hS.eigenvalues hn j) := by
  have h1 : ∑ j, (hT.eigenvalues hn j - hS.eigenvalues hn j) =
      RCLike.re ((T - S).trace 𝕜 H) := by
    rw [Finset.sum_sub_distrib, map_sub, map_sub, hT.re_trace_eq_sum_eigenvalues hn,
      hS.re_trace_eq_sum_eigenvalues hn]
  refine ⟨h1, ?_⟩
  have hD : (T - S).IsSymmetric := hT.sub hS
  rw [h1, hD.re_trace_eq_sum_eigenvalues hn]
  have h2 (x : H) : 0 ≤ RCLike.re ⟪(T - S) x, x⟫_𝕜 := by
    rw [LinearMap.sub_apply, inner_sub_left, map_sub]
    linarith [h x]
  have h3 (j : Fin n) : 0 ≤ hD.eigenvalues hn j := by
    have h4 := re_inner_eq_sum_eigenvalues hD hn (hD.eigenvectorBasis hn j)
    have h5 := h2 (hD.eigenvectorBasis hn j)
    rw [h4] at h5
    simpa [OrthonormalBasis.repr_self, Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using h5
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => h3 j) fun h4 => hne ?_
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h3 j).1 h4.symm
  refine (sub_eq_zero.1 ?_).symm
  refine (hD.eigenvectorBasis hn).toBasis.ext fun j => ?_
  rw [OrthonormalBasis.coe_toBasis, hD.apply_eigenvectorBasis hn, h5 j (Finset.mem_univ j)]
  simp

end CourantFischer

section Event

open MeasureTheory ProbabilityTheory

variable {m : Type*} [Fintype m] [DecidableEq m] {g v : m → ℝ} {j₀ : m} {b c : ℝ}

 
noncomputable def eventGap (a b c : ℝ) : ℝ := (a - b) / (2 * a) * c




def printedEvent (v : m → ℝ) (j₀ : m) (b c : ℝ) : Set (m → ℝ) :=
  {z | ∑ j ∈ Finset.univ.erase j₀, v j * z j ^ 2 < eventGap (v j₀) b c ∧ c / v j₀ < z j₀ ^ 2 ∧
    b * z j₀ ^ 2 < c - eventGap (v j₀) b c}

theorem isOpen_printedEvent (v : m → ℝ) (j₀ : m) (b c : ℝ) : IsOpen (printedEvent v j₀ b c) := by
  have h1 : IsOpen {z : m → ℝ | ∑ j ∈ Finset.univ.erase j₀, v j * z j ^ 2 <
      eventGap (v j₀) b c} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {z : m → ℝ | c / v j₀ < z j₀ ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {z : m → ℝ | b * z j₀ ^ 2 < c - eventGap (v j₀) b c} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

theorem printedEvent_nonempty (hb : 0 ≤ b) (hbv : b < v j₀) (hc : 0 < c) :
    (printedEvent v j₀ b c).Nonempty := by
  have ha : 0 < v j₀ := hb.trans_lt hbv
  have hs : 0 ≤ 2 * c / (v j₀ + b) := by positivity
  refine ⟨Pi.single j₀ √(2 * c / (v j₀ + b)), ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.univ.erase j₀,
        v j * (Pi.single j₀ √(2 * c / (v j₀ + b)) : m → ℝ) j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [h1, eventGap]
    have h2 := sub_pos.2 hbv
    positivity
  · rw [Pi.single_eq_same, Real.sq_sqrt hs, div_lt_div_iff₀ ha (by positivity)]
    nlinarith
  · rw [Pi.single_eq_same, Real.sq_sqrt hs, eventGap]
    have h1 : c - (v j₀ - b) / (2 * v j₀) * c = (v j₀ + b) * c / (2 * v j₀) := by
      field_simp
      ring
    rw [h1, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (mul_pos (sub_pos.2 hbv) (sub_pos.2 hbv))]

 
theorem printedEvent_pos (hb : 0 ≤ b) (hbv : b < v j₀) (hc : 0 < c) :
    0 < (Measure.pi fun _ : m => gaussianReal 0 1).real (printedEvent v j₀ b c) := by
  have _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact ENNReal.toReal_pos ((isOpen_printedEvent v j₀ b c).measure_ne_zero _
    (printedEvent_nonempty hb hbv hc)) (measure_ne_top _ _)

 
theorem lt_of_mem_printedEvent (hg : ∀ j, 0 ≤ g j) (h : ∀ j, g j ≤ v j) (hj : g j₀ < v j₀)
    {z : m → ℝ} (hz : z ∈ printedEvent v j₀ (g j₀) c) :
    ∑ j, g j * z j ^ 2 < c ∧ c < ∑ j, v j * z j ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ (fun j => v j * z j ^ 2) (Finset.mem_univ j₀)]
  have h4 : ∑ j ∈ Finset.univ.erase j₀, g j * z j ^ 2 ≤ ∑ j ∈ Finset.univ.erase j₀, v j * z j ^ 2 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)
  have h5 : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, v j * z j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg ((hg j).trans (h j)) (sq_nonneg _)
  rw [div_lt_iff₀ ((hg j₀).trans_lt hj)] at h2
  constructor
  · linarith
  · linarith

omit [DecidableEq m] in
 
theorem weightedChiSq_Iic_anti (h : ∀ j, g j ≤ v j) (c : ℝ) :
    (weightedChiSq v).real (Set.Iic c) ≤ (weightedChiSq g).real (Set.Iic c) := by
  rw [weightedChiSq_real_Iic, weightedChiSq_real_Iic]
  exact measureReal_mono fun z hz =>
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)).trans hz

 
theorem weightedChiSq_Iic_lt (hg : ∀ j, 0 ≤ g j) (h : ∀ j, g j ≤ v j) (hj : g j₀ < v j₀)
    (hc : 0 < c) :
    (weightedChiSq v).real (Set.Iic c) < (weightedChiSq g).real (Set.Iic c) := by
  rw [weightedChiSq_real_Iic, weightedChiSq_real_Iic]
  set μ := Measure.pi fun _ : m => gaussianReal 0 1
  have hdisj : Disjoint {z : m → ℝ | ∑ j, v j * z j ^ 2 ≤ c} (printedEvent v j₀ (g j₀) c) :=
    Set.disjoint_left.2 fun z hz hz' => absurd (lt_of_mem_printedEvent hg h hj hz').2 (not_lt.2 hz)
  calc μ.real {z | ∑ j, v j * z j ^ 2 ≤ c}
      < μ.real {z | ∑ j, v j * z j ^ 2 ≤ c} + μ.real (printedEvent v j₀ (g j₀) c) :=
        lt_add_of_pos_right _ (printedEvent_pos (hg j₀) hj hc)
    _ = μ.real ({z | ∑ j, v j * z j ^ 2 ≤ c} ∪ printedEvent v j₀ (g j₀) c) :=
        (measureReal_union hdisj (isOpen_printedEvent v j₀ (g j₀) c).measurableSet).symm
    _ ≤ μ.real {z | ∑ j, g j * z j ^ 2 ≤ c} := by
        refine measureReal_mono (Set.union_subset (fun z hz => ?_) fun z hz => ?_)
        · exact (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)).trans hz
        · exact (lt_of_mem_printedEvent hg h hj hz).1.le

end Event

section Ball

open MeasureTheory ProbabilityTheory Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.Interior
open scoped RealInnerProductSpace InnerProduct

universe u

variable {E : Type u} [Fintype E]

 
theorem tangentEigenvalues_mono [Nonempty E] {C D : tangentSpace E →L[ℝ] tangentSpace E}
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric)
    (hD : (D : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) (h : C ≤ D)
    (j : Fin (Fintype.card E - 1)) : tangentEigenvalues hC j ≤ tangentEigenvalues hD j := by
  refine eigenvalues_mono hC hD finrank_tangentSpace (fun x => ?_) j
  have h1 := (ContinuousLinearMap.le_def.1 h).inner_nonneg_left x
  rw [_root_.sub_apply, inner_sub_left] at h1
  exact sub_nonneg.1 h1

 
theorem exists_tangentEigenvalues_lt [Nonempty E] {C D : tangentSpace E →L[ℝ] tangentSpace E}
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric)
    (hD : (D : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) (h : C ≤ D) (hne : C ≠ D) :
    0 < ∑ j, (tangentEigenvalues hD j - tangentEigenvalues hC j) ∧
      ∃ j, tangentEigenvalues hC j < tangentEigenvalues hD j := by
  have h1 := (sum_eigenvalues_sub_pos hC hD finrank_tangentSpace (fun x => by
    have h2 := (ContinuousLinearMap.le_def.1 h).inner_nonneg_left x
    rw [_root_.sub_apply, inner_sub_left] at h2
    exact sub_nonneg.1 h2) fun h2 => hne (ContinuousLinearMap.coe_injective h2)).2
  refine ⟨h1, ?_⟩
  by_contra! h2
  exact absurd h1 (not_lt.2 (Finset.sum_nonpos fun j _ => sub_nonpos.2 (h2 j)))

variable [DecidableEq E] [Nontrivial E] (S : PersistentSmoother E) {p : openSimplex E}
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  {V : tangentSpace E →L[ℝ] tangentSpace E}
  (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
    continuationOp S p)

include hA in
 
theorem ballQuantile_spec {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ballQuantile S p α ∧
      (weightedChiSq (tangentEigenvalues (isPositive_continuationOp S p).isSymmetric)).real
        (Set.Iic (ballQuantile S p α)) = 1 - α := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hG : (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U).PosDef := by
    rw [← isPosDef_coordOp_iff hU hP, coordOp_continuation]
    exact isPosDef_continuationOp S p hA
  have h0 := multivariateGaussian_ne_dirac_of_posDef hG
  rw [ballQuantile, ← weightedChiSq_tangentEigenvalues hU hP hG.isHermitian
    (coordOp_continuation S p hU hP)]
  constructor
  · rw [lawQuantile_weightedChiSq hG.posSemidef hα]
    exact pow_pos (normQuantile_pos integral_id_multivariateGaussian h0 hα) 2
  · rw [← normCDF_normQuantile_eq_weightedChiSq hG hG.posSemidef hG.isHermitian hG.isHermitian hα,
      normCDF_normQuantile integral_id_multivariateGaussian h0 hα]

include hA hV





theorem ball_comparison {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hVs : (V : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) :
    (∀ j, 0 < tangentEigenvalues (isPositive_continuationOp S p).isSymmetric j ∧
      tangentEigenvalues (isPositive_continuationOp S p).isSymmetric j ≤ tangentEigenvalues hVs j) ∧
    (weightedChiSq (tangentEigenvalues hVs)).real (Set.Iic (ballQuantile S p α)) ≤ 1 - α ∧
    (S.kernel p ≠ 1 →
      0 < ∑ j, (tangentEigenvalues hVs j -
        tangentEigenvalues (isPositive_continuationOp S p).isSymmetric j) ∧
      ∃ j₀, tangentEigenvalues (isPositive_continuationOp S p).isSymmetric j₀ <
          tangentEigenvalues hVs j₀ ∧
        0 < (Measure.pi fun _ => gaussianReal 0 1).real (printedEvent (tangentEigenvalues hVs) j₀
          (tangentEigenvalues (isPositive_continuationOp S p).isSymmetric j₀) (ballQuantile S p α)) ∧
        (weightedChiSq (tangentEigenvalues hVs)).real (Set.Iic (ballQuantile S p α)) < 1 - α) := by
  obtain ⟨h1, h2, h3, -⟩ := covariance_order_tangent S p hA hV
  obtain ⟨hq, hF⟩ := ballQuantile_spec S hA hα
  set hΓ := (isPositive_continuationOp S p).isSymmetric
  have hpos (j) : 0 < tangentEigenvalues hΓ j := by
    have h4 : 0 < RCLike.re ⟪(continuationOp S p : tangentSpace E →ₗ[ℝ] tangentSpace E)
        (hΓ.eigenvectorBasis finrank_tangentSpace j), hΓ.eigenvectorBasis finrank_tangentSpace j⟫ := by
      rw [real_inner_comm]
      exact inner_continuationOp_pos S p hA
        ((hΓ.eigenvectorBasis finrank_tangentSpace).orthonormal.ne_zero j)
    rw [hΓ.apply_eigenvectorBasis finrank_tangentSpace, inner_smul_left,
      real_inner_self_eq_norm_sq, (hΓ.eigenvectorBasis finrank_tangentSpace).orthonormal.1 j] at h4
    simpa [tangentEigenvalues] using h4
  have hle (j) := tangentEigenvalues_mono hΓ hVs (h1.trans h2) j
  refine ⟨fun j => ⟨hpos j, hle j⟩, hF ▸ weightedChiSq_Iic_anti hle _, fun hK => ?_⟩
  obtain ⟨h4, j₀, hj⟩ := exists_tangentEigenvalues_lt hΓ hVs (h1.trans h2)
    fun h => hK (h3.1 h.symm)
  exact ⟨h4, j₀, hj, printedEvent_pos (hpos j₀).le hj hq,
    hF ▸ weightedChiSq_Iic_lt (fun j => (hpos j).le) hle hj hq⟩





theorem ellipsoid_comparison {R : tangentSpace E →L[ℝ] tangentSpace E} (hR : R.IsPositive)
    (hRG : R * R * continuationOp S p = 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hs : ((R * V * R : tangentSpace E →L[ℝ] tangentSpace E) :
      tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) :
    (∀ j, 1 ≤ tangentEigenvalues hs j) ∧
    ((∀ j, tangentEigenvalues hs j = 1) ↔ V = continuationOp S p) ∧
    (V = continuationOp S p ↔ S.kernel p = 1) ∧
    0 < chiSqQuantile E α ∧
    (weightedChiSq (tangentEigenvalues hs)).real (Set.Iic (chiSqQuantile E α)) ≤ 1 - α ∧
    (S.kernel p ≠ 1 → ∃ j₀, 1 < tangentEigenvalues hs j₀ ∧
      (∀ t, √(chiSqQuantile E α / tangentEigenvalues hs j₀) < t → t < √(chiSqQuantile E α) →
        Pi.single j₀ t ∈ {z : Fin (Fintype.card E - 1) → ℝ | ∑ i, 1 * z i ^ 2 < chiSqQuantile E α ∧
          chiSqQuantile E α < ∑ i, tangentEigenvalues hs i * z i ^ 2}) ∧
      (weightedChiSq (tangentEigenvalues hs)).real (Set.Iic (chiSqQuantile E α)) < 1 - α) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  obtain ⟨h1, h2, h3, -⟩ := covariance_order_tangent S p hA hV
  have hinv : R * continuationOp S p * R = 1 := by
    obtain ⟨r, rfl⟩ := exists_coordOp hU hP R
    have h4 := hRG
    rw [← coordOp_continuation S p hU hP, ← map_mul, ← map_mul, ← map_one (coordOp hU hP)] at h4
    replace h4 := (coordOp hU hP).injective h4
    rw [Matrix.mul_assoc, mul_eq_one_comm] at h4
    rw [← coordOp_continuation S p hU hP, ← map_mul, ← map_mul, h4, map_one]
  have hinv' : R * (R * continuationOp S p) = 1 := by rw [← mul_assoc, hRG]
  have hsym := hR.isSymmetric
  have hform (W : tangentSpace E →L[ℝ] tangentSpace E) (x : tangentSpace E) :
      ⟪(R * W * R) x, x⟫ = ⟪W (R x), R x⟫ := hsym (W (R x)) x
  have hone (x : tangentSpace E) : ‖x‖ ^ 2 ≤ ⟪(R * V * R) x, x⟫ := by
    have h4 := (ContinuousLinearMap.le_def.1 (h1.trans h2)).inner_nonneg_left (R x)
    rw [_root_.sub_apply, inner_sub_left, ← hform, ← hform, hinv, one_apply_eq_self,
      real_inner_self_eq_norm_sq] at h4
    linarith
  have hν (j) : 1 ≤ tangentEigenvalues hs j := by
    have h4 := hone (hs.eigenvectorBasis finrank_tangentSpace j)
    have h5 := hs.apply_eigenvectorBasis finrank_tangentSpace j
    rw [show (R * V * R) (hs.eigenvectorBasis finrank_tangentSpace j) = _ from h5, inner_smul_left,
      real_inner_self_eq_norm_sq, (hs.eigenvectorBasis finrank_tangentSpace).orthonormal.1 j] at h4
    simpa [tangentEigenvalues] using h4
  have hall : (∀ j, tangentEigenvalues hs j = 1) ↔ V = continuationOp S p := by
    constructor
    · intro h
      have h4 : R * V * R = 1 := by
        refine ContinuousLinearMap.coe_injective
          ((hs.eigenvectorBasis finrank_tangentSpace).toBasis.ext fun j => ?_)
        rw [OrthonormalBasis.coe_toBasis, hs.apply_eigenvectorBasis finrank_tangentSpace]
        change ((tangentEigenvalues hs j : ℝ) : ℝ) • _ = _
        rw [h j, one_smul]
        rfl
      calc V = R * continuationOp S p * R * V * (R * (R * continuationOp S p)) := by
            rw [hinv, hinv', one_mul, mul_one]
        _ = R * continuationOp S p * (R * V * R) * (R * continuationOp S p) := by
            simp only [mul_assoc]
        _ = R * continuationOp S p * R * continuationOp S p := by
            rw [h4, mul_one]
            simp only [mul_assoc]
        _ = continuationOp S p := by rw [hinv, one_mul]
    · intro h j
      have h4' : R * V * R = 1 := by
        rw [h]
        exact hinv
      have h4 : (R * V * R) (hs.eigenvectorBasis finrank_tangentSpace j) =
          hs.eigenvectorBasis finrank_tangentSpace j :=
        congrArg (fun W : tangentSpace E →L[ℝ] tangentSpace E =>
          W (hs.eigenvectorBasis finrank_tangentSpace j)) h4'
      have h5 := hs.apply_eigenvectorBasis finrank_tangentSpace j
      have h6 : ((tangentEigenvalues hs j : ℝ) : ℝ) • hs.eigenvectorBasis finrank_tangentSpace j =
          (1 : ℝ) • hs.eigenvectorBasis finrank_tangentSpace j := by
        rw [one_smul]
        exact h5.symm.trans h4
      exact smul_left_injective ℝ
        ((hs.eigenvectorBasis finrank_tangentSpace).orthonormal.ne_zero j) h6
  have h0 := multivariateGaussian_ne_dirac_of_posDef
    (m := Fin (Fintype.card E - 1)) (S := (1 : Matrix _ _ ℝ)) PosDef.one
  have hq : 0 < chiSqQuantile E α := by
    rw [chiSqQuantile, lawQuantile_chiSq hα]
    exact pow_pos (normQuantile_pos integral_id_multivariateGaussian h0 hα) 2
  have hF : (weightedChiSq fun _ : Fin (Fintype.card E - 1) => 1).real
      (Set.Iic (chiSqQuantile E α)) = 1 - α := by
    rw [chiSqQuantile, lawQuantile_chiSq hα, ← normCDF_one_eq_chiSq (normQuantile_nonneg _ _),
      normCDF_normQuantile integral_id_multivariateGaussian h0 hα]
  refine ⟨hν, hall, h3, hq, hF ▸ weightedChiSq_Iic_anti hν _, fun hK => ?_⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, 1 < tangentEigenvalues hs j₀ := by
    by_contra! h4
    exact hK (h3.1 (hall.1 fun j => le_antisymm (h4 j) (hν j)))
  refine ⟨j₀, hj, fun t ht ht' => ?_,
    hF ▸ weightedChiSq_Iic_lt (fun _ => zero_le_one) hν hj hq⟩
  have hsum (w : Fin (Fintype.card E - 1) → ℝ) :
      ∑ i, w i * (Pi.single j₀ t : Fin (Fintype.card E - 1) → ℝ) i ^ 2 = w j₀ * t ^ 2 := by
    rw [Finset.sum_eq_single j₀ (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]
  have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
  rw [Set.mem_ofPred_eq, hsum, hsum, one_mul]
  exact ⟨(Real.lt_sqrt ht0.le).1 ht', by
    have h4 := (Real.sqrt_lt' ht0).1 ht
    rwa [div_lt_iff₀' (zero_lt_one.trans hj)] at h4⟩

end Ball

end CovarianceLoss.PersistentCoverage
