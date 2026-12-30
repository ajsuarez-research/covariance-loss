import CovarianceLoss.FeatureCovariance

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def TraceNormLE (A : H →L[ℝ] H) (C : ℝ) : Prop :=
  ∀ (d : ℕ) (u v : Fin d → H), Orthonormal ℝ u → Orthonormal ℝ v →
    ∑ i, ‖⟪A (u i), v i⟫‖ ≤ C

omit [CompleteSpace H] in
theorem positive_inner_le_average {A : H →L[ℝ] H} (ha : A.IsPositive) (u v : H) :
    ‖⟪A u, v⟫‖ ≤ (⟪A u, u⟫ + ⟪A v, v⟫) / 2 := by
  have hp := ha.inner_nonneg_left (u + v)
  have hm := ha.inner_nonneg_left (u - v)
  have he : ⟪A u, v⟫ = ⟪A v, u⟫ := (ha.1 u v).trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, he] at hp hm
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem traceNormLE_of_positive [TopologicalSpace.SeparableSpace H]
    {A : H →L[ℝ] H} {C : ℝ} (ha : A.IsPositive)
    (ht : ∀ (w : Set H) [Countable w] (b : HilbertBasis w ℝ H),
      HasSum (fun i ↦ ⟪A (b i), b i⟫) C) : TraceNormLE A C := by
  classical
  intro d u v hu hv
  have hdiag (f : Fin d → H) (hf : Orthonormal ℝ f) :
      ∑ i, ⟪A (f i), f i⟫ ≤ C := by
    obtain ⟨w, b, hw, hb⟩ := hf.toSubtypeRange.exists_hilbertBasis_extension
    let : Countable w := countable_orthonormal b.orthonormal
    let g : Fin d → w := fun i ↦ ⟨f i, hw (Set.mem_range_self i)⟩
    have hg : Function.Injective g := fun _ _ h ↦ hf.linearIndependent.injective
      (congrArg Subtype.val h)
    have h := ht w b
    have hs := h.summable.sum_le_tsum (Finset.univ.image g)
      (fun i _ ↦ ha.inner_nonneg_left (b i))
    rw [h.tsum_eq, Finset.sum_image hg.injOn, hb] at hs
    exact hs
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ positive_inner_le_average ha (u i) (v i))).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [hdiag u hu, hdiag v hv]

omit [CompleteSpace H] in
theorem TraceNormLE.coeff {A : H →L[ℝ] H} {C : ℝ} (h : TraceNormLE A C) (x y : H) :
    ‖⟪A x, y⟫‖ ≤ C * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hone (z : H) (hz : z ≠ 0) :
      Orthonormal ℝ (fun _ : Fin 1 ↦ ‖z‖⁻¹ • z) := by
    refine ⟨fun _ ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hu := h 1 _ _ (hone x hx) (hone y hy)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
    map_smul, real_inner_smul_left, real_inner_smul_right, norm_mul, norm_inv,
    Real.norm_of_nonneg (norm_nonneg _)] at hu
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  field_simp at hu
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem weak_integral_trace_bound {D : Ω → H →L[ℝ] H} {B : Ω → ℝ}
    (hb : Integrable B μ) (ht : ∀ᵐ ω ∂μ, TraceNormLE (D ω) (B ω))
    (hi : ∀ x y : H, Integrable (fun ω ↦ ⟪D ω x, y⟫) μ) :
    ∃ A : H →L[ℝ] H, (∀ x y, ⟪A x, y⟫ = ∫ ω, ⟪D ω x, y⟫ ∂μ) ∧
      TraceNormLE A (∫ ω, B ω ∂μ) := by
  let L : H →ₗ[ℝ] H →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y ↦ ∫ ω, ⟪D ω x, y⟫ ∂μ)
    (fun x z y ↦ by simp only [map_add, inner_add_left, integral_add (hi x y) (hi z y)])
    (fun c x y ↦ by simp only [map_smul, real_inner_smul_left, integral_const_mul, smul_eq_mul])
    (fun x y z ↦ by simp only [inner_add_right, integral_add (hi x y) (hi x z)])
    (fun c x y ↦ by simp only [real_inner_smul_right, integral_const_mul, smul_eq_mul])
  have hL (x y : H) : ‖L x y‖ ≤ (∫ ω, B ω ∂μ) * ‖x‖ * ‖y‖ := by
    change ‖∫ ω, ⟪D ω x, y⟫ ∂μ‖ ≤ _
    rw [← integral_mul_const, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hi x y).norm ((hb.mul_const _).mul_const _) ?_)
    exact ht.mono fun _ h ↦ h.coeff x y
  let A := continuousLinearMapOfBilin (L.mkContinuous₂ _ hL)
  have he (x y) : ⟪A x, y⟫ = ∫ ω, ⟪D ω x, y⟫ ∂μ := by
    unfold A
    rw [continuousLinearMapOfBilin_apply]
    rfl
  refine ⟨A, he, ?_⟩
  intro d u v hu hv
  simp_rw [he]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    norm_integral_le_integral_norm (fun ω ↦ ⟪D ω (u i), v i⟫)).trans ?_
  have hf (i) (_ : i ∈ Finset.univ) := (hi (u i) (v i)).norm
  rw [← integral_finsetSum _ hf]
  exact integral_mono_ae (integrable_finsetSum _ hf) hb (ht.mono fun _ h ↦ h d u v hu hv)

omit [CompleteSpace H] in
theorem TraceNormLE.add {A D : H →L[ℝ] H} {b c : ℝ} (ha : TraceNormLE A b)
    (hd : TraceNormLE D c) : TraceNormLE (A + D) (b + c) := by
  intro d u v hu hv
  change ∑ i, ‖⟪A (u i) + D (u i), v i⟫‖ ≤ b + c
  simp only [inner_add_left]
  refine (Finset.sum_le_sum fun i _ ↦ norm_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (ha d u v hu hv) (hd d u v hu hv)

omit [CompleteSpace H] in
theorem TraceNormLE.smul {A : H →L[ℝ] H} {b c : ℝ} (ha : TraceNormLE A b) (hc : 0 ≤ c) :
    TraceNormLE (c • A) (c * b) := by
  intro d u v hu hv
  change ∑ i, ‖⟪c • A (u i), v i⟫‖ ≤ c * b
  simp only [real_inner_smul_left, norm_mul,
    Real.norm_of_nonneg hc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ha d u v hu hv) hc

omit [CompleteSpace H] in
theorem traceNormLE_of_coeff_limit {A : ℕ → H →L[ℝ] H} {T : H →L[ℝ] H} {C : ℝ}
    (ht : ∀ x y : H, Tendsto (fun k ↦ ⟪A k x, y⟫) atTop (𝓝 ⟪T x, y⟫))
    (hb : ∀ k, TraceNormLE (A k) C) : TraceNormLE T C := by
  intro d u v hu hv
  apply le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦ (ht (u i) (v i)).norm)
  exact Eventually.of_forall fun k ↦ hb k d u v hu hv

omit [CompleteSpace H] in
theorem traceNormLE_tail {A : ℕ → H →L[ℝ] H} {T : H →L[ℝ] H} {B t : ℝ}
    (ht : 0 < t) (hb : 0 ≤ B) (ha : ∀ k, TraceNormLE (A k) B)
    (hs : ∀ x y, HasSum (fun k : ℕ ↦ ⟪A k x, y⟫ / ((t + k) * (t + k + 1))) ⟪T x, y⟫)
    (n : ℕ) :
    TraceNormLE (T - ∑ k ∈ Finset.range n, ((t + k) * (t + k + 1))⁻¹ • A k) (B / (t + n)) := by
  let S (m : ℕ) := ∑ k ∈ Finset.range m, ((t + k) * (t + k + 1))⁻¹ • A k
  have hS (m) : S (m + 1) = S m + ((t + m) * (t + m + 1))⁻¹ • A m :=
    Finset.sum_range_succ _ _
  have he (m : ℕ) (x y : H) : ⟪S m x, y⟫ =
      ∑ k ∈ Finset.range m, ⟪A k x, y⟫ / ((t + k) * (t + k + 1)) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [hS, Finset.sum_range_succ]
      change ⟪S m x + ((t + m) * (t + m + 1))⁻¹ • A m x, y⟫ = _
      rw [inner_add_left, ih, real_inner_smul_left, div_eq_inv_mul]
  have hlim (x y : H) : Tendsto (fun k : ℕ ↦ ⟪(S (k + n) - S n) x, y⟫) atTop
      (𝓝 ⟪(T - S n) x, y⟫) := by
    change Tendsto (fun k : ℕ ↦ ⟪S (k + n) x - S n x, y⟫) atTop (𝓝 ⟪T x - S n x, y⟫)
    simp only [inner_sub_left, he]
    exact ((hs x y).tendsto_sum_nat.comp (tendsto_add_atTop_nat n)).sub tendsto_const_nhds
  have hbound (k : ℕ) :
      TraceNormLE (S (k + n) - S n) (B / (t + n) - B / (t + (k + n : ℕ))) := by
    induction k with
    | zero =>
      simp only [zero_add, sub_self]
      intro d u v hu hv
      simp
    | succ k ih =>
      rw [Nat.succ_add, hS, add_sub_right_comm]
      have hw : 0 ≤ ((t + (k + n : ℕ)) * (t + (k + n : ℕ) + 1))⁻¹ := by positivity
      convert ih.add ((ha (k + n)).smul hw) using 1
      rw [Nat.cast_succ, ← add_assoc]
      field_simp
      ring
  refine traceNormLE_of_coeff_limit hlim (fun k d u v hu hv ↦ ?_)
  exact (hbound k d u v hu hv).trans (sub_le_self _ (by positivity))

end CovarianceLoss.HilbertCoupling
