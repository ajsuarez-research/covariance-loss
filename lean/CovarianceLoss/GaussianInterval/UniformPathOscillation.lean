import CovarianceLoss.GaussianInterval.GammaRatioOscillation
import CovarianceLoss.GaussianInterval.SkorokhodPath
import CovarianceLoss.GaussianInterval.StickPartition
import CovarianceLoss.Intervention.UniformPath














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.Dirichlet CovarianceLoss.Intervention

open scoped ENNReal

section Cells

variable (N : ℕ) [NeZero N]

 
noncomputable def unitCell (t : I) : Fin N :=
  ⟨⌈(N : ℝ) * t⌉₊ - 1, by
    have h1 : ⌈(N : ℝ) * t⌉₊ ≤ N :=
      Nat.ceil_le.2 (mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2)
    have h2 := NeZero.pos N
    omega⟩

theorem measurable_unitCell : Measurable (unitCell N) := by
  have h1 : Measurable fun t : I => ⌈(N : ℝ) * t⌉₊ - 1 :=
    (measurable_from_top (f := fun n : ℕ => n - 1)).comp
      (Nat.measurable_ceil.comp (by fun_prop))
  refine measurable_to_countable' fun l => ?_
  have h2 : unitCell N ⁻¹' {l} = (fun t : I => ⌈(N : ℝ) * t⌉₊ - 1) ⁻¹' {(l : ℕ)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, unitCell]
  rw [h2]
  exact h1 (measurableSet_singleton _)

variable {N}

 
theorem unitCell_lt_iff {i : ℕ} (hi : 0 < i) (hiN : i ≤ N) (t : I) :
    (unitCell N t : ℕ) < i ↔ t ≤ gridPoint N i := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h1 : (unitCell N t : ℕ) < i ↔ ⌈(N : ℝ) * t⌉₊ ≤ i := by
    change ⌈(N : ℝ) * t⌉₊ - 1 < i ↔ _
    omega
  rw [h1, Nat.ceil_le, ← Subtype.coe_le_coe, coe_gridPoint hiN, le_div_iff₀ hN, mul_comm]

 
def pathSum (w : Fin N → ℝ) (i : ℕ) : ℝ := ∑ l : Fin N, if (l : ℕ) < i then w l else 0

omit [NeZero N] in
theorem measurable_pathSum (i : ℕ) : Measurable fun w : Fin N → ℝ => pathSum w i := by
  refine Finset.measurable_sum _ fun l _ => ?_
  split_ifs
  · exact measurable_pi_apply l
  · exact measurable_const

omit [NeZero N] in
theorem pathSum_succ_sub (w : Fin N → ℝ) (l : Fin N) :
    pathSum w (l + 1) - pathSum w l = w l := by
  rw [pathSum, pathSum, ← sum_sub_distrib, sum_eq_single l]
  · simp
  · intro k _ hk
    have h1 : (k : ℕ) ≠ l := fun h => hk (Fin.ext h)
    by_cases h2 : (k : ℕ) < l
    · rw [ite_eq_left (by omega), ite_eq_left h2, sub_self]
    · rw [ite_eq_right (by omega), ite_eq_right h2, sub_self]
  · exact fun h => absurd (mem_univ l) h



theorem real_Icc_gridPoint (D : ProbabilityMeasure I) (h0 : (D : Measure I) {0} = 0) {i : ℕ}
    (hi : i ≤ N) :
    (D : Measure I).real (Set.Icc 0 (gridPoint N i)) = pathSum (cellVector (unitCell N) D) i := by
  have h1 : pathSum (cellVector (unitCell N) D) i =
      (D : Measure I).real {t | (unitCell N t : ℕ) < i} := by
    have h2 := sum_measureReal_preimage_singleton (μ := (D : Measure I))
      (univ.filter fun l : Fin N => (l : ℕ) < i) (f := unitCell N)
      fun l _ => measurable_unitCell N (measurableSet_singleton l)
    rw [pathSum, ← sum_filter]
    refine h2.trans (congrArg _ ?_)
    ext t
    simp
  rw [h1]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h2 : (gridPoint N 0 : I) = 0 := Subtype.ext (by
      rw [coe_gridPoint (Nat.zero_le N), Nat.cast_zero, zero_div]
      rfl)
    have h3 : {t : I | (unitCell N t : ℕ) < 0} = ∅ := by simp
    rw [h2, h3, Set.Icc_self, measureReal_def, h0, measureReal_empty, ENNReal.toReal_zero]
  · have h2 : {t : I | (unitCell N t : ℕ) < i} = Set.Icc 0 (gridPoint N i) := by
      ext t
      rw [Set.mem_ofPred_eq, unitCell_lt_iff hi0 hi, Set.mem_Icc]
      exact (and_iff_right t.2.1).symm
    rw [h2]

 
theorem volume_real_unitCell (l : Fin N) :
    (volume : Measure I).real (unitCell N ⁻¹' {l}) = 1 / N := by
  let D : ProbabilityMeasure I := ⟨volume, inferInstance⟩
  have h0 : (D : Measure I) {0} = 0 := measure_singleton (μ := (volume : Measure I)) 0
  have h1 {i : ℕ} (hi : i ≤ N) : pathSum (cellVector (unitCell N) D) i = i / N := by
    rw [← real_Icc_gridPoint D h0 hi, ← coe_gridPoint hi]
    change (volume : Measure I).real _ = _
    rw [measureReal_def, unitInterval.volume_Icc, Set.Icc.coe_zero, sub_zero,
      ENNReal.toReal_ofReal (gridPoint N i).2.1]
  have h2 := pathSum_succ_sub (cellVector (unitCell N) D) l
  rw [h1 l.2, h1 l.2.le, ← sub_div] at h2
  push_cast at h2
  rw [add_sub_cancel_left] at h2
  exact h2.symm



theorem stickLaw_unitCell_apply {s : ℝ} (hs : 0 < s) {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    stickLaw s hs (volume : Measure I) {D | cellVector (unitCell N) D ∈ A} =
      gammaSequence (s / N) {y | gammaNormalized (samplePrefix N y) ∈ A} := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hκ : 0 ≤ s / N := by positivity
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  have hc := measurable_cellVector (measurable_unitCell N)
  have h1 := map_cellVector_stickLaw hs (volume : Measure I) (measurable_unitCell N)
  have h2 : (fun j : Fin N => s * (volume : Measure I).real (unitCell N ⁻¹' {j})) =
      fun _ => s / N := by
    funext j
    rw [volume_real_unitCell, mul_one_div]
  have h3 : gammaVectorMeasure (fun _ : Fin N => s / N) =
      (gammaSequence (s / N)).map (samplePrefix N) :=
    (map_samplePrefix (gammaMeasure0 (s / N) 1) N).symm
  rw [h2, gammaNormalizedLaw, h3] at h1
  have h4 := congrArg (fun μ : Measure (Fin N → ℝ) => μ A) h1
  rw [Measure.map_apply hc hA, Measure.map_apply measurable_gammaNormalized hA,
    Measure.map_apply (measurable_samplePrefix N) (measurable_gammaNormalized hA)] at h4
  exact h4

omit [NeZero N] in
 
theorem pathSum_gammaNormalized (y : ℕ → ℝ) {i : ℕ} (hi : i ≤ N) :
    pathSum (gammaNormalized (samplePrefix N y)) i =
      (∑ l ∈ range i, y l) / ∑ l ∈ range N, y l := by
  have h1 : gammaTotal (samplePrefix N y) = ∑ l ∈ range N, y l :=
    Fin.sum_univ_eq_sum_range y N
  have h2 : pathSum (gammaNormalized (samplePrefix N y)) i =
      ∑ l ∈ range N, if l < i then y l / ∑ l ∈ range N, y l else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => if l < i then y l / ∑ l ∈ range N, y l else 0) N,
      pathSum]
    refine sum_congr rfl fun l _ => ?_
    rw [gammaNormalized, h1]
    rfl
  rw [h2, ← sum_filter, sum_div]
  refine sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [mem_filter, mem_range]
  omega

end Cells

section Path



theorem abs_scaledPath_sub_gridPoint_le {s ε : ℝ} {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (D : ProbabilityMeasure I)
    (h : ∀ j < K, ∀ r ≤ L, |scaledPath s D (gridPoint (K * L) (j * L + r)) -
      scaledPath s D (gridPoint (K * L) (j * L))| ≤ ε) (t : I) :
    |scaledPath s D t - scaledPath s D (gridPoint K (blockIndex K t))| ≤
      ε + √s / (K * L : ℕ) := by
  have hN : 0 < K * L := Nat.mul_pos hK hL
  have hN' : (0 : ℝ) < (K * L : ℕ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hq : 0 ≤ √s := Real.sqrt_nonneg s
  set j := blockIndex K t with hj
  have hjK : j < K := lt_of_le_of_lt (blockIndex_le K t) (Nat.sub_lt hK Nat.one_pos)
  obtain ⟨h1, h2⟩ := gridPoint_blockIndex_mem hK t
  rw [← hj, coe_gridPoint hjK.le] at h1 h2
  have hNt : 0 ≤ ((K * L : ℕ) : ℝ) * t := mul_nonneg hN'.le t.2.1
  have h3 : ((j * L : ℕ) : ℝ) ≤ (K * L : ℕ) * t := by
    rw [div_le_iff₀ hK'] at h1
    push_cast
    nlinarith
  have h4 : ((K * L : ℕ) : ℝ) * t ≤ (j * L + L : ℕ) := by
    rw [← add_div, le_div_iff₀ hK'] at h2
    push_cast
    nlinarith
  have h5 : gridPoint K j = gridPoint (K * L) (j * L) := Subtype.ext (by
    rw [coe_gridPoint hjK.le, coe_gridPoint (Nat.mul_le_mul_right L hjK.le)]
    push_cast
    field_simp)
  have hG : Monotone fun u : I => (D : Measure I).real (Set.Icc 0 u) := fun _ _ huv =>
    measureReal_mono (Set.Icc_subset_Icc_right huv)
  have h6 : j * L + L ≤ K * L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L hjK
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_floor h3)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le
    (((Nat.cast_le (α := ℝ)).1 (h3.trans (Nat.le_ceil _))))
  have hrL : r ≤ L := by
    have h7 : (⌊((K * L : ℕ) : ℝ) * t⌋₊ : ℝ) ≤ (j * L + L : ℕ) := (Nat.floor_le hNt).trans h4
    have h8 := (Nat.cast_le (α := ℝ)).1 h7
    omega
  have hvL : v ≤ L := by
    have h7 := Nat.ceil_le.2 h4
    omega
  have h9 : (gridPoint (K * L) (j * L + r) : ℝ) ≤ t ∧
      (t : ℝ) ≤ gridPoint (K * L) (j * L + r) + 1 / (K * L : ℕ) := by
    rw [coe_gridPoint (by omega), ← hr, ← add_div, div_le_iff₀ hN', le_div_iff₀ hN',
      mul_comm (t : ℝ)]
    exact ⟨Nat.floor_le hNt, (Nat.lt_floor_add_one _).le⟩
  have h10 : (t : ℝ) ≤ gridPoint (K * L) (j * L + v) ∧
      (gridPoint (K * L) (j * L + v) : ℝ) ≤ t + 1 / (K * L : ℕ) := by
    rw [coe_gridPoint (by omega), ← hv, le_div_iff₀ hN', div_le_iff₀ hN', add_mul,
      div_mul_cancel₀ _ hN'.ne', mul_comm (t : ℝ)]
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hNt).le⟩
  have h11 := hG (Subtype.coe_le_coe.1 h9.1)
  have h12 := hG (Subtype.coe_le_coe.1 h10.1)
  simp only at h11 h12
  have h13 := abs_le.1 (h j hjK r hrL)
  have h14 := abs_le.1 (h j hjK v hvL)
  rw [h5]
  simp only [scaledPath] at h13 h14 ⊢
  set G := (D : Measure I).real (Set.Icc 0 t)
  set G₁ := (D : Measure I).real (Set.Icc 0 (gridPoint (K * L) (j * L + r)))
  set G₂ := (D : Measure I).real (Set.Icc 0 (gridPoint (K * L) (j * L + v)))
  have h15 : √s * (G - t) ≤ √s * (G₂ - gridPoint (K * L) (j * L + v)) + √s / (K * L : ℕ) := by
    have h16 := mul_le_mul_of_nonneg_left
      (show G - t ≤ G₂ - gridPoint (K * L) (j * L + v) + 1 / (K * L : ℕ) by linarith) hq
    rwa [mul_add, mul_one_div] at h16
  have h17 : √s * (G₁ - gridPoint (K * L) (j * L + r)) - √s / (K * L : ℕ) ≤ √s * (G - t) := by
    have h16 := mul_le_mul_of_nonneg_left
      (show G₁ - gridPoint (K * L) (j * L + r) - 1 / (K * L : ℕ) ≤ G - t by linarith) hq
    rwa [mul_sub, mul_one_div] at h16
  rw [abs_le]
  constructor <;> linarith [h13.1, h13.2, h14.1, h14.2]

 
theorem stickLaw_oscillation_cells_le {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) :
    stickLaw s (zero_lt_one.trans_le hs) (volume : Measure I) {D | ∃ t, ε + √s / (K * L : ℕ) <
        |scaledPath s D t - scaledPath s D (gridPoint K (blockIndex K t))|} ≤
      ENNReal.ofReal (4000 * (1 / K + 1 / s) / ε ^ 4) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hN : 0 < K * L := Nat.mul_pos hK hL
  have : NeZero (K * L) := ⟨hN.ne'⟩
  let A : Set (Fin (K * L) → ℝ) := {w | ∃ j < K, ∃ r ≤ L,
    ε ≤ |√s * (pathSum w (j * L + r) - pathSum w (j * L) - r / (K * L : ℕ))|}
  have hA : MeasurableSet A := by
    have h1 : A = ⋃ j ∈ range K, ⋃ r ∈ range (L + 1), {w : Fin (K * L) → ℝ |
        ε ≤ |√s * (pathSum w (j * L + r) - pathSum w (j * L) - r / (K * L : ℕ))|} := by
      ext w
      simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, Nat.lt_succ_iff, exists_prop]
    rw [h1]
    refine Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biUnion _ fun r _ => ?_
    have h2 := measurable_pathSum (N := K * L) (j * L + r)
    have h3 := measurable_pathSum (N := K * L) (j * L)
    exact measurableSet_le measurable_const
      (((h2.sub h3).sub_const _).const_mul _).norm
  have h1 : ∀ᵐ D : ProbabilityMeasure I ∂(stickLaw s hs0 (volume : Measure I)),
      (D : Measure I) {0} = 0 := by
    have h2 : ∀ᵐ u ∂(volume : Measure I), u ∈ ({0} : Set I)ᶜ := by
      rw [ae_iff]
      simp
    filter_upwards [ae_stickLaw_ae hs0 (volume : Measure I) h2] with D hD
    rw [ae_iff] at hD
    simpa using hD
  refine (measure_mono_ae (?_ : _ ≤ᵐ[_] {D | cellVector (unitCell (K * L)) D ∈ A})).trans ?_
  · filter_upwards [h1] with D hD
    rintro ⟨t, ht⟩
    by_contra h2
    refine absurd ht (not_lt.2 (abs_scaledPath_sub_gridPoint_le hK hL D (fun j hj r hr => ?_) t))
    have h3 : ¬ε ≤ |√s * (pathSum (cellVector (unitCell (K * L)) D) (j * L + r) -
        pathSum (cellVector (unitCell (K * L)) D) (j * L) - r / (K * L : ℕ))| :=
      fun h4 => h2 ⟨j, hj, r, hr, h4⟩
    have h5 : j * L + L ≤ K * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right L hj
    have h6 : scaledPath s D (gridPoint (K * L) (j * L + r)) -
        scaledPath s D (gridPoint (K * L) (j * L)) =
          √s * (pathSum (cellVector (unitCell (K * L)) D) (j * L + r) -
            pathSum (cellVector (unitCell (K * L)) D) (j * L) - r / (K * L : ℕ)) := by
      rw [scaledPath, scaledPath, real_Icc_gridPoint D hD (by omega),
        real_Icc_gridPoint D hD (by omega), coe_gridPoint (by omega), coe_gridPoint (by omega)]
      push_cast
      ring
    rw [h6]
    exact (not_le.1 h3).le
  · rw [stickLaw_unitCell_apply hs0 hA]
    refine (measure_mono ?_).trans (gammaSequence_oscillation_le hs hε hε1 hK hL)
    rintro y ⟨j, hj, r, hr, hy⟩
    have h5 : j * L + L ≤ K * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right L hj
    rw [pathSum_gammaNormalized y (by omega), pathSum_gammaNormalized y (by omega)] at hy
    exact ⟨j, hj, r, hr, hy⟩




theorem stickLaw_oscillation_le {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) {K : ℕ}
    (hK : 0 < K) :
    stickLaw s (zero_lt_one.trans_le hs) (volume : Measure I) {D | ∃ t, 2 * ε <
        |scaledPath s D t - scaledPath s D (gridPoint K (blockIndex K t))|} ≤
      ENNReal.ofReal (4000 * (1 / K + 1 / s) / ε ^ 4) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (√s / ε)
  have hL0 : 0 < L := by
    have h1 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
    exact_mod_cast h1
  refine (measure_mono ?_).trans (stickLaw_oscillation_cells_le hs hε hε1 hK hL0)
  rintro D ⟨t, ht⟩
  refine ⟨t, lt_of_le_of_lt ?_ ht⟩
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have h2 : √s / (K * L : ℕ) ≤ ε := by
    rw [div_lt_iff₀ hε] at hL
    rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hK hL0)]
    push_cast
    nlinarith [mul_pos hL' hε]
  linarith

end Path

end CovarianceLoss.GaussianInterval
