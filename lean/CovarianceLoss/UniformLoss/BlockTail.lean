import CovarianceLoss.GaussianInterval.UniformPathOscillation














namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.Dirichlet CovarianceLoss.Intervention CovarianceLoss.GaussianInterval

open scoped ENNReal

 
theorem oscillation_tail_arith {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) {K : ℝ} (hK : 1 ≤ K) :
    K * ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4) +
        ((3 * s ^ 2 + 6 * s) / (ε * K * √s / 4) ^ 4 + (3 * s ^ 2 + 6 * s) / (s / 2) ^ 4) ≤
      (1536 / K + 3072 / s) / ε ^ 4 + 144 / s ^ 2 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h4 : √s ^ 4 = s ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs0.le]
  have h5 : K * ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4) =
      (768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 := by
    rw [div_pow (ε * √s), mul_pow, h4]
    field_simp
    ring
  have h6 : (3 * s ^ 2 + 6 * s) / (ε * K * √s / 4) ^ 4 =
      (768 + 1536 * (1 / s)) * (1 / K ^ 4) / ε ^ 4 := by
    rw [div_pow, mul_pow, mul_pow, h4]
    field_simp
    ring
  have h7 : (3 * s ^ 2 + 6 * s) / (s / 2) ^ 4 = 48 * (1 / s ^ 2) + 96 * (1 / s ^ 2) * (1 / s) := by
    field_simp
    ring
  have ha : 0 < 1 / s := by positivity
  have ha1 : 1 / s ≤ 1 := by
    rw [div_le_one hs0]
    exact hs
  have hb : 0 < 1 / K := by positivity
  have hb1 : 1 / K ≤ 1 := by
    rw [div_le_one hK0]
    exact hK
  have hc : 1 / K ^ 4 ≤ 1 / K := by
    rw [← one_div_pow]
    calc (1 / K) ^ 4 = 1 / K * (1 / K) ^ 3 := by ring
      _ ≤ 1 / K * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le hb1) hb.le
      _ = 1 / K := mul_one _
  have h9 : (768 + 1536 * (1 / s)) * (1 / K ^ 4) ≤ 768 * (1 / K) + 1536 * (1 / s) := by
    have h10 : 1 / s * (1 / K ^ 4) ≤ 1 / s * 1 :=
      mul_le_mul_of_nonneg_left (hc.trans hb1) ha.le
    nlinarith
  have h11 : 48 * (1 / s ^ 2) + 96 * (1 / s ^ 2) * (1 / s) ≤ 144 / s ^ 2 := by
    have h12 : 1 / s ^ 2 * (1 / s) ≤ 1 / s ^ 2 * 1 := mul_le_mul_of_nonneg_left ha1 (by positivity)
    rw [show 144 / s ^ 2 = 144 * (1 / s ^ 2) by ring]
    linarith
  rw [h5, h6, h7]
  calc (768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 +
        ((768 + 1536 * (1 / s)) * (1 / K ^ 4) / ε ^ 4 +
          (48 * (1 / s ^ 2) + 96 * (1 / s ^ 2) * (1 / s))) ≤
        (768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 +
          ((768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 + 144 / s ^ 2) :=
        add_le_add le_rfl (add_le_add (div_le_div_of_nonneg_right h9 (by positivity)) h11)
    _ = (1536 / K + 3072 / s) / ε ^ 4 + 144 / s ^ 2 := by ring

 
theorem gammaSequence_oscillation_tail {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) :
    gammaSequence (s / (K * L : ℕ)) {y | ∃ j < K, ∃ r ≤ L,
        ε ≤ |√s * ((∑ l ∈ range (j * L + r), y l) / (∑ l ∈ range (K * L), y l) -
          (∑ l ∈ range (j * L), y l) / (∑ l ∈ range (K * L), y l) - r / (K * L : ℕ))|} ≤
      ENNReal.ofReal ((1536 / K + 3072 / s) / ε ^ 4 + 144 / s ^ 2) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK'
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hN' : (0 : ℝ) < (K * L : ℕ) := by exact_mod_cast Nat.mul_pos hK hL
  have hκ : 0 ≤ s / (K * L : ℕ) := by positivity
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  let A (j : ℕ) : Set (ℕ → ℝ) := {y | ∃ r ≤ L,
    ε * √s / 4 ≤ |∑ l ∈ range r, (y (j * L + l) - s / (K * L : ℕ))|}
  let B : Set (ℕ → ℝ) := {y | ∃ r ≤ K * L,
    ε * K * √s / 4 ≤ |∑ l ∈ range r, (y (0 + l) - s / (K * L : ℕ))|}
  let C : Set (ℕ → ℝ) := {y | ∃ r ≤ K * L,
    s / 2 ≤ |∑ l ∈ range r, (y (0 + l) - s / (K * L : ℕ))|}
  have h1 : {y : ℕ → ℝ | ∃ j < K, ∃ r ≤ L,
      ε ≤ |√s * ((∑ l ∈ range (j * L + r), y l) / (∑ l ∈ range (K * L), y l) -
        (∑ l ∈ range (j * L), y l) / (∑ l ∈ range (K * L), y l) - r / (K * L : ℕ))|} ⊆
      (⋃ j ∈ range K, A j) ∪ (B ∪ C) := by
    rintro y ⟨j, hj, r, hr, hy⟩
    by_contra h2
    simp only [Set.mem_union, Set.mem_iUnion, mem_range, not_or, not_exists] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    refine absurd hy (not_le.2 (abs_scaled_ratio_block_lt hs0 hε hK hL hr ?_ ?_ ?_))
    · exact not_le.1 fun h6 => h3 j hj ⟨r, hr, h6⟩
    · exact not_le.1 fun h6 => h4 ⟨K * L, le_rfl, h6⟩
    · exact not_le.1 fun h6 => h5 ⟨K * L, le_rfl, h6⟩
  have hA (j : ℕ) : gammaSequence (s / (K * L : ℕ)) (A j) ≤
      ENNReal.ofReal ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4) := by
    have h2 := measure_gammaBlock_le hκ (j * L) L (c := ε * √s / 4) (by positivity)
    have h3 : (L : ℝ) * (s / (K * L : ℕ)) = s / K := by
      push_cast
      field_simp
    rwa [h3] at h2
  have h3 : ((K * L : ℕ) : ℝ) * (s / (K * L : ℕ)) = s := by field_simp
  have hB : gammaSequence (s / (K * L : ℕ)) B ≤
      ENNReal.ofReal ((3 * s ^ 2 + 6 * s) / (ε * K * √s / 4) ^ 4) := by
    have h2 := measure_gammaBlock_le hκ 0 (K * L) (c := ε * K * √s / 4) (by positivity)
    rwa [h3] at h2
  have hC : gammaSequence (s / (K * L : ℕ)) C ≤
      ENNReal.ofReal ((3 * s ^ 2 + 6 * s) / (s / 2) ^ 4) := by
    have h2 := measure_gammaBlock_le hκ 0 (K * L) (c := s / 2) (by positivity)
    rwa [h3] at h2
  have h4 : gammaSequence (s / (K * L : ℕ)) (⋃ j ∈ range K, A j) ≤
      ENNReal.ofReal (K * ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4)) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => hA j).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_natCast]
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h4 ((measure_union_le _ _).trans (add_le_add hB hC))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (oscillation_tail_arith hs hε hK')

 
theorem stickLaw_cells_tail {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) {K L : ℕ} (hK : 0 < K)
    (hL : 0 < L) :
    stickLaw s (zero_lt_one.trans_le hs) (volume : Measure I) {D | ∃ t, ε + √s / (K * L : ℕ) <
        |scaledPath s D t - scaledPath s D (gridPoint K (blockIndex K t))|} ≤
      ENNReal.ofReal ((1536 / K + 3072 / s) / ε ^ 4 + 144 / s ^ 2) := by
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
    refine (measure_mono ?_).trans (gammaSequence_oscillation_tail hs hε hK hL)
    rintro y ⟨j, hj, r, hr, hy⟩
    have h5 : j * L + L ≤ K * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right L hj
    rw [pathSum_gammaNormalized y (by omega), pathSum_gammaNormalized y (by omega)] at hy
    exact ⟨j, hj, r, hr, hy⟩




theorem stickLaw_oscillation_tail {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) {K : ℕ} (hK : 0 < K) :
    stickLaw s (zero_lt_one.trans_le hs) (volume : Measure I) {D | ∃ t, 2 * ε <
        |scaledPath s D t - scaledPath s D (gridPoint K (blockIndex K t))|} ≤
      ENNReal.ofReal ((1536 / K + 3072 / s) / ε ^ 4 + 144 / s ^ 2) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (√s / ε)
  have hL0 : 0 < L := by
    have h1 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
    exact_mod_cast h1
  refine (measure_mono ?_).trans (stickLaw_cells_tail hs hε hK hL0)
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

end CovarianceLoss.UniformLoss
