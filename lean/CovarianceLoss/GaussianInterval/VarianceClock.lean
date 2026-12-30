import CovarianceLoss.GaussianInterval.BlockCoupling










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal




theorem abs_sum_sub_le_of_blocks {a d g y z : ℕ → ℝ} {b : ℝ → ℝ} {η δ ε : ℝ} {K N : ℕ}
    (ha : Monotone a) (h0 : a 0 = 0) (hδ : ∀ i, a (i + 1) ≤ a i + δ) (hη : 0 < η) (hδ0 : 0 ≤ δ)
    (hN : a K < N * η)
    (hy : ∀ j < N, y j = ∑ i ∈ range K, inBlock η j (a (i + 1)) * d i +
      √(η + δ - ∑ i ∈ range K, inBlock η j (a (i + 1)) * (a (i + 1) - a i)) * g j)
    (h1 : √(2 * δ) * ∑ j ∈ range N, |g j| ≤ ε)
    (h2 : ∀ j < N, ∀ i ≤ K, |∑ l ∈ range i, inBlock η j (a (l + 1)) * d l| ≤ ε)
    (h3 : ∑ j ∈ range N, |y j - z j| ≤ ε)
    (hz : ∀ j < N, z j = b (((j + 1 : ℕ) : ℝ) * η) - b (j * η)) (hb : b 0 = 0)
    (h4 : ∀ s, 0 ≤ s → ∀ t, s ≤ t → t ≤ s + η → t ≤ N * η → |b t - b s| ≤ ε) {k : ℕ} (hk : k ≤ K) :
    |∑ i ∈ range k, d i - b (a k)| ≤ 4 * ε := by
  have hak : 0 ≤ a k := by
    rw [← h0]
    exact ha (Nat.zero_le k)
  set J := ⌊a k / η⌋₊
  have hJ1 : J * η ≤ a k := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg hak hη.le))
  have hJ2 : a k < (J + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
  have haN : a k < N * η := (ha hk).trans_lt hN
  have hJN : J < N := (Nat.floor_lt (div_nonneg hak hη.le)).2 ((div_lt_iff₀ hη).2 haN)
  have hsub : range J ⊆ range N := range_mono hJN.le
  set S : ℕ → ℝ := fun j => ∑ i ∈ range K, inBlock η j (a (i + 1)) * d i
  have e1 : ∑ j ∈ range J, z j = b (J * η) := by
    rw [sum_congr rfl fun j hj => hz j ((mem_range.1 hj).trans hJN),
      sum_range_sub fun j : ℕ => b ((j : ℝ) * η), Nat.cast_zero, zero_mul, hb, sub_zero]
  have e2 : |∑ j ∈ range J, (S j - y j)| ≤ ε := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h1)
    rw [mul_sum]
    refine (sum_le_sum fun j hj => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity)
    have hj1 := mem_range.1 hj
    have h5 : ((j : ℝ) + 1) * η ≤ a K := by
      refine le_trans ?_ (hJ1.trans (ha hk))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) hη.le
    have h6 := le_sum_block ha h0 hδ hη hδ0 h5
    rw [hy j (hj1.trans hJN), ← sub_sub, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg _)
  have e3 : |∑ j ∈ range J, (y j - z j)| ≤ ε :=
    (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => abs_nonneg _).trans h3)
  have e4 := h2 J hJN k hk
  have e5 : |b (a k) - b (J * η)| ≤ ε :=
    h4 _ (by positivity) _ hJ1 (by linarith) haN.le
  have e6 : ∑ i ∈ range k, d i - b (a k) = ∑ j ∈ range J, (S j - y j) +
      ∑ j ∈ range J, (y j - z j) + ∑ i ∈ range k, inBlock η J (a (i + 1)) * d i -
        (b (a k) - b (J * η)) := by
    rw [sum_eq_blocks ha h0 hη d hk hJ1 hJ2, sum_sub_distrib, sum_sub_distrib, ← e1]
    ring
  rw [e6]
  refine (abs_sub _ _).trans ?_
  have e7 := abs_add_three (∑ j ∈ range J, (S j - y j)) (∑ j ∈ range J, (y j - z j))
    (∑ i ∈ range k, inBlock η J (a (i + 1)) * d i)
  linarith

section Row

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {D v : ℕ → Ω → ℝ} {η δ ε : ℝ}

 
theorem DifferenceRow.measure_block_max_le (h : DifferenceRow μ ℱ 1 D v) (hη : 0 < η)
    (hδ0 : 0 ≤ δ) (hδ : ∀ᵐ ω ∂μ, ∀ k, v k ω ≤ δ) (K j : ℕ) (hε : 0 < ε) :
    μ {ω | ∃ i ≤ K, ε ≤ |blockSum η v D j i ω|} ≤
      ENNReal.ofReal ((8 * ((η + δ) * (η + δ)) + 3 * ∑ k ∈ range K, ∫ ω, |D k ω| ^ 3 ∂μ) /
        ε ^ 4) := by
  have hb := h.block η j
  have hV : ∀ᵐ ω ∂μ, ∑ i ∈ range K, inBlock η j (clock v (i + 1) ω) * v i ω ≤ η + δ := by
    filter_upwards [h.variance_nonneg, hδ] with ω h1 h2
    refine le_trans (le_of_eq ?_) (sum_block_le (monotone_clock h1) (fun i => by
      rw [clock_succ]
      exact add_le_add_right (h2 i) _) hη hδ0 K j)
    exact sum_congr rfl fun i _ => by rw [clock_succ, add_sub_cancel_left]
  refine (hb.measure_exists_le_abs_le hV hε).trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
    exact hb.integral_sum_variance_le hV
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num)
    refine (hb.integral_pow_four_le_cube k).trans (integral_mono (hb.integrable_abs_pow k 3)
      (h.integrable_abs_pow k 3) fun ω => ?_)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) abs_inBlock_le_one

end Row

section Path

variable {Ω Ω' : Type*} {D v : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω' → ℝ} {ω : Ω} {ω' : Ω'} {η : ℝ≥0}
  {δ e : ℝ} {K N : ℕ} {g : Fin N → ℝ}

 
theorem abs_sum_sub_clock_le (hv : ∀ k, 0 ≤ v k ω) (hδ : ∀ k, v k ω ≤ δ) (hη : 0 < η)
    (hδ0 : 0 ≤ δ) (hN : clock v K ω < N * η) (h1 : √(2 * δ) * ∑ j, |g j| ≤ e)
    (h2 : ∀ j < N, ∀ i ≤ K, |blockSum η v D j i ω| ≤ e)
    (h3 : N * dist (filled η δ v D K N (ω, g)) (gridIncrement B η N ω') ≤ e) (hb : B 0 ω' = 0)
    (h4 : ∀ s ≤ (N : ℝ≥0) * η, ∀ t ≤ (N : ℝ≥0) * η, dist s t ≤ η → |B s ω' - B t ω'| ≤ e)
    {k : ℕ} (hk : k ≤ K) :
    |∑ i ∈ range k, D i ω - B (clock v k ω).toNNReal ω'| ≤ 4 * e := by
  let g' : ℕ → ℝ := fun j => if hj : j < N then g ⟨j, hj⟩ else 0
  have hg (j : Fin N) : g' j = g j := dite_eq_left j.2
  let y : ℕ → ℝ := fun j => blockSum η v D j K ω + √(η + δ - blockSum η v v j K ω) * g' j
  let z : ℕ → ℝ := fun j => B (((j + 1 : ℕ) : ℝ≥0) * η) ω' - B ((j : ℝ≥0) * η) ω'
  have hc (j : ℕ) : ((j : ℝ) * (η : ℝ)).toNNReal = (j : ℝ≥0) * η := by
    have h5 : (j : ℝ) * (η : ℝ) = (((j : ℝ≥0) * η : ℝ≥0) : ℝ) := by push_cast; rfl
    rw [h5, Real.toNNReal_coe]
  refine abs_sum_sub_le_of_blocks (a := fun k => clock v k ω) (d := fun i => D i ω) (g := g')
    (y := y) (z := z) (b := fun t => B t.toNNReal ω') (η := η) (δ := δ) (N := N)
    (monotone_clock hv) (clock_zero v ω) (fun i => ?_) (NNReal.coe_pos.2 hη) hδ0 hN
    (fun j _ => ?_) ?_ h2 ?_ (fun j _ => ?_) ?_ (fun s hs t hst ht htN => ?_) hk
  · rw [clock_succ]
    exact add_le_add_right (hδ i) _
  · simp only [clock_succ, add_sub_cancel_left]
    simp only [y, blockSum, clock_succ]
  · rw [sum_range]
    simpa only [hg] using h1
  · rw [sum_range]
    refine le_trans ?_ h3
    have h5 (j : Fin N) : |y j - z j| ≤
        dist (filled η δ v D K N (ω, g)) (gridIncrement B η N ω') := by
      have h6 := dist_le_pi_dist (filled η δ v D K N (ω, g)) (gridIncrement B η N ω') j
      rw [Real.dist_eq] at h6
      simp only [y, hg]
      exact h6
    refine (sum_le_sum fun j _ => h5 j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · simp only [z, hc]
  · simp only [Real.toNNReal_zero, hb]
  · have ht0 := hs.trans hst
    have h5 : ((N : ℝ) * (η : ℝ)).toNNReal = (N : ℝ≥0) * η := hc N
    rw [abs_sub_comm]
    refine h4 _ ?_ _ ?_ ?_
    · rw [← h5]
      exact Real.toNNReal_le_toNNReal (hst.trans htN)
    · rw [← h5]
      exact Real.toNNReal_le_toNNReal htN
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht0, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hst)]
      linarith

end Path

section Single

variable {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {D v : ℕ → Ω → ℝ} [MeasurableSpace Ω'] {P : Measure Ω'}
  {B : ℝ≥0 → Ω' → ℝ} {δ e T : ℝ} {η : ℝ≥0} {K N : ℕ}

omit [IsProbabilityMeasure μ] in
theorem IsNormalizedBrownian.measurable_clock_deviation (hB : IsNormalizedBrownian B P)
    (h : DifferenceRow μ ℱ 1 D v) (k : ℕ) :
    Measurable fun z : Ω × Ω' => ∑ i ∈ range k, D i z.1 - B (clock v k z.1).toNNReal z.2 := by
  have h1 : Measurable fun p : ℝ≥0 × Ω' => B p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable hB.continuous hB.measurable
  exact ((Finset.measurable_fun_sum _ fun i _ => h.measurable i).comp measurable_fst).sub
    (h1.comp (((h.measurable_clock k).comp measurable_fst).real_toNNReal.prodMk measurable_snd))

omit [IsProbabilityMeasure μ] in
theorem IsNormalizedBrownian.measurableSet_clock_deviation (hB : IsNormalizedBrownian B P)
    (h : DifferenceRow μ ℱ 1 D v) (K : ℕ) (ε : ℝ) :
    MeasurableSet {z : Ω × Ω' | ∃ k ≤ K, ε <
      |∑ i ∈ range k, D i z.1 - B (clock v k z.1).toNNReal z.2|} := by
  have h1 : {z : Ω × Ω' | ∃ k ≤ K, ε <
      |∑ i ∈ range k, D i z.1 - B (clock v k z.1).toNNReal z.2|} =
        ⋃ (k : ℕ) (_ : k ≤ K), {z | ε <
          |∑ i ∈ range k, D i z.1 - B (clock v k z.1).toNNReal z.2|} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [h1]
  exact .iUnion fun k => .iUnion fun _ => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hB.measurable_clock_deviation h k))




theorem DifferenceRow.measure_deviation_le (h : DifferenceRow μ ℱ 1 D v) (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ ω ∂μ, ∀ k, v k ω ≤ δ) (hT : ∀ᵐ ω ∂μ, clock v K ω ≤ T)
    (hB : IsNormalizedBrownian B P) (hη : 0 < η) (hN : T < N * η) (hN0 : 0 < N) (he : 0 < e)
    {π : Measure ((Ω × (Fin N → ℝ)) × Ω')}
    (hπ1 : π.fst = μ.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) (hπ2 : π.snd = P) :
    π {z | ∃ k ≤ K, 4 * e < |∑ i ∈ range k, D i z.1.1 - B (clock v k z.1.1).toNNReal z.2|} ≤
      (((Measure.pi fun _ : Fin N => gaussianReal 0 1) {g | e < √(2 * δ) * ∑ j, |g j|} +
        ENNReal.ofReal (N * ((8 * ((η + δ) * (η + δ)) +
          3 * ∑ k ∈ range K, ∫ ω, |D k ω| ^ 3 ∂μ) / e ^ 4))) +
        π {z | e / N < dist (filled η δ v D K N z.1) (gridIncrement B η N z.2)}) +
      P {ω | ∃ s ≤ (N : ℝ≥0) * η, ∃ t ≤ (N : ℝ≥0) * η, dist s t ≤ η ∧ e < |B s ω - B t ω|} := by
  have hηp : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hπ11 : π.map (fun z : (Ω × (Fin N → ℝ)) × Ω' => z.1.1) = μ := by
    have h1 : (fun z : (Ω × (Fin N → ℝ)) × Ω' => z.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [h1, ← Measure.map_map measurable_fst measurable_fst]
    change π.fst.fst = μ
    rw [hπ1, Measure.fst_prod]
  have hπ12 : π.map (fun z : (Ω × (Fin N → ℝ)) × Ω' => z.1.2) =
      Measure.pi fun _ : Fin N => gaussianReal 0 1 := by
    have h1 : (fun z : (Ω × (Fin N → ℝ)) × Ω' => z.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [h1, ← Measure.map_map measurable_snd measurable_fst]
    change π.fst.snd = _
    rw [hπ1, Measure.snd_prod]
  have hm1 : Measurable fun z : (Ω × (Fin N → ℝ)) × Ω' => z.1.1 := by fun_prop
  have hm2 : Measurable fun z : (Ω × (Fin N → ℝ)) × Ω' => z.1.2 := by fun_prop
  let E1 : Set ((Ω × (Fin N → ℝ)) × Ω') := {z | e < √(2 * δ) * ∑ j, |z.1.2 j|}
  let E2 : Set ((Ω × (Fin N → ℝ)) × Ω') :=
    ⋃ j ∈ range N, {z | ∃ i ≤ K, e ≤ |blockSum η v D j i z.1.1|}
  let E3 : Set ((Ω × (Fin N → ℝ)) × Ω') :=
    {z | e / N < dist (filled η δ v D K N z.1) (gridIncrement B η N z.2)}
  let E4 : Set ((Ω × (Fin N → ℝ)) × Ω') := {z | ∃ s ≤ (N : ℝ≥0) * η, ∃ t ≤ (N : ℝ≥0) * η,
    dist s t ≤ η ∧ e < |B s z.2 - B t z.2|}
  have b1 : π E1 ≤ (Measure.pi fun _ : Fin N => gaussianReal 0 1)
      {g | e < √(2 * δ) * ∑ j, |g j|} := by
    rw [← hπ12]
    exact Measure.le_map_apply (μ := π) hm2.aemeasurable
      {g : Fin N → ℝ | e < √(2 * δ) * ∑ j, |g j|}
  have b2 : π E2 ≤ ENNReal.ofReal (N * ((8 * ((η + δ) * (η + δ)) +
      3 * ∑ k ∈ range K, ∫ ω, |D k ω| ^ 3 ∂μ) / e ^ 4)) := by
    have h1 (j : ℕ) : π {z | ∃ i ≤ K, e ≤ |blockSum η v D j i z.1.1|} ≤
        ENNReal.ofReal ((8 * ((η + δ) * (η + δ)) +
          3 * ∑ k ∈ range K, ∫ ω, |D k ω| ^ 3 ∂μ) / e ^ 4) := by
      refine le_trans ?_ (h.measure_block_max_le hηp hδ0 hδ K j he)
      conv_rhs => rw [← hπ11]
      exact Measure.le_map_apply (μ := π) hm1.aemeasurable
        {ω : Ω | ∃ i ≤ K, e ≤ |blockSum η v D j i ω|}
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => h1 j).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have b4 : π E4 ≤ P {ω | ∃ s ≤ (N : ℝ≥0) * η, ∃ t ≤ (N : ℝ≥0) * η,
      dist s t ≤ η ∧ e < |B s ω - B t ω|} := by
    rw [← hπ2]
    exact Measure.le_map_apply (μ := π) measurable_snd.aemeasurable
      {ω : Ω' | ∃ s ≤ (N : ℝ≥0) * η, ∃ t ≤ (N : ℝ≥0) * η, dist s t ≤ η ∧ e < |B s ω - B t ω|}
  have hae : ∀ᵐ z ∂π, (∀ k, 0 ≤ v k z.1.1) ∧ (∀ k, v k z.1.1 ≤ δ) ∧ clock v K z.1.1 ≤ T := by
    refine ae_of_ae_map (p := fun ω => (∀ k, 0 ≤ v k ω) ∧ (∀ k, v k ω ≤ δ) ∧ clock v K ω ≤ T)
      hm1.aemeasurable ?_
    rw [hπ11]
    filter_upwards [h.variance_nonneg, hδ, hT] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hle : π {z | ∃ k ≤ K, 4 * e < |∑ i ∈ range k, D i z.1.1 -
      B (clock v k z.1.1).toNNReal z.2|} ≤ π (((E1 ∪ E2) ∪ E3) ∪ E4) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with z hz hbad
    by_contra hgood
    obtain ⟨k, hk, hk1⟩ := hbad
    have hgood1 : z ∉ ((E1 ∪ E2) ∪ E3) ∪ E4 := hgood
    simp only [Set.mem_union, not_or] at hgood1
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hgood1
    refine absurd hk1 (not_lt.2 ?_)
    refine abs_sum_sub_clock_le (g := z.1.2) hz.1 hz.2.1 hη hδ0 (hz.2.2.trans_lt hN)
      (not_lt.1 c1) (fun j hj i hi => ?_) ?_ (hB.zero _) (fun s hs t ht hst => ?_) hk
    · by_contra h6
      exact c2 (Set.mem_biUnion (mem_range.2 hj) ⟨i, hi, (not_le.1 h6).le⟩)
    · have h6 : ¬e / N < dist (filled η δ v D K N z.1) (gridIncrement B η N z.2) := c3
      rw [not_lt, le_div_iff₀ hNp, mul_comm] at h6
      exact h6
    · by_contra h6
      exact c4 ⟨s, hs, t, ht, hst, not_le.1 h6⟩
  exact hle.trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add b1 b2)) le_rfl)) b4))

end Single

section Sequence

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {D v : ∀ n, ℕ → Ω n → ℝ}
  {K : ℕ → ℕ} {δ : ℕ → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  {B : ℝ≥0 → Ω' → ℝ}

 
theorem tendsto_measure_mul_gt {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
    {X : A → ℝ} (hX : Measurable X) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => ν {x | e < c n * X x}) atTop (𝓝 0) := by
  have h1 : TendstoInMeasure ν (fun n x => c n * X x) atTop fun _ => 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hX.const_mul (c n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using hc.mul_const (X x))
  rw [tendstoInMeasure_iff_norm] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 e he) (fun _ => zero_le)
    fun n => measure_mono fun x hx => ?_
  change e ≤ ‖c n * X x - 0‖
  rw [sub_zero]
  exact (le_of_lt hx).trans (Real.le_norm_self _)

variable [StandardBorelSpace Ω'] [Nonempty Ω']



theorem eventually_exists_clock_coupling (h : ∀ n, DifferenceRow (μ n) (ℱ n) 1 (D n) (v n))
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, ∀ᵐ ω ∂(μ n), ∀ k, v n k ω ≤ δ n)
    (hδ1 : Tendsto δ atTop (𝓝 0)) {T : ℕ} (hT : ∀ n, ∀ᵐ ω ∂(μ n), clock (v n) (K n) ω ≤ T)
    (hβ : Tendsto (fun n => ∑ k ∈ range (K n), ∫ ω, |D n k ω| ^ 3 ∂(μ n)) atTop (𝓝 0))
    (hB : IsNormalizedBrownian B P) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ π : Measure (Ω n × Ω'), IsProbabilityMeasure π ∧ π.fst = μ n ∧ π.snd = P ∧
      π {z | ∃ k ≤ K n, ε < |∑ i ∈ range k, D n i z.1 -
        B (clock (v n) k z.1).toNNReal z.2|} ≤ ENNReal.ofReal ρ := by
  have := hB.isProbabilityMeasure
  set e := ε / 4
  have he : 0 < e := by positivity
  have hρ4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ρ / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hosc := tendsto_measure_modulus (P := P) hB.measurable hB.continuous ((T : ℝ≥0) + 1) he
  have hlim : Tendsto (fun M : ℕ => 8 * ((T : ℝ) + 1) / e ^ 4 * (1 / ((M : ℝ) + 1))) atTop
      (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 * ((T : ℝ) + 1) / e ^ 4)
    rwa [mul_zero] at h1
  obtain ⟨M, hM1, hM2⟩ := ((hosc.eventually (eventually_le_nhds hρ4)).and
    (hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < ρ / 4 by positivity)))).exists
  set η : ℝ≥0 := 1 / ((M : ℝ≥0) + 1) with hηdef
  have hη : 0 < η := by positivity
  have hηr : (η : ℝ) = 1 / ((M : ℝ) + 1) := by
    rw [hηdef]
    push_cast
    rfl
  have hη1 : (η : ℝ) ≤ 1 := by
    rw [hηr, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hηp : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  set N := T * (M + 1) + 1 with hNdef
  have hNp : (0 : ℝ) < N := by positivity
  have hNη : (N : ℝ) * η = T + η := by
    rw [hηr, hNdef]
    push_cast
    field_simp
  have hN1 : (N : ℝ≥0) * η ≤ T + 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hNη]
    linarith
  obtain ⟨π, hπ, hπ1, hπ2, hπ3⟩ := exists_block_couplings h hδ0 hδ hδ1 hT hβ hB hη N
    (div_pos he hNp)
  have hE1 : Tendsto (fun n => (Measure.pi fun _ : Fin N => gaussianReal 0 1)
      {g | e < √(2 * δ n) * ∑ j, |g j|}) atTop (𝓝 0) := by
    refine tendsto_measure_mul_gt (Finset.measurable_fun_sum _ fun j _ =>
      continuous_abs.measurable.comp (measurable_pi_apply j)) ?_ he
    have h1 := (Real.continuous_sqrt.tendsto (2 * 0)).comp (hδ1.const_mul 2)
    rwa [mul_zero, Real.sqrt_zero] at h1
  have hE2 : Tendsto (fun n => (N : ℝ) * ((8 * ((η + δ n) * (η + δ n)) +
      3 * ∑ k ∈ range (K n), ∫ ω, |D n k ω| ^ 3 ∂(μ n)) / e ^ 4)) atTop
        (𝓝 ((N : ℝ) * ((8 * ((η + 0) * (η + 0)) + 3 * 0) / e ^ 4))) := by
    have h1 := hδ1.const_add (η : ℝ)
    exact ((((h1.mul h1).const_mul 8).add (hβ.const_mul 3)).div_const _).const_mul _
  have hE2' : (N : ℝ) * ((8 * ((η + 0) * (η + 0)) + 3 * 0) / e ^ 4) < ρ / 4 := by
    refine lt_of_le_of_lt ?_ hM2
    have h1 : (N : ℝ) * ((8 * ((η + 0) * (η + 0)) + 3 * 0) / e ^ 4) =
        8 * (N * η) / e ^ 4 * η := by ring
    rw [h1, hNη, ← hηr]
    have h2 : 8 * ((T : ℝ) + η) / e ^ 4 ≤ 8 * ((T : ℝ) + 1) / e ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 hηp.le
  filter_upwards [hE1.eventually (eventually_le_nhds hρ4),
    hE2.eventually (eventually_lt_nhds hE2'), hπ3.eventually (eventually_le_nhds hρ4)]
    with n a1 a2 a3
  have hf : Measurable fun z : (Ω n × (Fin N → ℝ)) × Ω' => (z.1.1, z.2) := by fun_prop
  refine ⟨(π n).map fun z => (z.1.1, z.2),
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 (hπ n), ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hf]
    have h1 : Prod.fst ∘ (fun z : (Ω n × (Fin N → ℝ)) × Ω' => (z.1.1, z.2)) =
        Prod.fst ∘ Prod.fst := rfl
    rw [h1, ← Measure.map_map measurable_fst measurable_fst]
    change (π n).fst.fst = μ n
    rw [hπ1 n, Measure.fst_prod]
  · rw [Measure.snd, Measure.map_map measurable_snd hf]
    exact hπ2 n
  rw [Measure.map_apply hf (hB.measurableSet_clock_deviation (h n) (K n) ε)]
  have h5 : 4 * e = ε := by
    simp only [e]
    ring
  have b := (h n).measure_deviation_le (hδ0 n) (hδ n) (hT n) hB hη (by rw [hNη]; linarith)
    (Nat.succ_pos _) he (hπ1 n) (hπ2 n)
  rw [h5] at b
  have b4 : P {ω | ∃ s ≤ (N : ℝ≥0) * η, ∃ t ≤ (N : ℝ≥0) * η, dist s t ≤ η ∧
      e < |B s ω - B t ω|} ≤ ENNReal.ofReal (ρ / 4) := by
    refine (measure_mono ?_).trans hM1
    rintro ω ⟨s, hs, t, ht, hst, h6⟩
    refine ⟨s, hs.trans hN1, t, ht.trans hN1, ?_, h6⟩
    rwa [← hηr]
  refine b.trans ((add_le_add (add_le_add (add_le_add a1 (ENNReal.ofReal_le_ofReal a2.le)) a3)
    b4).trans (le_of_eq ?_))
  have h4 : (0 : ℝ) ≤ ρ / 4 := by positivity
  rw [← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_add (by positivity) h4,
    ← ENNReal.ofReal_add (by positivity) h4]
  congr 1
  ring

end Sequence

end CovarianceLoss.GaussianInterval
