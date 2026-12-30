import CovarianceLoss.GaussianInterval.VarianceClock









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

 
theorem measure_exists_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ → Ω → Prop} {c : ℝ≥0∞} (h : ∀ K, μ {ω | ∃ i ≤ K, p i ω} ≤ c) :
    μ {ω | ∃ i, p i ω} ≤ c := by
  have h1 : {ω | ∃ i, p i ω} = ⋃ K : ℕ, {ω | ∃ i ≤ K, p i ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i, le_rfl, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
  have h2 : Monotone fun K : ℕ => {ω | ∃ i ≤ K, p i ω} :=
    fun K L hKL ω ⟨i, hi, h3⟩ => ⟨i, hi.trans hKL, h3⟩
  rw [h1, h2.measure_iUnion]
  exact iSup_le h

section Row

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {D v : ℕ → Ω → ℝ} {T τ ε : ℝ}

namespace DifferenceRow

omit [IsProbabilityMeasure μ] in
theorem integrable_clock (h : DifferenceRow μ ℱ 1 D v) (k : ℕ) : Integrable (clock v k) μ :=
  h.integrable_sum_variance k

 
theorem integral_sq_step (h : DifferenceRow μ ℱ 1 D v) (k : ℕ) :
    ∫ ω, D k ω ^ 2 ∂μ = ∫ ω, v k ω ∂μ := by
  have h1 := (h.integral_mul_sq k (G := fun _ => 1) stronglyMeasurable_const (C := 1)
    (ae_of_all _ fun _ => by rw [abs_one])).2
  simpa only [one_mul] using h1

 
theorem from_step (h : DifferenceRow μ ℱ 1 D v) (K : ℕ) :
    DifferenceRow μ ℱ 1 (fun k ω => if K ≤ k then D k ω else 0)
      fun k ω => if K ≤ k then v k ω else 0 := by
  have h1 := h.weight (w := fun k _ => if K ≤ k then 1 else 0)
    (fun k => stronglyMeasurable_const) (Λ := 1) fun k ω => by
      split_ifs
      · rw [abs_one]
      · rw [abs_zero]
        exact zero_le_one
  simpa only [one_mul, ite_mul, zero_mul, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] using h1

omit [IsProbabilityMeasure μ] in
theorem sum_from_step (f : ℕ → ℝ) {K i : ℕ} (hi : K ≤ i) :
    ∑ j ∈ range i, (if K ≤ j then f j else 0) = ∑ j ∈ range i, f j - ∑ j ∈ range K, f j := by
  rw [← sum_range_add_sum_Ico _ hi, ← sum_range_add_sum_Ico f hi, add_sub_cancel_left,
    sum_eq_zero fun j hj => ite_eq_right (not_le.2 (mem_range.1 hj)), zero_add]
  exact sum_congr rfl fun j hj => ite_eq_left (mem_Ico.1 hj).1



theorem measure_tail_le (h : DifferenceRow μ ℱ 1 D v) (hT0 : 0 ≤ T)
    (hT : ∀ k, ∀ᵐ ω ∂μ, clock v k ω ≤ T) {K : ℕ}
    (hτ : ∀ i, ∫ ω, clock v i ω ∂μ - ∫ ω, clock v K ω ∂μ ≤ τ) (hε : 0 < ε) :
    μ {ω | ∃ i, K ≤ i ∧ ε ≤ |∑ j ∈ range i, D j ω - ∑ j ∈ range K, D j ω|} ≤
      ENNReal.ofReal ((8 * T + 3) * τ / ε ^ 4) := by
  have hW := h.from_step K
  refine measure_exists_le_of_forall fun L => ?_
  set K' := max K L
  have hK' : K ≤ K' := le_max_left _ _
  have hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K', (if K ≤ j then v j ω else 0) ≤ T := by
    filter_upwards [hT K', h.variance_nonneg] with ω h1 h2
    refine le_trans (sum_le_sum fun j _ => ?_) h1
    split_ifs
    · exact le_rfl
    · exact h2 j
  have h1 : ∫ ω, ∑ j ∈ range K', (if K ≤ j then v j ω else 0) ∂μ ≤ τ := by
    have h2 : (fun ω => ∑ j ∈ range K', (if K ≤ j then v j ω else 0)) =
        fun ω => clock v K' ω - clock v K ω :=
      funext fun ω => sum_from_step (fun j => v j ω) hK'
    rw [h2, integral_sub (h.integrable_clock _) (h.integrable_clock _)]
    exact hτ K'
  have h3 : ∑ k ∈ range K', ∫ ω, (if K ≤ k then D k ω else 0) ^ 4 ∂μ ≤ τ := by
    refine le_trans (sum_le_sum fun k _ => ?_) ((integral_finsetSum _ fun j _ =>
      hW.integrable_variance j).symm.le.trans h1)
    rw [← hW.integral_sq_step k]
    refine integral_mono_ae (hW.integrable_pow k 4) (hW.integrable_pow k 2) ?_
    filter_upwards [hW.bound k] with ω h4
    have h5 : (if K ≤ k then D k ω else 0) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h4
    calc (if K ≤ k then D k ω else 0) ^ 4 =
          (if K ≤ k then D k ω else 0) ^ 2 * (if K ≤ k then D k ω else 0) ^ 2 := by ring
      _ ≤ (if K ≤ k then D k ω else 0) ^ 2 * 1 := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = _ := mul_one _
  refine (measure_mono ?_).trans ((hW.measure_exists_le_abs_le hV hε).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))))
  · rintro ω ⟨i, hi, hKi, h4⟩
    refine ⟨i, hi.trans (le_max_right _ _), ?_⟩
    rwa [sum_from_step (fun j => D j ω) hKi]
  · have h4 := mul_le_mul_of_nonneg_left h1 hT0
    linarith

 
theorem measure_clock_tail_le (h : DifferenceRow μ ℱ 1 D v) {K : ℕ}
    (hτ : ∀ i, ∫ ω, clock v i ω ∂μ - ∫ ω, clock v K ω ∂μ ≤ τ) {x : ℝ} (hx : 0 < x) :
    μ {ω | ∃ i, K ≤ i ∧ x ≤ clock v i ω - clock v K ω} ≤ ENNReal.ofReal (τ / x) := by
  refine measure_exists_le_of_forall fun L => ?_
  set K' := max K L
  have hK' : K ≤ K' := le_max_left _ _
  have hi : Integrable (fun ω => clock v K' ω - clock v K ω) μ :=
    (h.integrable_clock _).sub (h.integrable_clock _)
  have h0 : 0 ≤ᵐ[μ] fun ω => clock v K' ω - clock v K ω := by
    filter_upwards [h.variance_nonneg] with ω h1
    exact sub_nonneg.2 (monotone_clock h1 hK')
  have h1 := mul_meas_ge_le_integral_of_nonneg h0 hi x
  rw [integral_sub (h.integrable_clock _) (h.integrable_clock _)] at h1
  have h2 : μ {ω | ∃ i ≤ L, K ≤ i ∧ x ≤ clock v i ω - clock v K ω} ≤
      μ {ω | x ≤ clock v K' ω - clock v K ω} := by
    refine measure_mono_ae ?_
    filter_upwards [h.variance_nonneg] with ω h3 h4
    obtain ⟨i, hi, -, h5⟩ := h4
    exact h5.trans (sub_le_sub_right (monotone_clock h3 (hi.trans (le_max_right _ _))) _)
  refine h2.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hx, mul_comm]
  exact h1.trans (hτ K')

 
theorem exists_small_tail (h : DifferenceRow μ ℱ 1 D v) (hT : ∀ k, ∀ᵐ ω ∂μ, clock v k ω ≤ T)
    (hτ : 0 < τ) : ∃ K, ∀ i, ∫ ω, clock v i ω ∂μ - ∫ ω, clock v K ω ∂μ ≤ τ := by
  have hb : BddAbove (Set.range fun k => ∫ ω, clock v k ω ∂μ) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact h.integral_sum_variance_le (hT k)
  obtain ⟨K, hK⟩ := exists_lt_of_lt_ciSup
    (sub_lt_self (⨆ k, ∫ ω, clock v k ω ∂μ) hτ)
  refine ⟨K, fun i => ?_⟩
  have h1 : ∫ ω, clock v i ω ∂μ ≤ ⨆ k, ∫ ω, clock v k ω ∂μ := le_ciSup hb i
  linarith

end DifferenceRow

end Row

section Sequence

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {D v : ∀ n, ℕ → Ω n → ℝ}
  {δ β : ℕ → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ}
  [StandardBorelSpace Ω'] [Nonempty Ω']

 
theorem eventually_exists_infinite_coupling
    (h : ∀ n, DifferenceRow (μ n) (ℱ n) 1 (D n) (v n))
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, ∀ᵐ ω ∂(μ n), ∀ k, v n k ω ≤ δ n)
    (hδ1 : Tendsto δ atTop (𝓝 0)) {T : ℕ} (hT : ∀ n k, ∀ᵐ ω ∂(μ n), clock (v n) k ω ≤ T)
    (hβ : ∀ n K, ∑ k ∈ range K, ∫ ω, |D n k ω| ^ 3 ∂(μ n) ≤ β n) (hβ1 : Tendsto β atTop (𝓝 0))
    (hB : IsNormalizedBrownian B P) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ π : Measure (Ω n × Ω'), IsProbabilityMeasure π ∧ π.fst = μ n ∧ π.snd = P ∧
      π {z | ∃ k, ε < |∑ i ∈ range k, D n i z.1 - B (clock (v n) k z.1).toNNReal z.2|} ≤
        ENNReal.ofReal ρ := by
  have := hB.isProbabilityMeasure
  have hn0 (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose K hK using fun n => (h n).exists_small_tail (hT n) (hn0 n)
  set e := ε / 3 with hedef
  have he : 0 < e := by positivity
  have hρ4 : (0 : ℝ) < ρ / 4 := by positivity
  have hosc := tendsto_measure_modulus (P := P) hB.measurable hB.continuous (T : ℝ≥0) he
  obtain ⟨M, hM⟩ := (hosc.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hρ4))).exists
  have hMp : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  have hβK : Tendsto (fun n => ∑ k ∈ range (K n), ∫ ω, |D n k ω| ^ 3 ∂(μ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => sum_nonneg fun k _ => integral_nonneg fun ω => by positivity)
      (fun n => hβ n (K n)) hβ1
  have hc := eventually_exists_clock_coupling h hδ0 hδ hδ1 (fun n => hT n (K n)) hβK hB he hρ4
  have l1 : Tendsto (fun n : ℕ => (8 * (T : ℝ) + 3) * (1 / ((n : ℝ) + 1)) / e ^ 4) atTop
      (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 * (T : ℝ) + 3)).div_const
      (e ^ 4)
    rwa [mul_zero, zero_div] at h1
  have l2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.div_const (1 / ((M : ℝ) + 1))
    rwa [zero_div] at h1
  filter_upwards [hc, l1.eventually (eventually_lt_nhds hρ4),
    l2.eventually (eventually_lt_nhds hρ4)]
    with n hn a1 a2
  obtain ⟨π, hπ, hπ1, hπ2, hπ3⟩ := hn
  refine ⟨π, hπ, hπ1, hπ2, ?_⟩
  let E1 : Set (Ω n × Ω') := {z | ∃ k ≤ K n, e <
    |∑ i ∈ range k, D n i z.1 - B (clock (v n) k z.1).toNNReal z.2|}
  let E2 : Set (Ω n × Ω') := {z | ∃ i, K n ≤ i ∧
    e ≤ |∑ j ∈ range i, D n j z.1 - ∑ j ∈ range (K n), D n j z.1|}
  let E3 : Set (Ω n × Ω') := {z | ∃ i, K n ≤ i ∧
    1 / ((M : ℝ) + 1) ≤ clock (v n) i z.1 - clock (v n) (K n) z.1}
  let E4 : Set (Ω n × Ω') := {z | ∃ s ≤ (T : ℝ≥0), ∃ t ≤ (T : ℝ≥0),
    dist s t ≤ 1 / ((M : ℝ) + 1) ∧ e < |B s z.2 - B t z.2|}
  have b2 : π E2 ≤ ENNReal.ofReal (ρ / 4) := by
    refine (Measure.le_map_apply (μ := π) measurable_fst.aemeasurable {ω : Ω n | ∃ i, K n ≤ i ∧
      e ≤ |∑ j ∈ range i, D n j ω - ∑ j ∈ range (K n), D n j ω|}).trans ?_
    change π.fst _ ≤ _
    rw [hπ1]
    exact ((h n).measure_tail_le (Nat.cast_nonneg T) (hT n) (hK n) he).trans
      (ENNReal.ofReal_le_ofReal a1.le)
  have b3 : π E3 ≤ ENNReal.ofReal (ρ / 4) := by
    refine (Measure.le_map_apply (μ := π) measurable_fst.aemeasurable {ω : Ω n | ∃ i, K n ≤ i ∧
      1 / ((M : ℝ) + 1) ≤ clock (v n) i ω - clock (v n) (K n) ω}).trans ?_
    change π.fst _ ≤ _
    rw [hπ1]
    exact ((h n).measure_clock_tail_le (hK n) hMp).trans (ENNReal.ofReal_le_ofReal a2.le)
  have b4 : π E4 ≤ ENNReal.ofReal (ρ / 4) := by
    refine (Measure.le_map_apply (μ := π) measurable_snd.aemeasurable {ω : Ω' |
      ∃ s ≤ (T : ℝ≥0), ∃ t ≤ (T : ℝ≥0), dist s t ≤ 1 / ((M : ℝ) + 1) ∧
        e < |B s ω - B t ω|}).trans ?_
    change π.snd _ ≤ _
    rw [hπ2]
    exact hM
  have hae : ∀ᵐ z ∂π, (∀ k, 0 ≤ v n k z.1) ∧ ∀ k, clock (v n) k z.1 ≤ T := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun ω => (∀ k, 0 ≤ v n k ω) ∧
      ∀ k, clock (v n) k ω ≤ T) measurable_fst.aemeasurable ?_
    change ∀ᵐ ω ∂π.fst, _
    rw [hπ1]
    filter_upwards [(h n).variance_nonneg, ae_all_iff.2 (hT n)] with ω h1 h2 using ⟨h1, h2⟩
  have hle : π {z | ∃ k, ε < |∑ i ∈ range k, D n i z.1 -
      B (clock (v n) k z.1).toNNReal z.2|} ≤ π (((E1 ∪ E2) ∪ E3) ∪ E4) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with z hz hbad
    by_contra hgood
    obtain ⟨k, hk1⟩ := hbad
    have hgood1 : z ∉ ((E1 ∪ E2) ∪ E3) ∪ E4 := hgood
    simp only [Set.mem_union, not_or] at hgood1
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hgood1
    have d1 (k : ℕ) (hk : k ≤ K n) :
        |∑ i ∈ range k, D n i z.1 - B (clock (v n) k z.1).toNNReal z.2| ≤ e :=
      not_lt.1 fun h6 => c1 ⟨k, hk, h6⟩
    rcases le_total k (K n) with hk | hk
    · have h6 := d1 k hk
      linarith
    have d2 : |∑ j ∈ range k, D n j z.1 - ∑ j ∈ range (K n), D n j z.1| < e :=
      not_le.1 fun h6 => c2 ⟨k, hk, h6⟩
    have d3 : clock (v n) k z.1 - clock (v n) (K n) z.1 < 1 / ((M : ℝ) + 1) :=
      not_le.1 fun h6 => c3 ⟨k, hk, h6⟩
    have p1 := clock_nonneg hz.1 k
    have p2 := clock_nonneg hz.1 (K n)
    have p3 : clock (v n) (K n) z.1 ≤ clock (v n) k z.1 := monotone_clock hz.1 hk
    have hcT (j : ℕ) : (clock (v n) j z.1).toNNReal ≤ (T : ℝ≥0) := by
      rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
      exact hz.2 j
    have d4 : |B (clock (v n) (K n) z.1).toNNReal z.2 - B (clock (v n) k z.1).toNNReal z.2| ≤
        e := by
      refine not_lt.1 fun h6 => c4 ⟨_, hcT (K n), _, hcT k, ?_, h6⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal _ p1, Real.coe_toNNReal _ p2, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 p3)]
      exact d3.le
    have d5 := d1 (K n) le_rfl
    have h7 : ∑ i ∈ range k, D n i z.1 - B (clock (v n) k z.1).toNNReal z.2 =
        (∑ j ∈ range k, D n j z.1 - ∑ j ∈ range (K n), D n j z.1) +
          (∑ i ∈ range (K n), D n i z.1 - B (clock (v n) (K n) z.1).toNNReal z.2) +
            (B (clock (v n) (K n) z.1).toNNReal z.2 - B (clock (v n) k z.1).toNNReal z.2) := by
      ring
    rw [h7] at hk1
    have h8 := abs_add_three (∑ j ∈ range k, D n j z.1 - ∑ j ∈ range (K n), D n j z.1)
      (∑ i ∈ range (K n), D n i z.1 - B (clock (v n) (K n) z.1).toNNReal z.2)
      (B (clock (v n) (K n) z.1).toNNReal z.2 - B (clock (v n) k z.1).toNNReal z.2)
    linarith
  refine hle.trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hπ3 b2)) b3)) b4).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add hρ4.le hρ4.le, ← ENNReal.ofReal_add (by positivity) hρ4.le,
    ← ENNReal.ofReal_add (by positivity) hρ4.le]
  congr 1
  ring

end Sequence

end CovarianceLoss.GaussianInterval
