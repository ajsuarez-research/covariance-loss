import CovarianceLoss.ExceedanceLimit.OccupationTimes
import CovarianceLoss.ExceedanceLimit.PartialSums




















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Relation

 
def IsLevelRelation (r : ℝ → ℝ → Prop) : Prop := r = (· < ·) ∨ r = (· ≤ ·)

namespace IsLevelRelation

variable {r : ℝ → ℝ → Prop} (hr : IsLevelRelation r)

include hr

theorem mul_iff {c : ℝ} (hc : 0 < c) (a b : ℝ) : r (c * a) (c * b) ↔ r a b := by
  rcases hr with rfl | rfl
  · exact mul_lt_mul_iff_right₀ hc
  · exact mul_le_mul_iff_right₀ hc

theorem zero_sub_iff (a b : ℝ) : r 0 (b - a) ↔ r a b := by
  rcases hr with rfl | rfl
  · exact sub_pos
  · exact sub_nonneg

theorem measurableSet : MeasurableSet {q : ℝ × ℝ | r q.1 q.2} := by
  rcases hr with rfl | rfl
  · exact measurableSet_lt measurable_fst measurable_snd
  · exact measurableSet_le measurable_fst measurable_snd

theorem le {a b : ℝ} (h : r a b) : a ≤ b := by
  rcases hr with rfl | rfl
  · exact le_of_lt h
  · exact h

theorem of_lt {a b : ℝ} (h : a < b) : r a b := by
  rcases hr with rfl | rfl
  · exact h
  · exact le_of_lt h

 
theorem frontier_subset (k : ℕ) :
    frontier {u : Fin k → ℝ | ∀ j, r 0 (u j)} ⊆ {u | ∃ j, u j = 0} := by
  intro u hu
  by_contra hcon
  have h0 : {v : Fin k → ℝ | ∀ j, r 0 (v j)} ⊆ Set.Ici 0 :=
    fun v hv => Pi.le_def.2 fun j => hr.le (hv j)
  have h1 : u ∈ Set.Ici (0 : Fin k → ℝ) := closure_minimal h0 isClosed_Ici hu.1
  have h2 : IsOpen {v : Fin k → ℝ | ∀ j, 0 < v j} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have h3 : {v : Fin k → ℝ | ∀ j, 0 < v j} ⊆ {v | ∀ j, r 0 (v j)} :=
    fun v hv j => hr.of_lt (hv j)
  exact hu.2 (mem_interior.2 ⟨_, h3, h2, fun j => lt_of_le_of_ne (h1 j) fun h =>
    hcon ⟨j, h.symm⟩⟩)

end IsLevelRelation

end Relation

section Count

theorem measureReal_count_eq_ncard (A : Set ℕ) : Measure.count.real A = A.ncard := by
  rcases A.finite_or_infinite with h | h
  · rw [measureReal_def, Measure.count_apply_finite A h, ENNReal.toReal_natCast,
      Set.ncard_eq_toFinset_card A h]
  · rw [measureReal_def, Measure.count_apply_infinite h, h.ncard, ENNReal.toReal_top, Nat.cast_zero]

 
theorem volume_ceil_mem {t : ℝ} (ht : 0 < t) {A : Set ℕ} (h0 : 0 ∉ A) :
    volume (Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A}) = ENNReal.ofReal t * Measure.count A := by
  have hm : MeasurableSet {x : ℝ | ⌈x / t⌉₊ ∈ A} :=
    (Nat.measurable_ceil.comp (measurable_id.div_const t)) (MeasurableSet.of_discrete (s := A))
  have h1 := lintegral_comp_ceil ht (A.indicator 1)
  have h2 : (fun x : ℝ => A.indicator (1 : ℕ → ℝ≥0∞) ⌈x / t⌉₊) =
      {x : ℝ | ⌈x / t⌉₊ ∈ A}.indicator 1 := rfl
  have h3 : ∑' n, A.indicator (1 : ℕ → ℝ≥0∞) (n + 1) = Measure.count A := by
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := A)), lintegral_count,
      tsum_eq_zero_add' (f := A.indicator (1 : ℕ → ℝ≥0∞)) CompleteLattice.summable,
      Set.indicator_of_notMem h0, zero_add]
  rw [h2, lintegral_indicator_one hm, h3, Measure.restrict_apply hm] at h1
  rw [Set.inter_comm, h1]




theorem abs_mul_ncard_sub_volume_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (E : ℕ → Prop) :
    |t * ({n : ℕ | 1 ≤ n ∧ a / t ≤ n ∧ E n}.ncard : ℝ) -
      volume.real (Set.Ioi a ∩ {x | E ⌈x / t⌉₊})| ≤ t := by
  set A := {n : ℕ | 1 ≤ n ∧ a / t ≤ n ∧ E n} with hA
  have h0 : 0 ∉ A := fun h => absurd h.1 (by simp)
  have h1 : t * (A.ncard : ℝ) = volume.real (Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A}) := by
    rw [measureReal_def, volume_ceil_mem ht h0, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
      ← measureReal_def, measureReal_count_eq_ncard]
  have h2 : Set.Ioi a ∩ {x | E ⌈x / t⌉₊} ⊆ Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A} := by
    rintro x ⟨hx, hE⟩
    have hx' : a < x := hx
    have hx0 : 0 < x := ha.trans_lt hx'
    exact ⟨hx0, Nat.ceil_pos.2 (div_pos hx0 ht),
      (div_le_div_of_nonneg_right hx'.le ht.le).trans (Nat.le_ceil _), hE⟩
  have h3 : Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A} ⊆
      Set.Ioi a ∩ {x | E ⌈x / t⌉₊} ∪ Set.Ioc (a - t) a := by
    rintro x ⟨hx, -, h4, hE⟩
    have hx' : 0 < x := hx
    rcases lt_or_ge a x with h5 | h5
    · exact Or.inl ⟨h5, hE⟩
    · refine Or.inr ⟨?_, h5⟩
      have h6 := h4.trans_lt (Nat.ceil_lt_add_one (div_nonneg hx'.le ht.le))
      rw [div_add_one ht.ne', div_lt_div_iff_of_pos_right ht] at h6
      linarith
  have h4 : volume (Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A}) ≤
      volume (Set.Ioi a ∩ {x | E ⌈x / t⌉₊}) + ENNReal.ofReal t := by
    refine (measure_mono h3).trans ((measure_union_le _ _).trans_eq ?_)
    rw [Real.volume_Ioc, sub_sub_cancel]
  rw [h1, measureReal_def, measureReal_def]
  by_cases h5 : volume (Set.Ioi a ∩ {x | E ⌈x / t⌉₊}) = ∞
  · rw [h5, top_le_iff.1 (h5.symm.trans_le (measure_mono h2)), sub_self, abs_zero]
    exact ht.le
  · have h6 : volume (Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A}) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h5, ENNReal.ofReal_ne_top⟩) h4
    have h7 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h5, ENNReal.ofReal_ne_top⟩) h4
    rw [ENNReal.toReal_add h5 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le] at h7
    rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono h6 (measure_mono h2)))]
    linarith

end Count

section Limit

variable {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H} {p : Seminorm ℝ H} {err : ℕ → Ω → H} {r : ℝ → ℝ → Prop}
  {a : ℝ}



noncomputable def timeOutside (p : Seminorm ℝ H) (B : ℝ≥0 → Ω' → H) (a : ℝ) (ω : Ω') : ℝ :=
  volume.real (Set.Ioi a ∩ {x | x < p (B x.toNNReal ω)})




def HasPathLimit [SecondCountableTopology H] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (err : ℕ → Ω → H) (ν : Measure Ω') [IsProbabilityMeasure ν] (B : ℝ≥0 → Ω' → H) : Prop :=
  ∀ (k : ℕ) (x : Fin k → ℝ), Monotone x → (∀ j, 0 < x j) →
    TendstoInDistribution
      (fun (t : ℝ) ω (j : Fin k) => (√t * (⌈x j / t⌉₊ : ℝ)) • err ⌈x j / t⌉₊ ω) (𝓝[>] 0)
      (fun ω j => B (x j).toNNReal ω) (fun _ => μ) ν




def HasSmallTail (μ : Measure Ω) (err : ℕ → Ω → H) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    μ {ω | ENNReal.ofReal δ < volume (Set.Ioi T ∩ {x | √t < L * ‖err ⌈x / t⌉₊ ω‖})} ≤
      ENNReal.ofReal δ

omit [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [BorelSpace H] in
theorem measurable_comp_ceil (herr : ∀ n, Measurable (err n)) (t : ℝ) :
    Measurable fun q : ℝ × Ω => err ⌈q.1 / t⌉₊ q.2 :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × Ω => err q.1 q.2) herr).comp
    ((Nat.measurable_ceil.comp (measurable_fst.div_const t)).prodMk measurable_snd)

omit [IsProbabilityMeasure μ] in
theorem measurable_volume_section {A : Set (ℝ × Ω)} (hA : MeasurableSet A) (a : ℝ) :
    Measurable fun ω => volume (Set.Ioi a ∩ {x | (x, ω) ∈ A}) := by
  have h1 := measurable_measure_prodMk_right (μ := volume.restrict (Set.Ioi a)) hA
  have h2 : (fun ω => volume (Set.Ioi a ∩ {x | (x, ω) ∈ A})) = fun ω =>
      volume.restrict (Set.Ioi a) ((fun x => (x, ω)) ⁻¹' A) := by
    funext ω
    rw [Measure.restrict_apply (measurable_prodMk_right hA), Set.inter_comm]
    rfl
  rw [h2]
  exact h1

omit [IsProbabilityMeasure μ] in
 
theorem measurable_ncard (hr : IsLevelRelation r) (hp : Continuous p)
    (herr : ∀ n, Measurable (err n)) (b ε : ℝ) :
    Measurable fun ω => ({n : ℕ | 1 ≤ n ∧ b ≤ n ∧ r ε (p (err n ω))}.ncard : ℝ) := by
  have h1 : MeasurableSet {q : ℕ × Ω | (1 ≤ q.1 ∧ b ≤ q.1) ∧ r ε (p (err q.1 q.2))} := by
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · exact measurable_fst (MeasurableSet.of_discrete (s := {n : ℕ | 1 ≤ n ∧ b ≤ n}))
    · exact hr.measurableSet.preimage (measurable_const.prodMk (hp.measurable.comp
        (measurable_from_prod_countable_right (f := fun q : ℕ × Ω => err q.1 q.2) herr)))
  have h2 := (measurable_measure_prodMk_right (μ := (Measure.count : Measure ℕ)) h1).ennreal_toReal
  have h3 : (fun ω => ({n : ℕ | 1 ≤ n ∧ b ≤ n ∧ r ε (p (err n ω))}.ncard : ℝ)) = fun ω =>
      (Measure.count ((fun n => (n, ω)) ⁻¹'
        {q : ℕ × Ω | (1 ≤ q.1 ∧ b ≤ q.1) ∧ r ε (p (err q.1 q.2))})).toReal := by
    funext ω
    rw [← measureReal_count_eq_ncard]
    simp only [← and_assoc]
    rfl
  rw [h3]
  exact h2

variable [CompleteSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] in


theorem tendsto_measure_forall_level (hr : IsLevelRelation r) (hp : Continuous p) {k : ℕ}
    {x : Fin k → ℝ} (h0 : ∀ j, 0 < x j)
    (hF : TendstoInDistribution
      (fun (t : ℝ) ω (j : Fin k) => (√t * (⌈x j / t⌉₊ : ℝ)) • err ⌈x j / t⌉₊ ω) (𝓝[>] 0)
      (fun ω j => B (x j).toNNReal ω) (fun _ => μ) ν)
    (hx : ∀ j, ν {ω | p (B (x j).toNNReal ω) = x j} = 0) :
    Tendsto (fun t => μ {ω | ∀ j, r √t (p (err ⌈x j / t⌉₊ ω))}) (𝓝[>] 0)
      (𝓝 (ν {ω | ∀ j, r (x j) (p (B (x j).toNNReal ω))})) := by
  have hc : TendstoInMeasure μ (fun (t : ℝ) (_ : Ω) (j : Fin k) => (⌈x j / t⌉₊ : ℝ) * t) (𝓝[>] 0)
      fun _ => x := tendstoInMeasure_const (tendsto_pi_nhds.2 fun j => tendsto_ceil_div_mul (h0 j))
  have hg : Continuous fun (q : (Fin k → H) × (Fin k → ℝ)) (j : Fin k) => p (q.1 j) - q.2 j :=
    continuous_pi fun j => (hp.comp ((continuous_apply j).comp continuous_fst)).sub
      ((continuous_apply j).comp continuous_snd)
  have h1 : TendstoInDistribution
      (fun (t : ℝ) ω (j : Fin k) =>
        p ((√t * (⌈x j / t⌉₊ : ℝ)) • err ⌈x j / t⌉₊ ω) - (⌈x j / t⌉₊ : ℝ) * t) (𝓝[>] 0)
      (fun ω j => p (B (x j).toNNReal ω) - x j) (fun _ => μ) ν :=
    hF.continuous_comp_prodMk_of_tendstoInMeasure_const hg hc fun t => aemeasurable_const
  have hOm : MeasurableSet {u : Fin k → ℝ | ∀ j, r 0 (u j)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      hr.measurableSet.preimage (measurable_const.prodMk (measurable_pi_apply j))
  have h2 : (ν.map fun ω (j : Fin k) => p (B (x j).toNNReal ω) - x j)
      (frontier {u : Fin k → ℝ | ∀ j, r 0 (u j)}) = 0 := by
    refine measure_mono_null (hr.frontier_subset k) ?_
    rw [Set.ofPred_exists]
    refine measure_iUnion_null fun j => ?_
    have h6 : MeasurableSet {u : Fin k → ℝ | u j = 0} :=
      measurable_pi_apply j (measurableSet_singleton 0)
    rw [Measure.map_apply_of_aemeasurable h1.aemeasurable_limit h6]
    refine measure_mono_null (fun ω hω => ?_) (hx j)
    exact sub_eq_zero.1 hω
  have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h1.tendsto
    (E := {u : Fin k → ℝ | ∀ j, r 0 (u j)}) h2
  simp only [Measure.coe_toProbabilityMeasure] at h3
  rw [Measure.map_apply_of_aemeasurable h1.aemeasurable_limit hOm] at h3
  have h4 : (fun ω (j : Fin k) => p (B (x j).toNNReal ω) - x j) ⁻¹' {u | ∀ j, r 0 (u j)} =
      {ω | ∀ j, r (x j) (p (B (x j).toNNReal ω))} := by
    ext ω
    exact forall_congr' fun j => hr.zero_sub_iff _ _
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [Measure.map_apply_of_aemeasurable (h1.forall_aemeasurable t) hOm]
  congr 1
  ext ω
  refine forall_congr' fun j => (hr.zero_sub_iff _ _).trans ?_
  have hn : (0 : ℝ) < ⌈x j / t⌉₊ := Nat.cast_pos.2 (Nat.ceil_pos.2 (div_pos (h0 j) ht'))
  have hc : 0 < √t * (⌈x j / t⌉₊ : ℝ) := mul_pos (Real.sqrt_pos.2 ht') hn
  have h5 : (⌈x j / t⌉₊ : ℝ) * t = √t * ⌈x j / t⌉₊ * √t := by
    rw [mul_right_comm, Real.mul_self_sqrt ht'.le, mul_comm]
  rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le, h5]
  exact hr.mul_iff hc _ _

 
theorem ae_volume_level_eq (hB : IsBrownianPath ν S B) (hp : Continuous p)
    (hr : IsLevelRelation r) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂ν, volume (Set.Ioi a ∩ {x | r x (p (B x.toNNReal ω))}) =
      volume (Set.Ioi a ∩ {x | x < p (B x.toNNReal ω)}) := by
  have h1 : MeasurableSet {q : ℝ × Ω' | p (B q.1.toNNReal q.2) = q.1} :=
    hB.measurableSet_exceedance hp (r := fun x y => y = x)
      (measurableSet_eq_fun measurable_snd measurable_fst)
  have h2 := lintegral_measure_section (μ := ν) (ρ := volume.restrict (Set.Ioi (0 : ℝ))) h1
  have h3 : ∫⁻ x in Set.Ioi (0 : ℝ), ν {ω | (x, ω) ∈ {q : ℝ × Ω' |
      p (B q.1.toNNReal q.2) = q.1}} = 0 :=
    (lintegral_congr_ae (hB.ae_measure_level_eq_zero hp)).trans lintegral_zero
  have h4 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right h1)).1 (h2.trans h3)
  filter_upwards [h4] with ω hω
  have h5 : volume (Set.Ioi a ∩ {x | p (B x.toNNReal ω) = x}) = 0 := by
    have h6 : volume.restrict (Set.Ioi (0 : ℝ)) {x | p (B x.toNNReal ω) = x} = 0 := hω
    have h8 : MeasurableSet {x : ℝ | p (B x.toNNReal ω) = x} := measurable_prodMk_right h1
    rw [Measure.restrict_apply h8, Set.inter_comm] at h6
    exact measure_mono_null (Set.inter_subset_inter_left _ (Set.Ioi_subset_Ioi ha)) h6
  refine le_antisymm ?_ (measure_mono fun x hx => ⟨hx.1, hr.of_lt hx.2⟩)
  have h7 : Set.Ioi a ∩ {x | r x (p (B x.toNNReal ω))} ⊆
      Set.Ioi a ∩ {x | x < p (B x.toNNReal ω)} ∪ Set.Ioi a ∩ {x | p (B x.toNNReal ω) = x} :=
    fun x hx => (hr.le hx.2).lt_or_eq.imp (fun h => ⟨hx.1, h⟩) fun h => ⟨hx.1, h.symm⟩
  exact (measure_mono h7).trans ((measure_union_le _ _).trans_eq (by rw [h5, add_zero]))

 
theorem lintegral_sq_seminorm_ne_top (hB : IsBrownianPath ν S B) (hp : Continuous p) :
    ∫⁻ ω, ENNReal.ofReal (p (B 1 ω) ^ 2) ∂ν ≠ ∞ := by
  obtain ⟨C, hC, h1⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  have h2 : Integrable (fun ω => C ^ 2 * ‖B 1 ω‖ ^ 2) ν :=
    (hB.memLp_eval_one.integrable_norm_pow two_ne_zero).const_mul _
  refine ne_top_of_le_ne_top h2.lintegral_lt_top.ne
    (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (apply_nonneg p _) (h1 _) 2

theorem ae_volume_lt_top (hB : IsBrownianPath ν S B) (hp : Continuous p) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂ν, volume (Set.Ioi a ∩ {x | x < p (B x.toNNReal ω)}) < ∞ := by
  have h1 : MeasurableSet {q : ℝ × Ω' | q.1 < p (B q.1.toNNReal q.2)} :=
    hB.measurableSet_exceedance hp (r := (· < ·)) (measurableSet_lt measurable_fst measurable_snd)
  refine ae_lt_top (measurable_volume_section h1 a) ?_
  refine ne_top_of_le_ne_top (lintegral_sq_seminorm_ne_top hB hp)
    ((hB.lintegral_volume_limit hp ha).trans_le (lintegral_mono fun ω => ?_))
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ ha)

omit [IsProbabilityMeasure ν] [CompleteSpace H] [SecondCountableTopology H] in
theorem measurable_timeOutside (hB : IsBrownianPath ν S B) (hp : Continuous p) (a : ℝ) :
    Measurable (timeOutside p B a) :=
  (measurable_volume_section (hB.measurableSet_exceedance hp (r := (· < ·))
    (measurableSet_lt measurable_fst measurable_snd)) a).ennreal_toReal








theorem tendstoInDistribution_count (hB : IsBrownianPath ν S B) (hp : Continuous p)
    (hr : IsLevelRelation r) (herr : ∀ n, Measurable (err n)) (hF : HasPathLimit μ err ν B)
    (hT : HasSmallTail μ err) (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (ε : ℝ) ω =>
        ε ^ 2 * ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧ r ε (p (err n ω))}.ncard : ℝ)) (𝓝[>] 0)
      (timeOutside p B a) (fun _ => μ) ν := by
  have hS (t : ℝ) : MeasurableSet {q : ℝ × Ω | r √t (p (err ⌈q.1 / t⌉₊ q.2))} :=
    hr.measurableSet.preimage
      (measurable_const.prodMk (hp.measurable.comp (measurable_comp_ceil herr t)))
  have hS' : MeasurableSet {q : ℝ × Ω' | r q.1 (p (B q.1.toNNReal q.2))} :=
    hB.measurableSet_exceedance hp hr.measurableSet
  have hgood : ∀ᵐ x ∂volume.restrict (Set.Ioi a),
      0 < x ∧ ν {ω | p (B x.toNNReal ω) = x} = 0 := by
    refine ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi ha) ?_
    filter_upwards [hB.ae_measure_level_eq_zero hp, ae_restrict_mem measurableSet_Ioi]
      with x h1 h2 using ⟨h2, h1⟩
  have hfin : ∀ᵐ ω ∂ν,
      volume (Set.Ioi a ∩ {x | (x, ω) ∈ {q : ℝ × Ω' | r q.1 (p (B q.1.toNNReal q.2))}}) < ∞ := by
    filter_upwards [ae_volume_level_eq hB hp hr ha, ae_volume_lt_top hB hp ha] with ω h1 h2
    exact h1.trans_lt h2
  have htail : ∀ δ : ℝ, 0 < δ → ∃ T, ∀ᶠ t in 𝓝[>] (0 : ℝ), μ {ω | ENNReal.ofReal δ <
      volume (Set.Ioi T ∩ {x | (x, ω) ∈ {q : ℝ × Ω | r √t (p (err ⌈q.1 / t⌉₊ q.2))}})} ≤
        ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨C, hC, h1⟩ := Seminorm.bound_of_continuous_normedSpace p hp
    obtain ⟨T, hT'⟩ := hT (2 * C) (by positivity) δ hδ
    refine ⟨T, ?_⟩
    filter_upwards [hT', self_mem_nhdsWithin] with t h2 ht
    have h4 : 0 < √t := Real.sqrt_pos.2 ht
    have h5 (ω : Ω) : Set.Ioi T ∩ {x | (x, ω) ∈ {q : ℝ × Ω | r √t (p (err ⌈q.1 / t⌉₊ q.2))}} ⊆
        Set.Ioi T ∩ {x | √t < 2 * C * ‖err ⌈x / t⌉₊ ω‖} := by
      rintro x ⟨hx1, hx2⟩
      have h3 : √t ≤ C * ‖err ⌈x / t⌉₊ ω‖ := (hr.le hx2).trans (h1 _)
      refine ⟨hx1, ?_⟩
      change √t < 2 * C * ‖err ⌈x / t⌉₊ ω‖
      linarith
    exact (measure_mono fun ω hω => lt_of_lt_of_le hω (measure_mono (h5 ω))).trans h2
  have h1 := tendstoInDistribution_volume_section (l := 𝓝[>] (0 : ℝ)) (μ := μ) (ν := ν)
    (good := fun x => 0 < x ∧ ν {ω | p (B x.toNNReal ω) = x} = 0) hS hS' hfin hgood
    (fun k x hx hj => tendsto_measure_forall_level hr hp (fun j => (hj j).1)
      (hF k x hx fun j => (hj j).1) fun j => (hj j).2) htail
  have h2 := tendstoInDistribution_of_map_eq h1 (Z' := timeOutside p B a)
    (measurable_timeOutside hB hp a).aemeasurable (Measure.map_congr (by
      filter_upwards [ae_volume_level_eq hB hp hr ha] with ω hω
      exact congrArg ENNReal.toReal hω))
  have h3 : TendstoInDistribution
      (fun (ε : ℝ) ω => volume.real (Set.Ioi a ∩ {x | r √(ε ^ 2) (p (err ⌈x / ε ^ 2⌉₊ ω))}))
      (𝓝[>] 0) (timeOutside p B a) (fun _ => μ) ν :=
    ⟨fun ε => h2.forall_aemeasurable (ε ^ 2), h2.aemeasurable_limit,
      h2.tendsto.comp tendsto_sq_nhdsGT_zero⟩
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h3 ?_ fun ε =>
    ((measurable_ncard hr hp herr _ ε).const_mul _).aemeasurable
  refine tendstoInMeasure_iff_norm.2 fun δ hδ => tendsto_const_nhds.congr' ?_
  have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 < δ := by
    have h5 := tendsto_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds
    exact h5.eventually (gt_mem_nhds hδ)
  filter_upwards [h4, self_mem_nhdsWithin] with ε h5 hε
  have hε' : 0 < ε := hε
  have h6 : {ω : Ω | δ ≤ ‖((fun (ε : ℝ) ω => ε ^ 2 *
      ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧ r ε (p (err n ω))}.ncard : ℝ)) - fun (ε : ℝ) ω =>
        volume.real (Set.Ioi a ∩ {x | r √(ε ^ 2) (p (err ⌈x / ε ^ 2⌉₊ ω))})) ε ω -
          (0 : ℝ → Ω → ℝ) ε ω‖} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    have h7 := abs_mul_ncard_sub_volume_le (sq_pos_of_pos hε') ha fun n => r ε (p (err n ω))
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      Real.sqrt_sq hε'.le] at hω
    exact not_lt.2 hω (h7.trans_lt h5)
  exact (measure_empty.symm.trans (congrArg μ h6.symm))

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H] [SecondCountableTopology H] in
 
theorem HasSmallTail.ae_finite (hT : HasSmallTail μ err) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → {n : ℕ | ε < ‖err n ω‖}.Finite := by
  have h1 (k : ℕ) : ∀ᵐ ω ∂μ, {n : ℕ | 1 / ((k : ℝ) + 1) < ‖err n ω‖}.Finite := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨T, h2⟩ := hT 1 one_pos δ hδ
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), √t < 1 / ((k : ℝ) + 1) := by
      have h := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at h
      exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
    obtain ⟨t, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
    have ht : 0 < t := h6
    rw [ENNReal.ofReal_coe_nnreal] at h4
    refine (measure_mono fun ω hω => ?_).trans h4
    have hω' : {n : ℕ | 1 / ((k : ℝ) + 1) < ‖err n ω‖}.Infinite := hω
    set A : Set ℕ := {n : ℕ | 1 / ((k : ℝ) + 1) < ‖err n ω‖} \ {n | n < ⌈T / t + 1⌉₊ + 1} with hA
    have hinf : A.Infinite := hω'.sdiff (Set.finite_lt_nat _)
    have h0 : 0 ∉ A := fun h => h.2 (Nat.succ_pos _)
    have h7 : Set.Ioi 0 ∩ {x | ⌈x / t⌉₊ ∈ A} ⊆ Set.Ioi T ∩ {x | √t < 1 * ‖err ⌈x / t⌉₊ ω‖} := by
      rintro x ⟨hx, h8, h9⟩
      have hx' : 0 < x := hx
      refine ⟨?_, ?_⟩
      · have h10 : ⌈T / t + 1⌉₊ ≤ ⌈x / t⌉₊ := by
          have h11 : ¬ ⌈x / t⌉₊ < ⌈T / t + 1⌉₊ + 1 := h9
          omega
        have h12 : T / t + 1 < x / t + 1 := (Nat.le_ceil _).trans_lt
          ((Nat.cast_le.2 h10).trans_lt (Nat.ceil_lt_add_one (div_nonneg hx'.le ht.le)))
        exact (div_lt_div_iff_of_pos_right ht).1 (lt_of_add_lt_add_right h12)
      · change √t < 1 * ‖err ⌈x / t⌉₊ ω‖
        rw [one_mul]
        exact h5.trans h8
    have h8 := measure_mono (μ := volume) h7
    rw [volume_ceil_mem ht h0, Measure.count_apply_infinite hinf,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne', top_le_iff] at h8
    change (δ : ℝ≥0∞) < volume (Set.Ioi T ∩ {x | √t < 1 * ‖err ⌈x / t⌉₊ ω‖})
    rw [h8]
    exact ENNReal.coe_lt_top
  filter_upwards [ae_all_iff.2 h1] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hω k).subset fun n hn => hk.trans hn

omit [IsProbabilityMeasure μ] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
  [SecondCountableTopology H] in


theorem ae_finite_count (hp : Continuous p) (hr : IsLevelRelation r) (hT : HasSmallTail μ err) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → {n : ℕ | r ε (p (err n ω))}.Finite := by
  obtain ⟨C, hC, h1⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  filter_upwards [hT.ae_finite] with ω hω ε hε
  refine (hω (ε / (2 * C)) (by positivity)).subset fun n hn => ?_
  have h2 : ε ≤ C * ‖err n ω‖ := (hr.le hn).trans (h1 _)
  have h3 : ε / (2 * C) < ‖err n ω‖ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact h3

end Limit

end CovarianceLoss.ExceedanceLimit
