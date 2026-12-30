import CovarianceLoss.GaussianInterval.BootstrapProcess
import CovarianceLoss.GaussianInterval.EventRefresh
import CovarianceLoss.GaussianInterval.PowerLaw
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Intervention
open scoped ENNReal Topology

section Minkowski

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

 
theorem eLpNorm_tsum_le (hp : 1 ≤ p) {f : ℕ → Ω → ℝ}
    (h : ∑' m, eLpNorm (f m) p μ ≠ ∞) :
    (∀ᵐ ω ∂μ, Summable fun m => f m ω) ∧
      eLpNorm (fun ω => ∑' m, f m ω) p μ ≤ ∑' m, eLpNorm (f m) p μ := by
  have hf (m : ℕ) : AEStronglyMeasurable (f m) μ := by
    by_contra hc
    refine h (top_le_iff.1 ?_)
    rw [← eLpNorm_of_not_aestronglyMeasurable (p := p) hc]
    exact le_tsum (fun m => eLpNorm (f m) p μ) m
  have h1 : ∀ᵐ ω ∂μ, Summable fun m => f m ω := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp h] with ω hω
    exact hω.of_norm
  refine ⟨h1, ?_⟩
  have h2 : ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ m ∈ Finset.range n, f m) ω) atTop
      (𝓝 (∑' m, f m ω)) := by
    filter_upwards [h1] with ω hω
    simpa only [Finset.sum_apply] using hω.hasSum.tendsto_sum_nat
  have h3 (n : ℕ) : AEStronglyMeasurable (∑ m ∈ Finset.range n, f m) μ :=
    Finset.aestronglyMeasurable_sum _ fun m _ => hf m
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm h3 _
    (aestronglyMeasurable_of_tendsto_ae atTop h3 h2) h2).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans ((eLpNorm_sum_le hp).trans (sum_le_tsum _))

end Minkowski

section Events



def rareRepeat (m : ℕ) : Set (ℕ → ℕ) := {ω | (m + 1) ^ 8 < ω m + 1 ∧ ∃ l < m, ω l = ω m}

 
def rareFrozen (i : ℕ) : Set (Fin i → ℕ) :=
  {z | ∃ m : Fin i, i < ((m : ℕ) + 1) ^ 2 ∧ ((m : ℕ) + 1) ^ 8 < z m + 1 ∧ ∃ l < m, z l = z m}

theorem measurableSet_rareFrozen (i : ℕ) : MeasurableSet (rareFrozen i) :=
  (to_countable _).measurableSet

theorem measurableSet_rareRepeat (m : ℕ) : MeasurableSet (rareRepeat m) := by
  have h1 : rareRepeat m = {ω : ℕ → ℕ | (m + 1) ^ 8 < ω m + 1} ∩
      ⋃ l, ⋃ (_ : l < m), {ω | ω l = ω m} := by
    ext ω
    simp [rareRepeat]
  rw [h1]
  refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (measurable_pi_apply l) (measurable_pi_apply m))
  exact measurableSet_lt measurable_const ((measurable_pi_apply m).add_const 1)

theorem samplePrefix_mem_rareFrozen {i : ℕ} {ω : ℕ → ℕ} :
    samplePrefix i ω ∈ rareFrozen i ↔ ∃ m < i, i < (m + 1) ^ 2 ∧ ω ∈ rareRepeat m := by
  constructor
  · rintro ⟨m, h1, h2, l, h3, h4⟩
    exact ⟨m, m.2, h1, h2, l, h3, h4⟩
  · rintro ⟨m, hm, h1, h2, l, h3, h4⟩
    exact ⟨⟨m, hm⟩, h1, h2, ⟨l, h3.trans hm⟩, h3, h4⟩

variable {P : Measure ℕ} [IsProbabilityMeasure P] {c₀ : ℝ}

 
theorem real_pair_eq {l m : ℕ} (hlm : l ≠ m) (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | ω l = ω m ∧ N ≤ ω m} =
      ∑' i : ℕ, P.real {N + i} ^ 2 := by
  set B : ℕ → Set (ℕ → ℕ) := fun i => Set.pi (({l, m} : Finset ℕ) : Set ℕ) fun _ => {N + i}
    with hB
  have hmem (i : ℕ) (ω : ℕ → ℕ) : ω ∈ B i ↔ ω l = N + i ∧ ω m = N + i := by
    simp [hB]
  have h1 : {ω : ℕ → ℕ | ω l = ω m ∧ N ≤ ω m} = ⋃ i, B i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, hmem]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨ω m - N, by omega, by omega⟩
    · rintro ⟨i, h2, h3⟩
      exact ⟨by omega, by omega⟩
  have hBm (i : ℕ) : MeasurableSet (B i) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  have hBd : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    refine disjoint_left.2 fun ω h2 h3 => hij ?_
    have h4 := ((hmem i ω).1 h2).1
    have h5 := ((hmem j ω).1 h3).1
    omega
  have hBv (i : ℕ) : (Measure.infinitePi fun _ : ℕ => P) (B i) = P {N + i} ^ 2 := by
    rw [hB, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _, Finset.prod_const,
      Finset.card_pair hlm]
  rw [h1, measureReal_def, measure_iUnion hBd hBm]
  simp only [hBv]
  rw [ENNReal.tsum_toReal_eq fun i => ENNReal.pow_ne_top (measure_ne_top _ _)]
  simp only [ENNReal.toReal_pow, measureReal_def]

variable (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ))

include hP

 
theorem real_rareRepeat_le (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).real (rareRepeat m) ≤ c₀ ^ 2 / ((m : ℝ) + 1) ^ 8 := by
  have hsub : rareRepeat m ⊆ ⋃ l ∈ Finset.range m, {ω | ω l = ω m ∧ (m + 1) ^ 8 ≤ ω m} := by
    rintro ω ⟨h1, l, h2, h3⟩
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨l, h2, h3, Nat.lt_succ_iff.1 h1⟩
  have hN : 0 < (m + 1) ^ 8 := by positivity
  have h1 : ((((m + 1) ^ 8 : ℕ) : ℝ)) ^ (-(9 / 8) : ℝ) = (((m : ℝ) + 1) ^ 9)⁻¹ := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    push_cast
    norm_num
  have h2 : (Measure.infinitePi fun _ : ℕ => P).real (rareRepeat m) ≤
      m * (8 / 9 * c₀ ^ 2 * (((m : ℝ) + 1) ^ 9)⁻¹) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (8 / 9 * c₀ ^ 2 * (((m : ℝ) + 1) ^ 9)⁻¹)
      fun l hl => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
    rw [real_pair_eq (Finset.mem_range.1 hl).ne, ← h1]
    exact tsum_powerLaw_sq_le hP hN
  refine h2.trans ?_
  have h3 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have h4 : (m : ℝ) * (8 / 9 * c₀ ^ 2 * (((m : ℝ) + 1) ^ 9)⁻¹) * ((m : ℝ) + 1) ^ 8 =
      8 / 9 * c₀ ^ 2 * (m / (m + 1)) := by
    field_simp
  rw [h4]
  have h5 : (m : ℝ) / (m + 1) ≤ 1 := (div_le_one h3).2 (by linarith)
  have h6 : 0 ≤ c₀ ^ 2 := sq_nonneg _
  have h7 : (0 : ℝ) ≤ m / (m + 1) := by positivity
  nlinarith

omit [IsProbabilityMeasure P] hP in
theorem summable_div_succ_sq (c : ℝ) : Summable fun m : ℕ => c / ((m : ℝ) + 1) ^ 2 := by
  have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine (h1.mul_left c).congr fun m => ?_
  push_cast
  ring

 
noncomputable def rareWeight (ω : ℕ → ℕ) : ℝ :=
  ∑' m : ℕ, (rareRepeat m).indicator (fun _ => ((m : ℝ) + 1) ^ 2) ω

 
theorem eLpNorm_rareRepeat_le (m : ℕ) :
    eLpNorm ((rareRepeat m).indicator fun _ => ((m : ℝ) + 1) ^ 2) 2
      (Measure.infinitePi fun _ : ℕ => P) ≤ ENNReal.ofReal (c₀ / ((m : ℝ) + 1) ^ 2) := by
  have hc := powerLaw_const_pos hP
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [eLpNorm_indicator_const (measurableSet_rareRepeat m).nullMeasurableSet two_ne_zero
    ENNReal.ofNat_ne_top, Real.eNorm_of_nonneg (by positivity), ENNReal.toReal_ofNat]
  have h2 : (Measure.infinitePi fun _ : ℕ => P) (rareRepeat m) ≤
      ENNReal.ofReal (c₀ ^ 2 / ((m : ℝ) + 1) ^ 8) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (real_rareRepeat_le hP m)
  have h3 : (c₀ ^ 2 / ((m : ℝ) + 1) ^ 8) ^ (1 / 2 : ℝ) = c₀ / ((m : ℝ) + 1) ^ 4 := by
    rw [← Real.sqrt_eq_rpow, show c₀ ^ 2 / ((m : ℝ) + 1) ^ 8 = (c₀ / ((m : ℝ) + 1) ^ 4) ^ 2 by
      rw [div_pow, ← pow_mul], Real.sqrt_sq (by positivity)]
  calc ENNReal.ofReal (((m : ℝ) + 1) ^ 2) *
        (Measure.infinitePi fun _ : ℕ => P) (rareRepeat m) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (c₀ ^ 2 / ((m : ℝ) + 1) ^ 8) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (c₀ / ((m : ℝ) + 1) ^ 4)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), h3,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (c₀ / ((m : ℝ) + 1) ^ 2) := by
        congr 1
        field_simp



theorem rareWeight_eLpNorm_le :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Summable fun m : ℕ =>
      (rareRepeat m).indicator (fun _ => ((m : ℝ) + 1) ^ 2) ω) ∧
    eLpNorm rareWeight 2 (Measure.infinitePi fun _ : ℕ => P) ≤
      ENNReal.ofReal (∑' m : ℕ, c₀ / ((m : ℝ) + 1) ^ 2) := by
  have hc := powerLaw_const_pos hP
  have h1 : ∑' m : ℕ, eLpNorm ((rareRepeat m).indicator fun _ => ((m : ℝ) + 1) ^ 2) 2
      (Measure.infinitePi fun _ : ℕ => P) ≤ ENNReal.ofReal (∑' m : ℕ, c₀ / ((m : ℝ) + 1) ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_div_succ_sq c₀)]
    exact tsum_le_tsum fun m => eLpNorm_rareRepeat_le hP m
  obtain ⟨h2, h3⟩ := eLpNorm_tsum_le one_le_two (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
  exact ⟨h2, h3.trans h1⟩

end Events

section Count

 
theorem sum_rareFrozen_le {ω : ℕ → ℕ} (hω : Summable fun m : ℕ =>
    (rareRepeat m).indicator (fun _ => ((m : ℝ) + 1) ^ 2) ω) (n : ℕ) :
    ∑ i ∈ Finset.range n, (rareFrozen i).indicator (fun _ => (1 : ℝ)) (samplePrefix i ω) ≤
      rareWeight ω := by
  classical
  have h0 (m : ℕ) : 0 ≤ (rareRepeat m).indicator (fun _ => (1 : ℝ)) ω :=
    indicator_nonneg (fun _ _ => zero_le_one) ω
  have h1 (i : ℕ) (hi : i ∈ Finset.range n) :
      (rareFrozen i).indicator (fun _ => (1 : ℝ)) (samplePrefix i ω) ≤
        ∑ m ∈ Finset.range n, (if i < (m + 1) ^ 2 then (1 : ℝ) else 0) *
          (rareRepeat m).indicator (fun _ => (1 : ℝ)) ω := by
    have h2 (m : ℕ) (_ : m ∈ Finset.range n) :
        0 ≤ (if i < (m + 1) ^ 2 then (1 : ℝ) else 0) *
          (rareRepeat m).indicator (fun _ => (1 : ℝ)) ω := by
      refine mul_nonneg ?_ (h0 m)
      split_ifs <;> simp
    by_cases h3 : samplePrefix i ω ∈ rareFrozen i
    · obtain ⟨m, h4, h5, h6⟩ := samplePrefix_mem_rareFrozen.1 h3
      have h7 := Finset.single_le_sum h2
        (Finset.mem_range.2 (h4.trans (Finset.mem_range.1 hi)))
      rw [ite_eq_left h5, indicator_of_mem h6, one_mul] at h7
      rwa [indicator_of_mem h3]
    · rw [indicator_of_notMem h3]
      exact Finset.sum_nonneg h2
  have h8 (m : ℕ) : ∑ i ∈ Finset.range n, (if i < (m + 1) ^ 2 then (1 : ℝ) else 0) ≤
      ((m : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_boole]
    have h9 : ((Finset.range n).filter fun i => i < (m + 1) ^ 2).card ≤ (m + 1) ^ 2 := by
      refine (Finset.card_le_card fun i hi => ?_).trans_eq (Finset.card_range ((m + 1) ^ 2))
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    exact_mod_cast h9
  calc ∑ i ∈ Finset.range n, (rareFrozen i).indicator (fun _ => (1 : ℝ)) (samplePrefix i ω)
      ≤ ∑ i ∈ Finset.range n, ∑ m ∈ Finset.range n, (if i < (m + 1) ^ 2 then (1 : ℝ) else 0) *
          (rareRepeat m).indicator (fun _ => (1 : ℝ)) ω := Finset.sum_le_sum h1
    _ = ∑ m ∈ Finset.range n, (∑ i ∈ Finset.range n, if i < (m + 1) ^ 2 then (1 : ℝ) else 0) *
          (rareRepeat m).indicator (fun _ => (1 : ℝ)) ω := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ m ∈ Finset.range n, (rareRepeat m).indicator (fun _ => ((m : ℝ) + 1) ^ 2) ω := by
        refine Finset.sum_le_sum fun m _ => (mul_le_mul_of_nonneg_right (h8 m) (h0 m)).trans_eq ?_
        by_cases h : ω ∈ rareRepeat m <;> simp [h]
    _ ≤ rareWeight ω := hω.sum_le_tsum _ fun m _ =>
        indicator_nonneg (fun _ _ => by positivity) ω

theorem rareWeight_nonneg (ω : ℕ → ℕ) : 0 ≤ rareWeight ω :=
  tsum_nonneg fun _ => indicator_nonneg (fun _ _ => by positivity) ω

end Count

end CovarianceLoss.GaussianInterval
