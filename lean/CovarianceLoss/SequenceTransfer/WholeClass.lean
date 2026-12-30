import CovarianceLoss.SequenceTransfer.Transfer
import Mathlib.Analysis.PSeries




















namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

section Frequencies

variable {S : Type u} {B : Set S} {D D₀ : Set (Set S)}

 
theorem abs_frequency_sub_le {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (ω : ℕ → S) :
    |frequency B m ω - frequency B n ω| ≤ 1 - n / m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.trans_le hnm
  have hs0 : 0 ≤ ∑ i ∈ Finset.range n, hit B i ω := Finset.sum_nonneg fun i _ => hit_nonneg i ω
  have hsn : ∑ i ∈ Finset.range n, hit B i ω ≤ n := by
    have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => hit B i ω) 1
      fun i _ => hit_le_one i ω
    rwa [Finset.card_range, nsmul_eq_mul, mul_one] at h
  have ht0 : 0 ≤ ∑ i ∈ Finset.Ico n m, hit B i ω := Finset.sum_nonneg fun i _ => hit_nonneg i ω
  have htm : ∑ i ∈ Finset.Ico n m, hit B i ω ≤ m - n := by
    have h := Finset.sum_le_card_nsmul (Finset.Ico n m) (fun i => hit B i ω) 1
      fun i _ => hit_le_one i ω
    rwa [Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hnm] at h
  rw [frequency_eq, frequency_eq, ← Finset.sum_range_add_sum_Ico _ hnm]
  generalize ∑ i ∈ Finset.range n, hit B i ω = s at *
  generalize ∑ i ∈ Finset.Ico n m, hit B i ω = t at *
  have h2 : (m : ℝ)⁻¹ * (s + t) - (n : ℝ)⁻¹ * s = t / m - s * (1 / n - 1 / m) := by ring
  have h3 : t / m ≤ 1 - n / m := by
    rw [div_le_iff₀ hm0, sub_mul, one_mul, div_mul_cancel₀ _ hm0.ne']
    exact htm
  have h5 : (0 : ℝ) ≤ 1 / n - 1 / m :=
    sub_nonneg.2 (one_div_le_one_div_of_le hn0 (by exact_mod_cast hnm))
  have h4 : s * (1 / n - 1 / m) ≤ 1 - n / m :=
    (mul_le_mul_of_nonneg_right hsn h5).trans_eq (by field_simp)
  have h6 := mul_nonneg hs0 h5
  have h7 := div_nonneg ht0 hm0.le
  rw [h2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_frequency_sub_limitFrequency_le_one (n : ℕ) (ω : ℕ → S) :
    |frequency B n ω - limitFrequency B ω| ≤ 1 := abs_le.2
  ⟨by linarith [frequency_nonneg (B := B) n ω, limitFrequency_le_one (B := B) ω],
    by linarith [frequency_le_one (B := B) n ω, limitFrequency_nonneg (B := B) ω]⟩

 
noncomputable def limitDist (D : Set (Set S)) (n : ℕ) (ω : ℕ → S) : ℝ :=
  classNorm D fun B => frequency B n ω - limitFrequency B ω

theorem errorNorm_eq (D : Set (Set S)) (n : ℕ) (ω : ℕ → S) :
    errorNorm D n ω = √n * limitDist D n ω :=
  (mul_classNorm (Real.sqrt_nonneg _) D _).symm

theorem limitDist_nonneg (n : ℕ) (ω : ℕ → S) : 0 ≤ limitDist D n ω := classNorm_nonneg _ _

theorem abs_frequency_sub_le_limitDist (hB : B ∈ D) (n : ℕ) (ω : ℕ → S) :
    |frequency B n ω - limitFrequency B ω| ≤ limitDist D n ω :=
  abs_le_classNorm (g := fun B => frequency B n ω - limitFrequency B ω)
    (fun _ _ => abs_frequency_sub_limitFrequency_le_one n ω) hB

 
theorem limitDist_le_add {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (ω : ℕ → S) :
    limitDist D m ω ≤ limitDist D n ω + (1 - n / m) := by
  have h0 : (0 : ℝ) ≤ 1 - n / m := (abs_nonneg _).trans (abs_frequency_sub_le (B := ∅) hn hnm ω)
  refine classNorm_le (add_nonneg (limitDist_nonneg n ω) h0) fun B hB => ?_
  have h1 := abs_frequency_sub_le (B := B) hn hnm ω
  have h2 := abs_frequency_sub_le_limitDist hB n ω
  have h3 := abs_add_le (frequency B n ω - limitFrequency B ω) (frequency B m ω - frequency B n ω)
  rw [show frequency B n ω - limitFrequency B ω + (frequency B m ω - frequency B n ω) =
    frequency B m ω - limitFrequency B ω by ring] at h3
  linarith

 
theorem tendsto_limitDist_of_pow_four {ω : ℕ → S}
    (h : Tendsto (fun j : ℕ => limitDist D (j ^ 4) ω) atTop (𝓝 0)) :
    Tendsto (fun n => limitDist D n ω) atTop (𝓝 0) := by
  let r : ℕ → ℕ := fun m => Nat.sqrt (Nat.sqrt m)
  have hr (m : ℕ) : r m ^ 4 ≤ m := by
    calc r m ^ 4 = (r m ^ 2) ^ 2 := by ring
      _ ≤ Nat.sqrt m ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' (Nat.sqrt m)) 2
      _ ≤ m := Nat.sqrt_le' m
  have hr' (m : ℕ) : m ≤ (r m + 1) ^ 4 := by
    calc m ≤ (Nat.sqrt m + 1) ^ 2 := (Nat.lt_succ_sqrt' m).le
      _ ≤ ((r m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' (Nat.sqrt m)) 2
      _ = (r m + 1) ^ 4 := by ring
  have hrt : Tendsto r atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (b ^ 4)] with m hm
    refine Nat.le_sqrt'.2 (Nat.le_sqrt'.2 ?_)
    rwa [← pow_mul]
  have h2 : Tendsto (fun m => 1 - ((r m : ℝ) / (r m + 1)) ^ 4) atTop (𝓝 0) := by
    have h3 := (((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hrt).pow 4).const_sub 1
    simpa using h3
  have h3 := (h.comp hrt).add h2
  rw [add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => limitDist_nonneg n ω) ?_ h3
  filter_upwards [hrt.eventually_ge_atTop 1] with m hm
  have h4 : 0 < r m ^ 4 := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h4.trans_le (hr m)
  refine (limitDist_le_add h4 (hr m) ω).trans (add_le_add le_rfl (sub_le_sub_left ?_ 1))
  rw [div_pow, Nat.cast_pow]
  exact div_le_div_of_nonneg_left (by positivity) hm0 (by exact_mod_cast hr' m)

end Frequencies

section Determined

variable {S : Type u} [MeasurableSpace S] {P : Measure (ℕ → S)} {B : Set S} {D D₀ : Set (Set S)}



theorem abs_frequency_sub_limit_le (hD : Determines D₀ D) {ω : ℕ → S}
    (hω : Tendsto (fun n => limitDist D₀ n ω) atTop (𝓝 0)) (hB : B ∈ D) {n : ℕ} (hn : 0 < n) :
    |frequency B n ω - limitFrequency B ω| ≤ limitDist D₀ n ω := by
  have key {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
      |frequency B m ω - frequency B k ω| ≤ limitDist D₀ m ω + limitDist D₀ k ω := by
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero k := ⟨hk.ne'⟩
    have h2 := abs_le_classNorm (D := D) (g := fun B => (empiricalLaw (samplePrefix m ω)).real B -
      (empiricalLaw (samplePrefix k ω)).real B) (fun B _ => abs_real_sub_real_le_one _ _ B) hB
    rw [← hD.classNorm_eq, real_empiricalLaw_samplePrefix (hD.measurableSet B hB),
      real_empiricalLaw_samplePrefix (hD.measurableSet B hB)] at h2
    refine h2.trans (classNorm_le (add_nonneg (limitDist_nonneg m ω) (limitDist_nonneg k ω))
      fun A hA => ?_)
    have hA' := hD.measurableSet A (hD.subset hA)
    rw [real_empiricalLaw_samplePrefix hA', real_empiricalLaw_samplePrefix hA']
    have h3 := abs_le.1 (abs_frequency_sub_le_limitDist hA m ω)
    have h4 := abs_le.1 (abs_frequency_sub_le_limitDist hA k ω)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc : CauchySeq fun m => frequency B m ω := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω.eventually_lt_const (half_pos hε)).and
      (eventually_gt_atTop 0))
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    linarith [key (hN m hm).2 (hN N le_rfl).2, (hN m hm).1, (hN N le_rfl).1]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  have h1 : limitFrequency B ω = l := hl.limsup_eq
  rw [h1]
  have h2 := (tendsto_const_nhds (x := frequency B n ω)).sub hl
  have h3 := (tendsto_const_nhds (x := limitDist D₀ n ω)).add hω
  rw [add_zero] at h3
  exact le_of_tendsto_of_tendsto h2.abs h3
    ((eventually_gt_atTop 0).mono fun m hm => key hn hm)

variable [IsFiniteMeasure P] {c : ℝ}



theorem ae_tendsto_limitDist (hD : Determines D₀ D) (hc : ∀ n, ∫ ω, errorNorm D₀ n ω ∂P ≤ c) :
    ∀ᵐ ω ∂P, Tendsto (fun n => limitDist D₀ n ω) atTop (𝓝 0) := by
  have he (j : ℕ) (ω : ℕ → S) : limitDist D₀ ((j + 1) ^ 4) ω =
      (((j : ℝ) + 1) ^ 2)⁻¹ * errorNorm D₀ ((j + 1) ^ 4) ω := by
    have h1 : √(((j + 1) ^ 4 : ℕ) : ℝ) = ((j : ℝ) + 1) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one,
        show ((j : ℝ) + 1) ^ 4 = (((j : ℝ) + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [errorNorm_eq, h1, inv_mul_cancel_left₀ (by positivity)]
  have hi (n : ℕ) : Integrable (errorNorm D₀ n) P :=
    Integrable.of_bound (measurable_errorNorm hD n).aestronglyMeasurable (√n)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (errorNorm_nonneg n ω)]
        exact errorNorm_le n ω)
  have hs : Summable fun j : ℕ => ∫ ω, limitDist D₀ ((j + 1) ^ 4) ω ∂P := by
    refine Summable.of_nonneg_of_le
      (fun j => integral_nonneg fun ω => limitDist_nonneg _ ω) (fun j => ?_)
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left c)
    simp only [he]
    rw [integral_const_mul, mul_comm, Nat.cast_add, Nat.cast_one, one_div]
    exact mul_le_mul_of_nonneg_right (hc _) (by positivity)
  have h1 := Agreement.Probability.ae_summable_of_nonneg
    (X := fun j ω => limitDist D₀ ((j + 1) ^ 4) ω) (μ := P)
    (fun j => by simpa only [he] using (measurable_errorNorm hD _).const_mul _)
    (fun j ω => limitDist_nonneg _ ω)
    (fun j => by simpa only [he] using (hi ((j + 1) ^ 4)).const_mul (((j : ℝ) + 1) ^ 2)⁻¹) hs
  filter_upwards [h1] with ω hω
  exact tendsto_limitDist_of_pow_four ((tendsto_add_atTop_iff_nat 1).1 hω.tendsto_atTop_zero)



theorem ae_errorNorm_eq (hD : Determines D₀ D) (hc : ∀ n, ∫ ω, errorNorm D₀ n ω ∂P ≤ c) :
    ∀ᵐ ω ∂P, ∀ n, errorNorm D n ω = errorNorm D₀ n ω := by
  filter_upwards [ae_tendsto_limitDist hD hc] with ω hω n
  refine le_antisymm ?_ (errorNorm_mono hD.subset n ω)
  rw [errorNorm_eq, errorNorm_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (classNorm_le (limitDist_nonneg n ω)
      fun B hB => abs_frequency_sub_limit_le hD hω hB hn) (Real.sqrt_nonneg _)



theorem uniformIntegrable_errorNorm_iff (hD : Determines D₀ D) :
    UniformIntegrable (errorNorm D) 1 P ↔ UniformIntegrable (errorNorm D₀) 1 P := by
  refine ⟨uniformIntegrable_errorNorm_of_subset hD, fun h => ?_⟩
  have hc (n : ℕ) : ∫ ω, errorNorm D₀ n ω ∂P ≤ (⨆ n, eLpNorm (errorNorm D₀ n) 1 P).toReal := by
    have hi : Integrable (errorNorm D₀ n) P := memLp_one_iff_integrable.1 (h.memLp one_ne_zero n)
    have h1 : ∫ ω, errorNorm D₀ n ω ∂P = (eLpNorm (errorNorm D₀ n) 1 P).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi,
        ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg _)]
      exact integral_congr_ae (ae_of_all _ fun ω =>
        (Real.norm_of_nonneg (errorNorm_nonneg n ω)).symm)
    rw [h1]
    exact ENNReal.toReal_mono h.iSup_eLpNorm_lt.ne
      (le_iSup (fun n => eLpNorm (errorNorm D₀ n) 1 P) n)
  exact h.ae_eq fun n => (ae_errorNorm_eq hD hc).mono fun ω hω => (hω n).symm

end Determined

end CovarianceLoss.SequenceTransfer
