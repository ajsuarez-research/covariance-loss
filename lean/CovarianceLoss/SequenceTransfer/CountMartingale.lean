import CovarianceLoss.ContinuationLimit.WithinCellRemainder
import CovarianceLoss.HilbertCoupling
import CovarianceLoss.SequenceTransfer.Transfer














namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

section Supremum

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m₀}



theorem submartingale_iSup_abs [Countable ι] {M : ι → ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hM : ∀ i, Martingale (M i) ℱ μ) (hb0 : ∀ n, 0 ≤ b n)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ∀ i, |M i n ω| ≤ b n) :
    Submartingale (fun n ω => ⨆ i, |M i n ω|) ℱ μ := by
  have h0 (n : ℕ) (ω : Ω) : 0 ≤ ⨆ i, |M i n ω| := Real.iSup_nonneg fun i => abs_nonneg _
  have hm (n : ℕ) : StronglyMeasurable[ℱ n] fun ω => ⨆ i, |M i n ω| :=
    (Measurable.iSup fun i =>
      measurable_abs.comp ((hM i).stronglyMeasurable n).measurable).stronglyMeasurable
  have hi (n : ℕ) : Integrable (fun ω => ⨆ i, |M i n ω|) μ :=
    Integrable.of_bound ((hm n).mono (ℱ.le n)).aestronglyMeasurable (b n)
      ((hb n).mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 n ω)]
        exact Real.iSup_le h (hb0 n))
  refine submartingale_nat hm hi fun n => ?_
  have h1 : ∀ᵐ ω ∂μ, ∀ i, |M i n ω| ≤ (μ[fun ω => ⨆ i, |M i (n + 1) ω| | ℱ n]) ω := by
    refine ae_all_iff.2 fun i => ?_
    have h2 : (|M i (n + 1)|) ≤ᵐ[μ] fun ω => ⨆ i, |M i (n + 1) ω| :=
      (hb (n + 1)).mono fun ω h =>
        le_ciSup (f := fun i => |M i (n + 1) ω|) ⟨b (n + 1), Set.forall_mem_range.2 h⟩ i
    filter_upwards [(hM i).condExp_ae_eq n.le_succ,
      abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ n) (M i (n + 1)),
      condExp_mono (m := ℱ n) ((hM i).integrable (n + 1)).abs (hi (n + 1)) h2] with ω h3 h4 h5
    rw [← h3]
    exact h4.trans h5
  filter_upwards [h1, condExp_nonneg (μ := μ) (m := ℱ n) (ae_of_all _ (h0 (n + 1)))] with ω h7 h8
  exact Real.iSup_le h7 h8

end Supremum

section Count

variable {S : Type u} [MeasurableSpace S] {P Q : Measure (ℕ → S)} {B : Set S} {D D₀ : Set (Set S)}

 
noncomputable def countError (P : Measure (ℕ → S)) (B : Set S) (n : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ i ∈ Finset.range n, hit B i ω - n * prediction P B n ω

variable [IsProbabilityMeasure P]



theorem martingale_countError (hP : IsCid P) (hB : MeasurableSet B) :
    Martingale (countError P B) (prefixFiltration S) P := by
  have hs (n : ℕ) : StronglyMeasurable[prefixFiltration S n]
      fun ω => ∑ i ∈ Finset.range n, hit B i ω :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      stronglyMeasurable_hit hB (Finset.mem_range.1 hi)
  have hsi (n : ℕ) : Integrable (fun ω => ∑ i ∈ Finset.range n, hit B i ω) P :=
    integrable_finsetSum _ fun i _ => integrable_hit hB i
  have hm := martingale_prediction hP hB
  refine martingale_nat (fun n => (hs n).sub ((hm.stronglyMeasurable n).const_mul _))
    (fun n => (hsi n).sub ((hm.integrable n).const_mul _)) fun n => ?_
  have h1 : countError P B (n + 1) = ((fun ω => ∑ i ∈ Finset.range n, hit B i ω) + hit B n) -
      ((n : ℝ) + 1) • prediction P B (n + 1) := by
    funext ω
    rw [countError, Finset.sum_range_succ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [h1]
  filter_upwards [condExp_sub ((hsi n).add (integrable_hit hB n))
      ((hm.integrable (n + 1)).smul ((n : ℝ) + 1)) (prefixFiltration S n),
    condExp_add (hsi n) (integrable_hit hB n) (prefixFiltration S n),
    condExp_smul (μ := P) ((n : ℝ) + 1) (prediction P B (n + 1)) (prefixFiltration S n),
    hm.condExp_ae_eq n.le_succ] with ω h2 h3 h4 h5
  rw [h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, condExp_of_stronglyMeasurable
    ((prefixFiltration S).le n) (hs n) (hsi n), smul_eq_mul]
  change countError P B n ω = ∑ i ∈ Finset.range n, hit B i ω + prediction P B n ω -
    ((n : ℝ) + 1) * prediction P B n ω
  rw [countError]
  ring

omit [IsProbabilityMeasure P] in
theorem ae_abs_countError_le (hD : D₀.Countable) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ B : D₀, |countError P B.1 n ω| ≤ 2 * n := by
  have := hD.to_subtype
  refine ae_all_iff.2 fun B => ?_
  filter_upwards [ae_abs_prediction_le (P := P) (B := B.1) n] with ω hω
  have h1 : |∑ i ∈ Finset.range n, hit B.1 i ω| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 := Finset.sum_le_card_nsmul (Finset.range n) (fun i => |hit B.1 i ω|) 1
      fun i _ => abs_hit_le i ω
    rwa [Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : |(n : ℝ) * prediction P B.1 n ω| ≤ n := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right n.cast_nonneg hω
  exact (abs_sub _ _).trans (by linarith)

 
theorem countError_ae_eq (hP : IsCid P) (hB : MeasurableSet B) (n : ℕ) :
    countError P B n =ᵐ[P] fun ω => √n * (P[samplingError B n | prefixFiltration S n]) ω := by
  filter_upwards [condExp_samplingError_of_isCid hP hB n] with ω hω
  rw [hω, ← mul_assoc, Real.mul_self_sqrt n.cast_nonneg, countError, mul_sub, frequency_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]

 
theorem classNorm_countError_ae_eq (hP : IsCid P) (hD : Determines D₀ D) (n : ℕ) :
    (fun ω => ⨆ B : D₀, |countError P B.1 n ω|) =ᵐ[P] fun ω => √n * meanErrorNorm P D₀ n ω := by
  have := hD.countable.to_subtype
  have h1 : ∀ᵐ ω ∂P, ∀ B : D₀, countError P B.1 n ω =
      √n * (P[samplingError B.1 n | prefixFiltration S n]) ω :=
    ae_all_iff.2 fun B => countError_ae_eq hP (hD.measurableSet B (hD.subset B.2)) n
  filter_upwards [h1] with ω hω
  rw [meanErrorNorm, mul_classNorm (Real.sqrt_nonneg _)]
  exact iSup_congr fun B => by rw [hω B]

 
theorem submartingale_classNorm_countError (hP : IsCid P) (hD : Determines D₀ D) :
    Submartingale (fun n ω => ⨆ B : D₀, |countError P B.1 n ω|) (prefixFiltration S) P := by
  have := hD.countable.to_subtype
  exact submartingale_iSup_abs (b := fun n => 2 * (n : ℝ))
    (fun B : D₀ => martingale_countError hP (hD.measurableSet B (hD.subset B.2)))
    (fun n => by positivity) fun n => ae_abs_countError_le hD.countable n

 
theorem mul_classNorm_ae_eq (hP : IsCid P) (hD : Determines D₀ D) {a : ∀ n, Kernel (Fin n → S) S}
    [∀ n, IsMarkovKernel (a n)]
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P) (n : ℕ) :
    (fun ω => n * classNorm D fun B =>
      (empiricalLaw (samplePrefix n ω)).real B - (a n (samplePrefix n ω)).real B) =ᵐ[P]
        fun ω => ⨆ B : D₀, |countError P B.1 n ω| := by
  filter_upwards [predictiveError_ae_eq hP hD ha n, classNorm_countError_ae_eq hP hD n]
    with ω h1 h2
  rw [h2, ← h1, predictiveError, ← mul_assoc, Real.mul_self_sqrt n.cast_nonneg]

end Count

section Mean

variable {S : Type u} [MeasurableSpace S] {P Q : Measure (ℕ → S)} {D D₀ : Set (Set S)}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α c₁ c₂ : ℝ}



theorem integral_classNorm_countError_le [Nonempty D₀] (hP : IsCid P) (hPQ : P ≪ Q)
    (hD : Determines D₀ D) {n : ℕ} (hα : ∀ᵐ ω ∂Q, √n * meanErrorNorm Q D₀ n ω ≤ α)
    (hW : ∫ ω, errorNorm D₀ n ω ^ 2 ∂Q ≤ c₁) (hf : MemLp (density P Q) 2 Q)
    (hr : n * (∫ ω, density P Q ω ^ 2 ∂Q -
      ∫ ω, (Q[density P Q | prefixFiltration S n]) ω ^ 2 ∂Q) ≤ c₂) :
    ∫ ω, ⨆ B : D₀, |countError P B.1 n ω| ∂P ≤ α + √c₂ * √c₁ := by
  have := hD.countable.to_subtype
  let R : (ℕ → S) → ℝ := fun ω => ⨆ B : D₀, |(P[samplingError B.1 n | prefixFiltration S n]) ω -
    (Q[samplingError B.1 n | prefixFiltration S n]) ω|
  have hbP : ∀ᵐ ω ∂P, ∀ B : D₀, |(P[samplingError B.1 n | prefixFiltration S n]) ω| ≤ √n :=
    ae_abs_condExp_le_all fun B ω => abs_samplingError_le n ω
  have hbQ : ∀ᵐ ω ∂P, ∀ B : D₀, |(Q[samplingError B.1 n | prefixFiltration S n]) ω| ≤ √n :=
    hPQ.ae_le (ae_abs_condExp_le_all fun B ω => abs_samplingError_le n ω)
  have hle : ∀ᵐ ω ∂P, ⨆ B : D₀, |countError P B.1 n ω| ≤ α + √n * R ω := by
    filter_upwards [classNorm_countError_ae_eq hP hD n, hbP, hbQ, hPQ.ae_le hα] with ω h1 h2 h3 h4
    have h5 : meanErrorNorm P D₀ n ω ≤ meanErrorNorm Q D₀ n ω + R ω :=
      classNorm_le_add (fun B hB => h2 ⟨B, hB⟩) fun B hB => h3 ⟨B, hB⟩
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg n)
    rw [mul_add] at h6
    rw [h1]
    linarith
  have hRm : AEStronglyMeasurable R P := (stronglyMeasurable_iSup_abs_sub
    (fun B : D₀ => stronglyMeasurable_condExp.mono ((prefixFiltration S).le n))
    fun B : D₀ => stronglyMeasurable_condExp.mono ((prefixFiltration S).le n)).aestronglyMeasurable
  have hR0 (ω : ℕ → S) : 0 ≤ R ω := Real.iSup_nonneg fun _ => abs_nonneg _
  have hRi : Integrable R P := by
    refine Integrable.of_bound hRm (2 * √n) ?_
    filter_upwards [hbP, hbQ] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (hR0 ω)]
    exact Real.iSup_le (fun B => (abs_sub _ _).trans (by linarith [h1 B, h2 B])) (by positivity)
  have hVm := measurable_errorNorm hD n
  have hV2 : MemLp (errorNorm D₀ n : (ℕ → S) → ℝ) 2 Q :=
    MemLp.of_bound hVm.aestronglyMeasurable (√n) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (errorNorm_nonneg n ω)]
      exact errorNorm_le n ω)
  have hfn : MemLp (Q[density P Q | prefixFiltration S n]) 2 Q := hf.condExp (by norm_num)
  have hR : ∫ ω, R ω ∂P ≤ √(∫ ω, density P Q ω ^ 2 ∂Q -
      ∫ ω, (Q[density P Q | prefixFiltration S n]) ω ^ 2 ∂Q) * √c₁ := by
    refine (integral_iSup_condExp_sub_le ((prefixFiltration S).le n) hPQ
      (fun B : D₀ => measurable_samplingError (hD.measurableSet B (hD.subset B.2)) n) hVm
      (fun B ω => abs_samplingError_le_errorNorm B.2 n ω) (errorNorm_le n)).trans ?_
    refine (ContinuationLimit.integral_mul_le_sqrt_mul_sqrt (hf.sub hfn).abs hV2).trans ?_
    have h1 := HilbertCoupling.squared_error (μ := Q) (V := density P Q) (W := fun _ => 0)
      ((prefixFiltration S).le n) hf (EventuallyEq.refl _ _) MemLp.zero aestronglyMeasurable_const
    simp only [sub_zero, Real.norm_eq_abs, sq_abs] at h1
    have h2 : ∫ ω, |density P Q - Q[density P Q | prefixFiltration S n]| ω ^ 2 ∂Q =
        ∫ ω, (density P Q ω - (Q[density P Q | prefixFiltration S n]) ω) ^ 2 ∂Q :=
      integral_congr_ae (ae_of_all _ fun ω => sq_abs _)
    rw [h2, h1]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _)
  have hYi : Integrable (fun ω => ⨆ B : D₀, |countError P B.1 n ω|) P :=
    (submartingale_classNorm_countError hP hD).integrable n
  refine (integral_mono_ae hYi ((integrable_const α).add (hRi.const_mul (√n))) hle).trans ?_
  rw [integral_add' (integrable_const α) (hRi.const_mul (√n)), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)).trans ?_)
  rw [← mul_assoc, ← Real.sqrt_mul n.cast_nonneg]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)





theorem ae_exists_tendsto_mul_classNorm (hP : IsCid P) (hPQ : P ≪ Q) (hD : Determines D₀ D)
    {a : ∀ n, Kernel (Fin n → S) S} [∀ n, IsMarkovKernel (a n)]
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hα : ∀ n : ℕ, ∀ᵐ ω ∂Q, √n * meanErrorNorm Q D₀ n ω ≤ α)
    (hW : ∀ n, ∫ ω, errorNorm D₀ n ω ^ 2 ∂Q ≤ c₁) (hf : MemLp (density P Q) 2 Q)
    (hr : ∀ n : ℕ, n * (∫ ω, density P Q ω ^ 2 ∂Q -
      ∫ ω, (Q[density P Q | prefixFiltration S n]) ω ^ 2 ∂Q) ≤ c₂) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n : ℕ => n * classNorm D fun B =>
      (empiricalLaw (samplePrefix n ω)).real B - (a n (samplePrefix n ω)).real B) atTop (𝓝 l) := by
  have := hD.countable.to_subtype
  have hY := ae_all_iff.2 fun n => mul_classNorm_ae_eq hP hD ha n
  rcases isEmpty_or_nonempty D₀ with he | he
  · filter_upwards [hY] with ω hω
    refine ⟨0, tendsto_const_nhds.congr fun n => ?_⟩
    rw [hω n, Real.iSup_of_isEmpty]
  · have hS := submartingale_classNorm_countError hP hD
    have h0 (n : ℕ) (ω : ℕ → S) : 0 ≤ ⨆ B : D₀, |countError P B.1 n ω| :=
      Real.iSup_nonneg fun _ => abs_nonneg _
    have hbd : ⨆ n, eLpNorm (fun ω => ⨆ B : D₀, |countError P B.1 n ω|) 1 P < ∞ := by
      refine (iSup_le fun n => ?_).trans_lt (ENNReal.ofReal_lt_top (r := α + √c₂ * √c₁))
      rw [eLpNorm_one_eq_lintegral_eNorm (hS.integrable n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hS.integrable n)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg (h0 n _)]
      exact integral_classNorm_countError_le hP hPQ hD (hα n) (hW n) hf (hr n)
    filter_upwards [hY, hS.exists_ae_tendsto_of_bdd hbd] with ω h1 h2
    obtain ⟨l, hl⟩ := h2
    exact ⟨l, hl.congr fun n => (h1 n).symm⟩

end Mean

end CovarianceLoss.SequenceTransfer
