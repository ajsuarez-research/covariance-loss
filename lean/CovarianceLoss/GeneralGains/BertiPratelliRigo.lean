import CovarianceLoss.GeneralGains.KernelRule
import CovarianceLoss.GeneralGains.StableVector



























namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

section Scales

variable {q : ℕ → ℝ} {b c : ℝ}

 
theorem GainConditions.isScale (h : GainConditions q) :
    IsScale (fun n => 1 - q n) (norming q) 1 := by
  refine ⟨h.summable, ?_, squeeze_zero (fun n => ?_) (fun n => ?_) h.negligible⟩
  · exact tendsto_const_nhds.congr fun n =>
      (norming_sq_mul_tailSq h.summable h.lt_one n).symm
  · exact mul_nonneg (abs_nonneg _) (Real.iSup_nonneg fun k => sub_nonneg.2 (h.lt_one _).le)
  · rw [abs_of_nonneg (norming_nonneg q n), Real.mul_iSup_of_nonneg (norming_nonneg q n)]
    exact ciSup_le fun k => h.norming_mul_le n k

 
theorem isScale_rpow (h : GainCondition q b c) (h1 : ∀ n, q n ≤ 1) :
    IsScale (fun n => 1 - q n) (fun n : ℕ => (n : ℝ) ^ (b - 1 / 2)) (c ^ 2 / (2 * b - 1)) := by
  obtain ⟨h2, h3⟩ := tendsto_rpow_mul_tailSq h
  have hb : 0 < b - 1 / 2 := by linarith [h.1]
  refine ⟨h2, h3.congr fun n => ?_, ?_⟩
  · rw [tailSq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 2
    push_cast
    ring
  · obtain ⟨C, hC0, hC⟩ := exists_gain_le h h1
    have h4 : Tendsto (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h5 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using ((tendsto_rpow_neg_atTop one_half_pos).comp h5).const_mul C
    refine squeeze_zero (fun n => mul_nonneg (abs_nonneg _)
      (Real.iSup_nonneg fun k => sub_nonneg.2 (h1 _))) (fun n => ?_) h4
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h5 : ⨆ k, (1 - q (n + k)) ≤ C * ((n : ℝ) + 1) ^ (-b) := ciSup_le fun k => hC n k
    have h6 : (n : ℝ) ^ (b - 1 / 2) ≤ ((n : ℝ) + 1) ^ (b - 1 / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hb.le
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    refine (mul_le_mul h6 h5 (Real.iSup_nonneg fun k => sub_nonneg.2 (h1 _))
      (Real.rpow_nonneg hn.le _)).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.rpow_add hn]
    congr 2
    ring

end Scales

variable {E : Type u} [MeasurableSpace E] {P : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E}
  {α : Kernel E E} {M : Kernel (ℕ → E) E} {q d : ℕ → ℝ} {f : E → ℝ} {b c : ℝ}

 
noncomputable def limitVariance (α : Kernel E E) (m : Measure E) (f : E → ℝ) : ℝ :=
  ∫ y, cellMean α f y ^ 2 ∂m - (∫ y, f y ∂m) ^ 2

theorem limitCovariance_self {ι : Type*} (m : Measure E) (φ : ι → E → ℝ) (i : ι) :
    limitCovariance α m φ i i = limitVariance α m (φ i) := by
  simp only [limitCovariance, Matrix.of_apply, limitVariance, sq]

theorem measurable_limitCovariance [IsSFiniteKernel M] {ι : Type*} {φ : ι → E → ℝ}
    (hφ : ∀ i, Measurable (φ i)) : Measurable fun ω => limitCovariance α (M ω) φ := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have h1 {f : E → ℝ} (hf : Measurable f) : Measurable fun ω => ∫ y, f y ∂M ω :=
    (hf.stronglyMeasurable.integral_kernel (κ := M)).measurable
  exact (h1 ((measurable_cellMean (hφ i)).mul (measurable_cellMean (hφ j)))).sub
    ((h1 (hφ i)).mul (h1 (hφ j)))

namespace IsKernelRule

variable [IsProbabilityMeasure P] [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel α]
  [IsMarkovKernel M] [StandardBorelSpace E] [Nonempty E]

section Vectors

variable {ι : Type*} [Fintype ι] {φ : ι → E → ℝ}

omit [IsProbabilityMeasure P] [IsMarkovKernel M] [StandardBorelSpace E] [Nonempty E]
  [Fintype ι] in
theorem measurable_predictiveErrors (hφ : ∀ i, Measurable (φ i)) (n : ℕ) :
    Measurable (predictiveErrors Q M d φ n) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
    (((stronglyMeasurable_forecast (hφ i) n).mono ((prefixFiltration E).le n)).measurable.sub
      (stronglyMeasurable_integral_directing (hφ i)).measurable).const_mul (d n))

variable [DecidableEq ι]




theorem ae_tendsto_condLaw (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1)
    (hd : IsScale (fun n => 1 - q n) d c) (hM : IsDirectingMeasure P Q M)
    (hφ : ∀ i, Measurable (φ i)) (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C)
    {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (predictiveErrors Q M d φ n) (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, (limitCovariance α (M ω) φ).PosSemidef ∧
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (c • limitCovariance α (M ω) φ)).toProbabilityMeasure) := by
  choose B hB using hC
  have hC' (i : ι) (y : E) : |φ i y| ≤ ∑ j, |B j| :=
    ((hB i y).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine (h.gainRecursion h0 h1).ae_tendsto_condLaw hd.neg hφ hC'
    (Θ := fun i ω => ∫ y, φ i y ∂M ω)
    (fun i => (stronglyMeasurable_integral_directing (hφ i)).measurable)
    (fun i => ae_tendsto_forecast hM (hφ i) (hC' i)) (S := fun ω => limitCovariance α (M ω) φ)
    (fun i j => h.ae_tendsto_rowCovariance h0 h1 hM (hφ i) (hC' i) (hφ j) (hC' j)) fun n => ?_
  have h2 : scaledErrors Q (fun n => -d n) φ (fun i ω => ∫ y, φ i y ∂M ω) n =
      predictiveErrors Q M d φ n := funext fun ω => (predictiveErrors_eq φ n ω).symm
  rw [h2]
  exact hκ n

 
theorem vectorStableLimit (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1)
    (hd : IsScale (fun n => 1 - q n) d c) (hM : IsDirectingMeasure P Q M)
    (hφ : ∀ i, Measurable (φ i)) (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    VectorStableLimit P (predictiveErrors Q M d φ)
      (gaussianKernel ((measurable_limitCovariance (α := α) (M := M) hφ).const_smul c)) := by
  have hD (n : ℕ) := measurable_predictiveErrors (Q := Q) (M := M) (d := d) hφ n
  have hκ (n : ℕ) : HasCondDistrib (predictiveErrors Q M d φ n) (samplePrefix n)
      (condDistrib (predictiveErrors Q M d φ n) (samplePrefix n) P) P :=
    hasCondDistrib_condDistrib (measurable_samplePrefix n).aemeasurable (hD n).aemeasurable
  exact vectorStableLimit_of_condLaw (ℱ := prefixFiltration E)
    (Agreement.Probability.iSup_prefixFiltration E) measurable_samplePrefix (fun n => rfl) hD hκ
      ((h.ae_tendsto_condLaw h0 h1 hd hM hφ hC hκ).mono fun ω hω => hω.2)

end Vectors




theorem ae_tendsto_condExp (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1)
    (hd : IsScale (fun n => 1 - q n) d c) (hM : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hC : ∃ C, ∀ y, |f y| ≤ C) (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (P[fun ω => g (d n * (forecast Q f n ω - ∫ y, f y ∂M ω)) |
      prefixFiltration E n]) ω) atTop
        (𝓝 (∫ x, g x ∂gaussianReal 0 (c * limitVariance α (M ω) f).toNNReal)) := by
  obtain ⟨C, hC⟩ := hC
  have hm : Measurable fun ω => ∫ y, f y ∂M ω :=
    (stronglyMeasurable_integral_directing hf).measurable
  have hD (n : ℕ) : Measurable fun ω => d n * (forecast Q f n ω - ∫ y, f y ∂M ω) :=
    (((stronglyMeasurable_forecast hf n).mono ((prefixFiltration E).le n)).measurable.sub
      hm).const_mul (d n)
  have h2 (n : ℕ) : (fun ω => -d n * ((∫ y, f y ∂M ω) - forecast Q f n ω)) =
      fun ω => d n * (forecast Q f n ω - ∫ y, f y ∂M ω) := by
    funext ω
    ring
  have hκ (n : ℕ) : HasCondDistrib (fun ω => d n * (forecast Q f n ω - ∫ y, f y ∂M ω))
      (samplePrefix n) (condDistrib (fun ω => d n * (forecast Q f n ω - ∫ y, f y ∂M ω))
        (samplePrefix n) P) P :=
    hasCondDistrib_condDistrib (measurable_samplePrefix n).aemeasurable (hD n).aemeasurable
  have hV := h.ae_tendsto_rowCovariance h0 h1 hM hf hC hf hC
  have h3 := (h.gainRecursion h0 h1).ae_tendsto_condLaw_real hd.neg hf hC hm
    (ae_tendsto_forecast hM hf hC) (V := fun ω => limitVariance α (M ω) f)
      (hV.mono fun ω hω => by simpa only [limitVariance, sq] using hω)
        (κ := fun n => condDistrib (fun ω => d n * (forecast Q f n ω - ∫ y, f y ∂M ω))
          (samplePrefix n) P) fun n => by
      rw [h2]
      exact hκ n
  exact ae_tendsto_condExp_of_condLaw measurable_samplePrefix hD hκ
    (N := fun ω => (gaussianReal 0 (c * limitVariance α (M ω) f).toNNReal).toProbabilityMeasure)
      h3 g



theorem ae_tendsto_condExp_of_gainConditions (h : IsKernelRule P Q α q) (hq : GainConditions q)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hC : ∃ C, ∀ y, |f y| ≤ C)
    (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[fun ω => g (norming q n * (forecast Q f n ω - ∫ y, f y ∂M ω)) | prefixFiltration E n]) ω)
        atTop (𝓝 (∫ x, g x ∂gaussianReal 0 (limitVariance α (M ω) f).toNNReal)) := by
  simpa only [one_mul] using h.ae_tendsto_condExp (fun n => (hq.pos n).le)
    (fun n => (hq.lt_one n).le) hq.isScale hM hf hC g

 
theorem central_limit (h : IsKernelRule P Q α q) (hq : GainConditions q) :
    ∃ (μ : Kernel (ℕ → E) E) (_ : IsMarkovKernel μ),
      (∀ f : E → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
        ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q f n ω) atTop (𝓝 (∫ y, f y ∂μ ω))) ∧
      (∀ f : E → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
        ∀ g : BoundedContinuousFunction ℝ ℝ, TendstoInMeasure P
          (fun n => P[fun ω => g (norming q n * (forecast Q f n ω - ∫ y, f y ∂μ ω)) |
            prefixFiltration E n]) atTop
          fun ω => ∫ x, g x ∂gaussianReal 0 (limitVariance α (μ ω) f).toNNReal) ∧
      ∀ (p : ℕ) (φ : Fin p → E → ℝ) (hφ : ∀ i, Measurable (φ i)),
        (∀ i, ∃ C, ∀ y, |φ i y| ≤ C) → VectorStableLimit P (predictiveErrors Q μ (norming q) φ)
          (gaussianKernel (measurable_limitCovariance (α := α) (M := μ) hφ)) := by
  have h0 (n : ℕ) : 0 ≤ q n := (hq.pos n).le
  have h1 (n : ℕ) : q n ≤ 1 := (hq.lt_one n).le
  obtain ⟨μ, hμ, hM⟩ := h.exists_isDirectingMeasure h0 h1
  refine ⟨μ, hμ, fun f hf ⟨C, hC⟩ => ae_tendsto_forecast hM hf hC, fun f hf hC g => ?_,
    fun p φ hφ hC => ?_⟩
  · exact tendstoInMeasure_of_tendsto_ae (fun n => integrable_condExp.aestronglyMeasurable)
      (h.ae_tendsto_condExp_of_gainConditions hq hM hf hC g)
  · simpa only [one_smul] using h.vectorStableLimit h0 h1 hq.isScale hM hφ hC



theorem vectorStableLimit_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → E → ℝ}
    (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1) (hq : GainCondition q b c)
    (hM : IsDirectingMeasure P Q M) (hφ : ∀ i, Measurable (φ i))
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    VectorStableLimit P (predictiveErrors Q M (fun n : ℕ => (n : ℝ) ^ (b - 1 / 2)) φ)
      (gaussianKernel ((measurable_limitCovariance (α := α) (M := M) hφ).const_smul
        (c ^ 2 / (2 * b - 1)))) :=
  h.vectorStableLimit h0 h1 (isScale_rpow hq h1) hM hφ hC

end IsKernelRule

end CovarianceLoss.GeneralGains
