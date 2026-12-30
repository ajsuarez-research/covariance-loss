import CovarianceLoss.MetropolisSequences.Rule




























namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention CovarianceLoss.PersistentCoverage
open CovarianceLoss.FixedKernel CovarianceLoss.StationaryPrediction CovarianceLoss.GeneralGains
open scoped ENNReal Topology Matrix

universe u

section Covariance

variable {E : Type u} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  {H : Kernel E E} [IsMarkovKernel H] {ι : Type*} {φ : ι → E → ℝ}




noncomputable def madCovariance (H : Kernel E E) [IsMarkovKernel H] (q : Measure E)
    (φ : ι → E → ℝ) : Matrix ι ι ℝ :=
  limitCovariance (metropolisKernel H q) q φ

 
noncomputable def setIndicators (A : ι → Set E) (i : ι) : E → ℝ := (A i).indicator 1

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
theorem exists_abs_setIndicators_le (A : ι → Set E) (i : ι) :
    ∃ C, ∀ y, |setIndicators A i y| ≤ C := by
  refine ⟨1, fun y => ?_⟩
  by_cases hy : y ∈ A i <;> simp [setIndicators, hy]

theorem integral_setIndicators (m : Measure E) (A : ι → Set E) (i : ι) :
    ∫ y, setIndicators A i y ∂m = m.real (A i) :=
  integral_indicator_one (A i).to_countable.measurableSet

 
theorem madCovariance_setIndicators (q : Measure E) [IsProbabilityMeasure q] (A : ι → Set E)
    (i j : ι) : madCovariance H q (setIndicators A) i j =
      ∑' y, (metropolisKernel H q y).real (A i) * (metropolisKernel H q y).real (A j) *
        q.real {y} - q.real (A i) * q.real (A j) := by
  have h1 (y : E) : cellMean (metropolisKernel H q) (setIndicators A i) y *
      cellMean (metropolisKernel H q) (setIndicators A j) y =
        (metropolisKernel H q y).real (A i) * (metropolisKernel H q y).real (A j) := by
    rw [cellMean, cellMean, integral_setIndicators, integral_setIndicators]
  rw [madCovariance, limitCovariance, Matrix.of_apply, integral_setIndicators,
    integral_setIndicators]
  simp only [h1]
  rw [integral_countable]
  · simp only [smul_eq_mul, mul_comm]
  · refine .of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    exact (mul_le_mul measureReal_le_one measureReal_le_one measureReal_nonneg
      zero_le_one).trans_eq (one_mul 1)




theorem madCovariance_points {E : Type u} [MeasurableSpace E] [Fintype E] [DecidableEq E]
    [MeasurableSingletonClass E] {H : Kernel E E} [IsMarkovKernel H] (q : Measure E)
    [IsProbabilityMeasure q] :
    madCovariance H q (setIndicators fun y : E => {y}) =
      (Matrix.of fun y z => (metropolisKernel H q y).real {z})ᵀ *
        CovarianceOrder.probabilityCovariance (fun y => q.real {y}) *
          Matrix.of fun y z => (metropolisKernel H q y).real {z} := by
  have h1 (i : E) : ∑ y, q.real {y} * (metropolisKernel H q y).real {i} = q.real {i} := by
    have h2 := HilbertCoupling.invariant_average (comp_metropolisKernel H q)
      (Φ := ({i} : Set E).indicator (1 : E → ℝ)) .of_finite
    simp only [integral_indicator_one (measurableSet_singleton i)] at h2
    rw [integral_fintype .of_finite] at h2
    simpa only [smul_eq_mul] using h2
  ext i j
  rw [madCovariance_setIndicators, tsum_fintype, CovarianceOrder.probabilityCovariance,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  congr 1
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
    ring
  · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply]
    congr 1
    · rw [← h1 i]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    · exact (h1 j).symm



theorem posSemidef_madCovariance [Fintype ι] (H : Kernel E E) [IsMarkovKernel H] (q : Measure E)
    [IsProbabilityMeasure q] (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    (madCovariance H q φ).PosSemidef := by
  obtain ⟨P, _, h⟩ := exists_isMadSequence (p₀ := q) (H := H) (w := fun _ => 0)
    (fun _ => le_rfl) fun _ => zero_le_one
  have := isMarkovKernel_madRule (p₀ := q) (H := H) (w := fun _ => 0) (fun _ => le_rfl)
    fun _ => zero_le_one
  obtain ⟨ω, hω⟩ := (ae_posSemidef_stepCovariance
    (h.gainRecursion (fun _ => le_rfl) fun _ => zero_le_one) hC).exists
  have h1 := hω 0
  rwa [stepCovariance, sectR_madKernel, madRule_zero, ← madCovariance] at h1

 
theorem tendsto_madCovariance {p : ℕ → Measure E} [∀ n, IsProbabilityMeasure (p n)] {q : Measure E}
    [IsProbabilityMeasure q]
    (hp : ∀ y, Tendsto (fun n => (p n).real {y}) atTop (𝓝 (q.real {y})))
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    Tendsto (fun n => madCovariance H (p n) φ) atTop (𝓝 (madCovariance H q φ)) :=
  tendsto_limitCovariance hp (fun _ hy => tendsto_metropolisKernel_mass H hp hy) hC




theorem not_forall_posDef (H : Kernel E E) [IsMarkovKernel H] (q : Measure E)
    [IsProbabilityMeasure q] :
    ¬ ∀ (d : ℕ) (A : Fin (d + 1) → Set E), (madCovariance H q (setIndicators A)).PosDef := by
  intro h
  have h1 : madCovariance H q (setIndicators fun _ : Fin (0 + 1) => Set.univ) = 0 := by
    ext i j
    rw [madCovariance_setIndicators]
    simp only [probReal_univ, mul_one, one_mul, Matrix.zero_apply]
    have h2 := (indicator_mass_series q MeasurableSet.univ).2
    rw [Set.indicator_univ, probReal_univ] at h2
    rw [h2, sub_self]
  have h2 := (h 0 fun _ => Set.univ).det_pos
  rw [h1] at h2
  simp at h2

end Covariance

section Weights




structure IsLearningRate (w r : ℕ → ℝ) : Prop where
  pos : ∀ n, 1 ≤ n → 0 < w n
  lt_one : ∀ n, 1 ≤ n → w n < 1
  rate_pos : ∀ n, 1 ≤ n → 0 < r n
  rate : Tendsto (fun n => r n * ∑' k, w (n + 1 + k) ^ 2) atTop (𝓝 1)
  negligible : Tendsto (fun n => √(r n) * ⨆ k, w (n + k)) atTop (𝓝 0)

variable {w r : ℕ → ℝ}

theorem IsLearningRate.nonneg (h : IsLearningRate w r) (n : ℕ) : 0 ≤ w (n + 1) :=
  (h.pos _ (Nat.le_add_left 1 n)).le

theorem IsLearningRate.le_one (h : IsLearningRate w r) (n : ℕ) : w (n + 1) ≤ 1 :=
  (h.lt_one _ (Nat.le_add_left 1 n)).le

 
theorem IsLearningRate.isScale (h : IsLearningRate w r) :
    IsScale (fun n => w (n + 1)) (fun n => √(r n)) 1 := by
  have hidx (n k : ℕ) : w (n + 1 + k) = w (n + k + 1) := by rw [Nat.add_right_comm]
  have hrate := h.rate
  simp only [hidx] at hrate
  refine ⟨?_, hrate.congr' ?_, ?_⟩
  · by_contra hs
    have h1 (n : ℕ) : ∑' k, w (n + k + 1) ^ 2 = 0 := by
      refine tsum_eq_zero_of_not_summable fun hn => hs ?_
      refine (summable_nat_add_iff n).1 (hn.congr fun k => ?_)
      rw [add_comm n k]
    simp only [h1, mul_zero] at hrate
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hrate)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.sq_sqrt (h.rate_pos n hn).le]
  · refine squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (abs_nonneg _) (Real.iSup_nonneg fun k => h.nonneg _)) ?_ h.negligible
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left (ciSup_le fun k => ?_) (Real.sqrt_nonneg _)
    refine le_ciSup (f := fun k => w (n + k)) ⟨1, ?_⟩ (k + 1)
    rintro _ ⟨j, rfl⟩
    exact (h.lt_one _ (hn.trans (Nat.le_add_right n j))).le



theorem isLearningRate_power {α lam : ℝ} (hα : 0 < α) (hl : 1 / 2 < lam) :
    IsLearningRate (fun n => (α + n) ^ (-lam))
      fun n => (2 * lam - 1) * (n : ℝ) ^ (2 * lam - 1) := by
  have hl0 : 0 < lam := by linarith
  have h2l : 0 < 2 * lam - 1 := by linarith
  have hn1 {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn
  have hanti {m n : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m) : (α + n) ^ (-lam) ≤ (α + m) ^ (-lam) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hn1 hm])
      (by linarith [(Nat.cast_le (α := ℝ)).2 hmn]) (by linarith)
  have hg : GainCondition (fun n : ℕ => 1 - (α + (n + 1 : ℕ)) ^ (-lam)) lam 1 := by
    refine ⟨hl, one_pos, ?_⟩
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (α + (n + 1 : ℕ))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - (α + 1) / (α + (n + 1 : ℕ))) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_atTop_add_const_left _ _
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at h2
      refine h2.congr fun n => ?_
      have h3 : α + ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    have h2 := h1.rpow_const (p := lam) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h2
    refine h2.congr fun n => ?_
    have h3 : (0 : ℝ) < α + ((n + 1 : ℕ) : ℝ) := by positivity
    rw [sub_sub_cancel, Real.div_rpow (Nat.cast_nonneg n) h3.le, Real.rpow_neg h3.le,
      div_eq_mul_inv]
  refine ⟨fun n hn => Real.rpow_pos_of_pos (by linarith [hn1 hn]) _, fun n hn => ?_, fun n hn =>
    mul_pos h2l (Real.rpow_pos_of_pos (hn1 hn) _), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  · have h1 := (tendsto_rpow_mul_tailSq hg).2.const_mul (2 * lam - 1)
    rw [one_pow, mul_one_div_cancel h2l.ne'] at h1
    refine h1.congr fun n => ?_
    rw [tailSq, ← mul_assoc]
    congr 1
    refine tsum_congr fun k => ?_
    rw [sub_sub_cancel, Nat.add_right_comm]
  · have h1 : Tendsto (fun n : ℕ => √(2 * lam - 1) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop one_half_pos).comp
        tendsto_natCast_atTop_atTop).const_mul √(2 * lam - 1)
    refine squeeze_zero' ?_ ?_ h1
    · exact Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _)
        (Real.iSup_nonneg fun k => Real.rpow_nonneg (by positivity) _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h0 := hn1 hn
      have h2 : ⨆ k, (α + ((n + k : ℕ) : ℝ)) ^ (-lam) ≤ (n : ℝ) ^ (-lam) :=
        ciSup_le fun k => (hanti (Nat.le_add_right n k) hn).trans
          (Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith))
      rw [Real.sqrt_mul h2l.le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2
        (Real.sqrt_nonneg _)).trans (le_of_eq ?_)) (Real.sqrt_nonneg _)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
      congr 1
      ring

end Weights

section Limits

variable {E : Type u} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [Nonempty E]
  {p₀ : Measure E} [IsProbabilityMeasure p₀] {H : Kernel E E} [IsMarkovKernel H] {w b r : ℕ → ℝ}
  {c : ℝ} {P : Measure (ℕ → E)} [IsProbabilityMeasure P] {M : Kernel (ℕ → E) E} [IsMarkovKernel M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → E → ℝ}

namespace IsMadSequence

omit [Fintype ι] [DecidableEq ι] [Nonempty E] in
 
theorem ae_tendsto_madCovariance (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1)
    (hM : IsDirectingMeasure P (madRule p₀ H w) M) (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n => madCovariance H (madRule p₀ H w n (samplePrefix n ω)) φ) atTop
      (𝓝 (madCovariance H (M ω) φ)) := by
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  filter_upwards [ae_tendsto_mass hM] with ω hω
  exact tendsto_madCovariance hω hC

omit [Fintype ι] [DecidableEq ι] [Nonempty E] in


theorem ae_tendsto_madKernel (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1)
    (hM : IsDirectingMeasure P (madRule p₀ H w) M) :
    ∀ᵐ ω ∂P, ∀ y, (M ω).real {y} ≠ 0 → ∀ z, Tendsto (fun n =>
      (madKernel p₀ H w n (samplePrefix n ω, y)).real {z}) atTop
        (𝓝 ((metropolisKernel H (M ω) y).real {z})) := by
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  filter_upwards [ae_tendsto_mass hM] with ω hω y hy z
  simp only [madKernel_apply]
  exact tendsto_metropolisKernel_mass H hω hy z




theorem ae_tendsto_condLaw (h : IsMadSequence P p₀ H w) (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1)
    (hb : IsScale w b c) (hM : IsDirectingMeasure P (madRule p₀ H w) M)
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)}
    [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (limitErrors (madRule p₀ H w) M b φ n) (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, (madCovariance H (M ω) φ).PosSemidef ∧
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (c • madCovariance H (M ω) φ)).toProbabilityMeasure) :=
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  ae_tendsto_condLaw_of_rows (h.gainRecursion h0 h1) hb hM (L := fun ω => metropolisKernel H (M ω))
    (ae_tendsto_madKernel h0 h1 hM) hC hκ




theorem ae_tendsto_condLaw_standardized (h : IsMadSequence P p₀ H w) (h0 : ∀ n, 0 ≤ w n)
    (h1 : ∀ n, w n ≤ 1) (hb : IsScale w b c) (hM : IsDirectingMeasure P (madRule p₀ H w) M)
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)}
    [∀ n, IsMarkovKernel (κ n)] (hκ : ∀ n, HasCondDistrib
      (fun ω => whitening (madCovariance H (madRule p₀ H w n (samplePrefix n ω)) φ)
        (limitErrors (madRule p₀ H w) M b φ n ω)) (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, (madCovariance H (M ω) φ).PosDef →
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (c • (1 : Matrix ι ι ℝ))).toProbabilityMeasure) := by
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  have h2 (n : ℕ) (x : Fin n → E) : stepCovariance (madRule p₀ H w) (madKernel p₀ H w) φ n x =
      madCovariance H (madRule p₀ H w n x) φ := by
    rw [stepCovariance, sectR_madKernel, madCovariance]
  refine MetropolisSequences.ae_tendsto_condLaw_standardized (h.gainRecursion h0 h1) hb hM
    (L := fun ω => metropolisKernel H (M ω)) (ae_tendsto_madKernel h0 h1 hM) hC fun n => ?_
  simp only [h2]
  exact hκ n

 
noncomputable def setErrors (p₀ : Measure E) (H : Kernel E E) [IsMarkovKernel H] (w r : ℕ → ℝ)
    (M : Kernel (ℕ → E) E) (A : ι → Set E) (n : ℕ) (ω : ℕ → E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j => √(r n) *
    ((M ω).real (A j) - (madRule p₀ H (fun n => w (n + 1)) n (samplePrefix n ω)).real (A j))

omit [IsProbabilityMeasure p₀] [IsMarkovKernel M] [Nonempty E] [Fintype ι] [DecidableEq ι] in
theorem limitErrors_setIndicators (A : ι → Set E) (n : ℕ) :
    limitErrors (madRule p₀ H fun n => w (n + 1)) M (fun n => √(r n)) (setIndicators A) n =
      setErrors p₀ H w r M A n := by
  funext ω
  rw [limitErrors, scaledErrors, setErrors]
  simp only [forecast, integral_setIndicators]





theorem proposition_one (h : IsMadSequence P p₀ H fun n => w (n + 1)) (hw : IsLearningRate w r)
    (hM : IsDirectingMeasure P (madRule p₀ H fun n => w (n + 1)) M) (A : ι → Set E)
    {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (setErrors p₀ H w r M A n) (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
      (𝓝 (multivariateGaussian 0
        (madCovariance H (M ω) (setIndicators A))).toProbabilityMeasure) := by
  have h1 := h.ae_tendsto_condLaw hw.nonneg hw.le_one hw.isScale hM
    (exists_abs_setIndicators_le A) (κ := κ) fun n => by
      rw [limitErrors_setIndicators]
      exact hκ n
  simpa only [one_smul] using h1.mono fun ω hω => hω.2




theorem proposition_two (h : IsMadSequence P p₀ H fun n => w (n + 1)) (hw : IsLearningRate w r)
    (hM : IsDirectingMeasure P (madRule p₀ H fun n => w (n + 1)) M) (A : ι → Set E)
    {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (fun ω => whitening (madCovariance H
      (madRule p₀ H (fun n => w (n + 1)) n (samplePrefix n ω)) (setIndicators A))
        (setErrors p₀ H w r M A n ω)) (samplePrefix n) (κ n) P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => madCovariance H
      (madRule p₀ H (fun n => w (n + 1)) n (samplePrefix n ω)) (setIndicators A)) atTop
        (𝓝 (madCovariance H (M ω) (setIndicators A)))) ∧
    ∀ᵐ ω ∂P, (madCovariance H (M ω) (setIndicators A)).PosDef →
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).toProbabilityMeasure) := by
  refine ⟨ae_tendsto_madCovariance hw.nonneg hw.le_one hM (exists_abs_setIndicators_le A), ?_⟩
  have h1 := h.ae_tendsto_condLaw_standardized hw.nonneg hw.le_one hw.isScale hM
    (exists_abs_setIndicators_le A) (κ := κ) fun n => by
      rw [limitErrors_setIndicators]
      exact hκ n
  simpa only [one_smul] using h1

end IsMadSequence

end Limits

end CovarianceLoss.MetropolisSequences
