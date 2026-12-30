import CovarianceLoss.Interior.VanishingDisplacement
import CovarianceLoss.UniformLoss.LevelOscillation
import CovarianceLoss.UniformLoss.Projection
import CovarianceLoss.UniformLoss.ThresholdLoss



















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.DistributionLimit CovarianceLoss.UniformLoss

open scoped ENNReal

universe u



theorem exists_thresholds {E : Type u} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q]
    (f : E → ℝ) {K : ℕ} (hK : 0 < K) :
    ∃ (τ : ℚ → Fin K) (σ : Fin K → ℚ), ∀ r : ℚ,
      blockIndex K (featureLevel q f (σ (τ r))) = blockIndex K (featureLevel q f r) := by
  classical
  let τ : ℚ → Fin K := fun r => ⟨blockIndex K (featureLevel q f r),
    lt_of_le_of_lt (blockIndex_le K _) (Nat.sub_lt hK Nat.one_pos)⟩
  let σ : Fin K → ℚ := fun k => if h : ∃ r, τ r = k then h.choose else 0
  refine ⟨τ, σ, fun r => ?_⟩
  have h1 : ∃ r', τ r' = τ r := ⟨r, rfl⟩
  have h2 : σ (τ r) = h1.choose := dite_eq_left h1
  have h3 := congrArg Fin.val h1.choose_spec
  rw [h2]
  exact h3

 
theorem le_of_cube_bound {L s w v : ℝ} (hs : 0 < s) (hv : 0 < v) (hv1 : v ≤ 1) (hw : w ≤ v ^ 3)
    (h : ∀ K : ℕ, 0 < K → L ≤ 14400 * √(1 / K + 1 / s) + 3 * (K * w)) :
    L ≤ 14406 * v + 14400 / √s := by
  have h1 : 1 ≤ 1 / v ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hv.le hv1
  have h2 : 1 / v ^ 2 ≤ (⌈1 / v ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (⌈1 / v ^ 2⌉₊ : ℝ) ≤ 2 / v ^ 2 := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
    calc (⌈1 / v ^ 2⌉₊ : ℝ) ≤ 1 / v ^ 2 + 1 := this
      _ ≤ 1 / v ^ 2 + 1 / v ^ 2 := by linarith
      _ = 2 / v ^ 2 := by ring
  have hK : 0 < ⌈1 / v ^ 2⌉₊ := Nat.ceil_pos.2 (zero_lt_one.trans_le h1)
  have hK' : (0 : ℝ) < (⌈1 / v ^ 2⌉₊ : ℝ) := by exact_mod_cast hK
  have h4 : 1 / (⌈1 / v ^ 2⌉₊ : ℝ) ≤ v ^ 2 := by
    rw [div_le_iff₀ hK']
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have h5 : √(1 / (⌈1 / v ^ 2⌉₊ : ℝ) + 1 / s) ≤ v + 1 / √s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 : (1 / √s) ^ 2 = 1 / s := by rw [div_pow, one_pow, Real.sq_sqrt hs.le]
    have h7 : 0 ≤ v * (1 / √s) := by positivity
    nlinarith
  have h6 : (⌈1 / v ^ 2⌉₊ : ℝ) * w ≤ 2 * v := by
    calc (⌈1 / v ^ 2⌉₊ : ℝ) * w ≤ (⌈1 / v ^ 2⌉₊ : ℝ) * v ^ 3 := mul_le_mul_of_nonneg_left hw hK'.le
      _ ≤ 2 / v ^ 2 * v ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * v := by field_simp
  have h7 := h _ hK
  rw [show 14400 / √s = 14400 * (1 / √s) by ring]
  linarith

theorem le_of_forall_blocks {L s w : ℝ} (hs : 0 < s) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h : ∀ K : ℕ, 0 < K → L ≤ 14400 * √(1 / K + 1 / s) + 3 * (K * w)) :
    L ≤ 14406 * w ^ (1 / 3 : ℝ) + 14400 / √s := by
  rcases hw0.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by norm_num), mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : 0 < min 1 (ε / 14406) := lt_min one_pos (by positivity)
    have h2 := le_of_cube_bound hs h1 (min_le_left _ _) (by rw [← h0]; positivity) h
    have h3 : 14406 * min 1 (ε / 14406) ≤ ε := by
      have := min_le_right 1 (ε / 14406)
      linarith
    linarith
  · refine le_of_cube_bound hs (Real.rpow_pos_of_pos h0 _) (Real.rpow_le_one hw0 hw1 (by norm_num))
      (le_of_eq ?_) h
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]
    norm_num

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

 
theorem lintegral_thresholdDist_le_of_net (n : ℕ) (x : Fin n → E) (hf : Measurable f)
    (h1 : 1 ≤ a + n) {κ : Type*} [Fintype κ] {K : ℕ} (hK : 0 < K) (τ : ℚ → κ) (σ : κ → ℚ)
    (hσ : ∀ r : ℚ, blockIndex K (featureLevel (R.opinion n x) f (σ (τ r))) =
      blockIndex K (featureLevel (R.opinion n x) f r)) :
    ∫⁻ ω, ENNReal.ofReal (n * thresholdDist f (R.limitLaw ha n x ω)
        (initialMeasure (Fin n → E) E ω) ^ 2) ∂R.jointLaw ha n x ≤
      ENNReal.ofReal (14400 * √(1 / K + 1 / (a + n)) +
        3 * ∑ k, R.featureLoss (thresholdFeature f (σ k)) n x) := by
  let μ := R.jointLaw ha n x
  let M := initialMeasure (Fin n → E) E
  let A : ℚ → Set E := fun r => {y | f y ≤ r}
  let Z : ℚ → CoupledPath (Fin n → E) E → ℝ := fun r ω =>
    √n * ((M ω).real (A r) - (R.opinion n x).real (A r))
  let Z' : ℚ → CoupledPath (Fin n → E) E → ℝ := fun r ω =>
    √n * ((R.limitLaw ha n x ω).real (A r) - (R.opinion n x).real (A r))
  let ρ : ℚ → ℚ := fun r => σ (τ r)
  let O : CoupledPath (Fin n → E) E → ℝ := fun ω =>
    levelOscillation (a + n) (R.opinion n x) f ρ (latent 0 ω)
  have hs : 0 < a + n := zero_lt_one.trans_le h1
  have hA (r : ℚ) : MeasurableSet (A r) := measurableSet_le hf measurable_const
  have hM (r : ℚ) : Measurable fun ω => (M ω).real (A r) :=
    (M.measurable_coe (hA r)).ennreal_toReal
  have hMb (r : ℚ) : MemLp (fun ω => (M ω).real (A r)) 2 μ :=
    MemLp.of_bound (hM r).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hZ (r : ℚ) : MemLp (Z r) 2 μ := ((hMb r).sub (memLp_const _)).const_mul √n
  have hOm : Measurable O :=
    (measurable_levelOscillation hf (a + n) (R.opinion n x) ρ).comp (measurable_latent 0)
  have hO : MemLp O 2 μ := MemLp.of_bound hOm.aestronglyMeasurable (2 * √(a + n))
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (levelOscillation_nonneg _ _ _)]
      exact levelOscillation_le _ _ _)
  have hosc (r : ℚ) : ∀ᵐ ω ∂μ, |Z r ω - Z (σ (τ r)) ω| ≤ O ω := by
    refine ae_of_all _ fun ω => ?_
    refine le_trans ?_ (le_levelOscillation (R.opinion n x) ρ (latent 0 ω) r)
    have h2 : √(n : ℝ) ≤ √(a + n) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Z r ω - Z (σ (τ r)) ω = √n * (((M ω).real (A r) - (R.opinion n x).real (A r)) -
        ((M ω).real (A (ρ r)) - (R.opinion n x).real (A (ρ r)))) := by
      simp only [Z, ρ]
      ring
    have h4 : levelPath (a + n) (R.opinion n x) f (latent 0 ω) r -
        levelPath (a + n) (R.opinion n x) f (latent 0 ω) (ρ r) =
          √(a + n) * (((M ω).real (A r) - (R.opinion n x).real (A r)) -
            ((M ω).real (A (ρ r)) - (R.opinion n x).real (A (ρ r)))) := by
      rw [levelPath, levelPath, ← mul_sub]
      rfl
    rw [h3, h4, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hmain := lintegral_iSup_sq_condExp_sub_le hZ hO (fun r => condExp_mul_sub_const
    (iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le) ((hMb r).integrable one_le_two)
    (R.limitLaw_real_ae_eq ha n x (hA r)) √n ((R.opinion n x).real (A r))) τ σ hosc
  have hdiff (r : ℚ) (ω : CoupledPath (Fin n → E) E) : (Z' r ω - Z r ω) ^ 2 =
      n * ((R.limitLaw ha n x ω).real (A r) - (M ω).real (A r)) ^ 2 := by
    simp only [Z, Z']
    rw [← mul_sub, sub_sub_sub_cancel_right, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hO2 : ∫ ω, O ω ^ 2 ∂μ ≤ 2400 * √(1 / K + 1 / (a + n)) := by
    have h2 := integral_sq_levelOscillation_le h1 (R.opinion n x) hf hK hσ
    rw [← R.map_latent_zero ha n x, integral_map (measurable_latent 0).aemeasurable
      ((measurable_levelOscillation hf (a + n) (R.opinion n x) ρ).pow_const 2).aestronglyMeasurable]
      at h2
    exact h2
  calc ∫⁻ ω, ENNReal.ofReal (n * thresholdDist f (R.limitLaw ha n x ω) (M ω) ^ 2) ∂μ ≤
        ∫⁻ ω, ⨆ r, ENNReal.ofReal ((Z' r ω - Z r ω) ^ 2) ∂μ := by
        refine lintegral_mono fun ω => ?_
        simp only [hdiff]
        exact ofReal_mul_sq_thresholdDist_le hf _ _ (Nat.cast_nonneg n)
    _ ≤ _ := hmain
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 (k : κ) : ∫ ω, (Z' (σ k) ω - Z (σ k) ω) ^ 2 ∂μ =
            R.featureLoss (thresholdFeature f (σ k)) n x := by
          rw [R.featureLoss_threshold ha n x hf]
          exact integral_congr_ae (ae_of_all _ fun ω => hdiff (σ k) ω)
        rw [sum_congr rfl fun k _ => h2 k]
        linarith

 
theorem measurable_limitDist (n : ℕ) (x : Fin n → E) (hf : Measurable f) :
    Measurable fun ω => thresholdDist f (R.limitLaw ha n x ω) (initialMeasure (Fin n → E) E ω) :=
  measurable_thresholdDist hf _ _

theorem integrable_sq_limitDist (n : ℕ) (x : Fin n → E) (hf : Measurable f) :
    Integrable (fun ω => n * thresholdDist f (R.limitLaw ha n x ω)
      (initialMeasure (Fin n → E) E ω) ^ 2) (R.jointLaw ha n x) := by
  refine Integrable.const_mul ?_ _
  refine Integrable.of_bound ((R.measurable_limitDist ha n x hf).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (thresholdDist_nonneg _ _ _) (thresholdDist_le_one _ _ _)

 
theorem featureLoss_threshold_le (n : ℕ) (x : Fin n → E) (hf : Measurable f) (t : ℝ) :
    R.featureLoss (thresholdFeature f t) n x ≤ ∫ ω, n * thresholdDist f (R.limitLaw ha n x ω)
      (initialMeasure (Fin n → E) E ω) ^ 2 ∂R.jointLaw ha n x := by
  rw [R.featureLoss_threshold ha n x hf]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
    (R.integrable_sq_limitDist ha n x hf) (ae_of_all _ fun ω => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_thresholdDist f _ _ t) 2

 
theorem integral_thresholdDist_le_of_net (n : ℕ) (x : Fin n → E) (hf : Measurable f)
    (h1 : 1 ≤ a + n) {κ : Type*} [Fintype κ] {K : ℕ} (hK : 0 < K) (τ : ℚ → κ) (σ : κ → ℚ)
    (hσ : ∀ r : ℚ, blockIndex K (featureLevel (R.opinion n x) f (σ (τ r))) =
      blockIndex K (featureLevel (R.opinion n x) f r)) :
    ∫ ω, n * thresholdDist f (R.limitLaw ha n x ω) (initialMeasure (Fin n → E) E ω) ^ 2
        ∂R.jointLaw ha n x ≤
      14400 * √(1 / K + 1 / (a + n)) + 3 * ∑ k, R.featureLoss (thresholdFeature f (σ k)) n x := by
  have h2 (t : ℝ) : 0 ≤ R.featureLoss (thresholdFeature f t) n x := by
    rw [R.featureLoss_threshold ha n x hf]
    exact integral_nonneg fun ω => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
    (R.integrable_sq_limitDist ha n x hf).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity)
    (mul_nonneg zero_le_three (sum_nonneg fun k _ => h2 _)))
    (R.lintegral_thresholdDist_le_of_net ha n x hf h1 hK τ σ hσ)




theorem integral_thresholdDist_le (n : ℕ) (x : Fin n → E) (hf : Measurable f) {w : ℝ}
    (hw : ∀ t, R.featureLoss (thresholdFeature f t) n x ≤ w) :
    ∫ ω, n * thresholdDist f (R.limitLaw ha n x ω) (initialMeasure (Fin n → E) E ω) ^ 2
        ∂R.jointLaw ha n x ≤ 14406 * w ^ (1 / 3 : ℝ) + 14400 / √(a + n) := by
  have h0 (t : ℝ) : 0 ≤ R.featureLoss (thresholdFeature f t) n x := by
    rw [R.featureLoss_threshold ha n x hf]
    exact integral_nonneg fun ω => by positivity
  have hw0 : 0 ≤ w := (h0 0).trans (hw 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (0 : ℝ) ≤ 14406 * w ^ (1 / 3 : ℝ) + 14400 / √(a + (0 : ℕ)) := by positivity
    simpa using h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 (t : ℝ) : R.featureLoss (thresholdFeature f t) n x ≤ min w 1 := by
    refine le_min (hw t) ?_
    have h2 := Interior.featureLoss_le (R := R) ha.le (stronglyMeasurable_thresholdFeature hf t)
      (norm_thresholdFeature_le f t) n x
    rwa [one_pow] at h2
  refine (le_of_forall_blocks (w := min w 1) (by linarith) (le_min hw0 zero_le_one)
    (min_le_right _ _) fun K hK => ?_).trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min hw0 zero_le_one) (min_le_left _ _) (by norm_num))
        (by norm_num)) le_rfl)
  obtain ⟨τ, σ, hσ⟩ := exists_thresholds (R.opinion n x) f hK
  refine (R.integral_thresholdDist_le_of_net ha n x hf (by linarith) hK τ σ hσ).trans ?_
  have h2 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin K))) => h1 (σ k)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

end CovarianceLoss.GaussianInterval.HarmonicRule
