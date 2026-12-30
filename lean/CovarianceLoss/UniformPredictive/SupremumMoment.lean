import CovarianceLoss.UniformLoss.ThresholdDistance
import CovarianceLoss.UniformPredictive.TailOscillation


















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.GeneralGains
open CovarianceLoss.StationaryPrediction CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

section Exponent

 
theorem exists_level_exponent {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ J : ℕ, 0 < J ∧ 1 ≤ 3 ^ J * r ∧ 3 ^ J * r ≤ 3 := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (one_le_one_div hr0 hr1) (by norm_num : (1 : ℝ) < 3)
  rw [le_div_iff₀ hr0] at h1
  rw [div_lt_iff₀ hr0] at h2
  exact ⟨n + 1, n.succ_pos, h2.le, by rw [pow_succ]; linarith⟩

variable {r : ℝ} {J : ℕ}

theorem mul_three_halves_pow_le (h : 3 ^ J * r ≤ 3) :
    r * (3 / 2) ^ J ≤ 3 * (1 / 2) ^ J := by
  have h1 : r * (3 / 2 : ℝ) ^ J = 3 ^ J * r * (1 / 2) ^ J := by
    rw [show (3 / 2 : ℝ) = 3 * (1 / 2) by norm_num, mul_pow]
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem sq_mul_six_pow_le (hr0 : 0 ≤ r) (h : 3 ^ J * r ≤ 3) :
    r ^ 2 * 6 ^ J ≤ 9 * (2 / 3) ^ J := by
  have h1 : r ^ 2 * (6 : ℝ) ^ J = (3 ^ J * r) ^ 2 * (2 / 3) ^ J := by
    rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul, show (6 : ℝ) = 3 ^ 2 * (2 / 3) by norm_num,
      mul_pow]
    ring
  rw [h1]
  have h2 : (3 ^ J * r) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  norm_num at h2
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem div_four_pow_le {s : ℝ} (hs : 0 ≤ s) (h : 1 ≤ 3 ^ J * r) :
    s / 4 ^ J ≤ s * r * (3 / 4) ^ J := by
  have h1 : s * r * (3 / 4 : ℝ) ^ J = s / 4 ^ J * (3 ^ J * r) := by
    rw [div_pow]
    ring
  rw [h1]
  exact le_mul_of_one_le_right (by positivity) h

end Exponent

section Threshold

variable {E : Type*} [MeasurableSpace E] {A p : Measure E} [IsProbabilityMeasure A]
  [IsProbabilityMeasure p] {f : E → ℝ} {b w : ℝ} {J : ℕ}

 
theorem LevelsWithin.thresholdDist_pow_four_le
    (h : LevelsWithin (levelValue b A p f (1 * 2 ^ J)) 1 J w) (hb : 0 ≤ b) (hf : Measurable f) :
    b ^ 4 * thresholdDist f A p ^ 4 ≤ 128 * w ^ 4 + 8 * (b ^ 4 / 16 ^ J) := by
  have hw : 0 ≤ w := (abs_nonneg _).trans (h.block 0 one_pos)
  have h1 : b * thresholdDist f A p ≤ 2 * w + b / 2 ^ J := by
    rw [thresholdDist, Real.mul_iSup_of_nonneg hb]
    refine ciSup_le fun t => ?_
    have h2 := h.abs_threshold_le hb hf t
    rwa [thresholdValue, abs_mul, abs_of_nonneg hb] at h2
  have h2 := pow_le_pow_left₀ (mul_nonneg hb (thresholdDist_nonneg f A p)) h1 4
  have h3 := add_pow_le (by positivity : 0 ≤ 2 * w) (by positivity : 0 ≤ b / 2 ^ J) 4
  have h4 : (b / 2 ^ J) ^ 4 = b ^ 4 / 16 ^ J := by
    rw [div_pow, ← pow_mul, mul_comm J 4, pow_mul]
    norm_num
  rw [h4] at h3
  norm_num at h3
  rw [mul_pow] at h2
  nlinarith [h2, h3, pow_nonneg hw 4]

end Threshold

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {Q : ∀ n, Kernel (Fin n → E) E} {K : ∀ n, Kernel ((Fin n → E) × E) E} {M : Kernel (ℕ → E) E}
  {γ : ℕ → ℝ} {n : ℕ} [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] [IsMarkovKernel M]
  {f : E → ℝ} {r : ℝ}

 
theorem GainTail.lintegral_thresholdDist_pow_four_le {μ : Measure (ℕ → E)} [IsProbabilityMeasure μ]
    {p : Measure E} [IsProbabilityMeasure p] (h : GainTail μ Q K M γ n p) (h0 : ∀ k, 0 ≤ γ k)
    (h1 : ∀ k, γ k ≤ 1) (hf : Measurable f) (hr0 : 0 < r)
    (hr : ∀ k, ∑ j ∈ range k, γ (n + j) ^ 2 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (thresholdDist f (M ω) p ^ 4) ∂μ ≤
      ENNReal.ofReal (2 * 10 ^ 12 * r ^ 2) := by
  rcases le_or_gt r 1 with hr1 | hr1
  swap
  · calc ∫⁻ ω, ENNReal.ofReal (thresholdDist f (M ω) p ^ 4) ∂μ ≤ ∫⁻ _, 1 ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_one₀ (thresholdDist_nonneg f _ _) (thresholdDist_le_one f _ _))
      _ = ENNReal.ofReal 1 := by rw [lintegral_one, measure_univ, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  obtain ⟨J, hJ, hJ1, hJ2⟩ := exists_level_exponent hr0 hr1
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / √r := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    positivity
  have hb2 : b ^ 2 * r = 1 := by
    rw [hb, div_pow, Real.sq_sqrt hr0.le, one_pow, one_div, inv_mul_cancel₀ hr0.ne']
  have hγ (k : ℕ) : γ (n + k) ^ 2 ≤ r :=
    (single_le_sum (f := fun j => γ (n + j) ^ 2) (fun j _ => sq_nonneg _)
      (mem_range.2 k.lt_succ_self)).trans (hr (k + 1))
  have hbK (k : ℕ) : (b * γ (n + k)) ^ 2 * (1 : ℕ) ≤ 1 := by
    rw [Nat.cast_one, mul_one, mul_pow, ← hb2]
    exact mul_le_mul_of_nonneg_left (hγ k) (sq_nonneg b)
  obtain ⟨G, hG, hG1, hG2⟩ :=
    h.exists_level_bound h0 h1 hf hr0 hr1 hr hb0 le_rfl hb2.le one_pos hJ hbK
  have hG3 : ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal (13 * 10 ^ 9) := by
    refine hG1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 := mul_three_halves_pow_le hJ2
    have e2 := sq_mul_six_pow_le hr0.le hJ2
    have e3 : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e4 : (2 / 3 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Nat.cast_one, div_one, one_pow, mul_one, one_pow, mul_one]
    linarith
  have h16 : 1 / (16 : ℝ) ^ J ≤ r ^ 2 := by
    have e1 : (3 : ℝ) ^ J * r ≤ 4 ^ J * r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) J) hr0.le
    have e2 : (16 : ℝ) ^ J = 4 ^ J * 4 ^ J := by
      rw [← mul_pow]
      norm_num
    rw [div_le_iff₀ (by positivity), e2]
    nlinarith [hJ1.trans e1]
  have hbr : b ^ 4 * r ^ 2 = 1 := by
    rw [show b ^ 4 * r ^ 2 = (b ^ 2 * r) ^ 2 by ring, hb2, one_pow]
  have h3 : ∀ᵐ ω ∂μ, ENNReal.ofReal (thresholdDist f (M ω) p ^ 4) ≤
      ENNReal.ofReal (128 * r ^ 2) * G ω + ENNReal.ofReal (8 * r ^ 2) := by
    filter_upwards [hG2] with ω hω
    rcases eq_or_ne (G ω) ∞ with h4 | h4
    · rw [h4, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]
      exact le_top
    · obtain ⟨w, hw⟩ : ∃ w, w = (G ω).toReal ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := hw ▸ Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hw4 : w ^ 4 = (G ω).toReal := by
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
      have h5 := (hω.levelsWithin hw0
        (by rw [hw4, ENNReal.ofReal_toReal h4])).thresholdDist_pow_four_le hb0 hf
      rw [hw4] at h5
      have h6 : thresholdDist f (M ω) p ^ 4 ≤ 128 * r ^ 2 * (G ω).toReal + 8 * r ^ 2 := by
        calc thresholdDist f (M ω) p ^ 4 = b ^ 4 * thresholdDist f (M ω) p ^ 4 * r ^ 2 := by
              rw [mul_right_comm, hbr, one_mul]
          _ ≤ (128 * (G ω).toReal + 8 * (b ^ 4 / 16 ^ J)) * r ^ 2 :=
              mul_le_mul_of_nonneg_right h5 (sq_nonneg r)
          _ = 128 * r ^ 2 * (G ω).toReal + 8 * (b ^ 4 * r ^ 2) * (1 / 16 ^ J) := by ring
          _ ≤ _ := by
              rw [hbr]
              linarith
      refine (ENNReal.ofReal_le_ofReal h6).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal h4]
  calc ∫⁻ ω, ENNReal.ofReal (thresholdDist f (M ω) p ^ 4) ∂μ ≤
        ∫⁻ ω, (ENNReal.ofReal (128 * r ^ 2) * G ω + ENNReal.ofReal (8 * r ^ 2)) ∂μ :=
        lintegral_mono_ae h3
    _ = ENNReal.ofReal (128 * r ^ 2) * ∫⁻ ω, G ω ∂μ + ENNReal.ofReal (8 * r ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hG, lintegral_const,
          measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (128 * r ^ 2) * ENNReal.ofReal (13 * 10 ^ 9) +
          ENNReal.ofReal (8 * r ^ 2) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg r])



theorem lintegral_thresholdDist_pow_four_le {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
    (h : GainRecursion P Q K γ) (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hr0 : 0 < r)
    (hr : ∀ k, ∑ j ∈ range k, γ (n + j) ^ 2 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (thresholdDist f (M ω) (Q n (samplePrefix n ω)) ^ 4) ∂P ≤
      ENNReal.ofReal (2 * 10 ^ 12 * r ^ 2) := by
  have hn : Measurable (samplePrefix n : (ℕ → E) → Fin n → E) := measurable_samplePrefix n
  have hκ := hasCondDistrib_condDistrib (P := P) (Y := (id : (ℕ → E) → ℕ → E)) hn.aemeasurable
    aemeasurable_id
  have hF : Measurable fun z : (Fin n → E) × (ℕ → E) =>
      ENNReal.ofReal (thresholdDist f (M z.2) (Q n z.1) ^ 4) :=
    ((measurable_thresholdDist hf (M.comap Prod.snd measurable_snd)
      ((Q n).comap Prod.fst measurable_fst)).pow_const 4).ennreal_ofReal
  rw [← lintegral_restart hn hκ hF]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2 * 10 ^ 12 * r ^ 2)) ?_).trans_eq ?_
  · filter_upwards [ae_gainTail h hM n hκ] with x hx
    exact hx.lintegral_thresholdDist_pow_four_le h.nonneg h.le_one hf hr0 hr
  · have : IsProbabilityMeasure (P.map (samplePrefix n)) :=
      (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).2 inferInstance
    rw [lintegral_const, measure_univ, mul_one]

end CovarianceLoss.UniformPredictive
