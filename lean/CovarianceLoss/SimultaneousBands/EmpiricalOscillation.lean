import CovarianceLoss.TraceClass.StrongLaw
import CovarianceLoss.UniformPredictive.ScaledOscillation

















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ}

section Levels

variable [StandardBorelSpace E] [Nonempty E]

 
theorem levelField_iid (hf : Measurable f) (L : ℕ) :
    LevelField (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) L (fun _ => 0)
      (fun k m ω => levelFunction P f L m (ω k)) (fun _ m _ => ∫ z, levelFunction P f L m z ∂P)
        where
  predicted m := {
    hit_measurable := fun k => ((measurable_levelFunction P L hf m).comp
      (measurable_snd.comp (measurable_prefix_next (Nat.lt_succ_self k)))).stronglyMeasurable
    mean_measurable := fun _ => stronglyMeasurable_const
    hit_nonneg := fun k ω => levelFunction_nonneg P L hf m _
    hit_le_one := fun k ω => levelFunction_le_one P L hf m _
    mean_nonneg := fun _ _ => integral_nonneg fun z => levelFunction_nonneg P L hf m z
    mean_le_one := fun _ _ => (integral_mono (integrable_levelFunction P L hf m P)
      (integrable_const 1) fun z => levelFunction_le_one P L hf m z).trans_eq (by simp)
    condExp_hit := fun k => condExp_prefix_next P (n := k)
      (g := fun _ y => levelFunction P f L m y)
      ((measurable_levelFunction P L hf m).comp measurable_snd).stronglyMeasurable
      (C := 1) fun _ y => abs_levelFunction_le P L hf m y }
  hit_mono k ω := levelFunction_mono P L hf (ω k)
  mean_mono _ _ m m' hm := integral_mono (integrable_levelFunction P L hf m P)
    (integrable_levelFunction P L hf m' P) fun z => levelFunction_mono P L hf z hm
  start m hm := ae_of_all _ fun _ => integral_levelFunction P L hf hm
  update k m := ae_of_all _ fun ω => by rw [zero_mul, add_zero]

omit [StandardBorelSpace E] [Nonempty E] in


theorem weightedSum_iid (hf : Measurable f) {L m : ℕ} (hm : m ≤ L) {n : ℕ} (hn : 0 < n)
    (ω : ℕ → E) :
    weightedSum (fun _ => (√n)⁻¹) (fun k ω => levelFunction P f L m (ω k))
        (fun _ _ => ∫ z, levelFunction P f L m z ∂P) n ω =
      levelValue √n (empiricalLaw (samplePrefix n ω)) P f L m := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√n)⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self]
  have h2 : (√(n : ℝ))⁻¹ * n = √n := by
    rw [← h1, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one]
  rw [weightedSum, levelValue, TraceClass.integral_empiricalLaw
    (measurable_levelFunction P L hf m).stronglyMeasurable, smul_eq_mul,
    integral_levelFunction P L hf hm, ← mul_sum, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_sub, mul_sub, ← mul_assoc (√(n : ℝ)) (n : ℝ)⁻¹, h1,
    ← mul_assoc (√(n : ℝ))⁻¹ (n : ℝ), h2]

end Levels



theorem exists_empirical_oscillation_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ {E : Type u} [MeasurableSpace E]
      [StandardBorelSpace E] [Nonempty E] (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ},
        Measurable f → (Measure.infinitePi fun _ : ℕ => P)
          {ω | ∃ s t, |P.real {z | f z ≤ s} - P.real {z | f z ≤ t}| ≤ 1 / (2 * k₀) ∧
            ε < |thresholdValue √n (empiricalLaw (samplePrefix n ω)) P f s -
              thresholdValue √n (empiricalLaw (samplePrefix n ω)) P f t|} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * (ε / 10) ^ 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * 10 ^ 9 / δ)
  have hk₀' : (0 : ℝ) < k₀ := lt_trans (by positivity) hk₀
  have hk : 0 < k₀ := Nat.cast_pos.1 hk₀'
  refine ⟨k₀, hk, k₀, fun n hn E _ _ _ P _ f hf => ?_⟩
  have hn0 : 0 < n := hk.trans_le hn
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, √n / (ε / 4) < 2 ^ (J + 1) := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (√n / (ε / 4)) (one_lt_two (α := ℝ))
    exact ⟨J, hJ.trans_le (pow_le_pow_right₀ one_le_two J.le_succ)⟩
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 10 ^ 9 * 1 ^ 4 *
      (r * (3 / 2) ^ (J + 1) + r ^ 2 * (k₀ : ℝ) ^ 2 * 6 ^ (J + 1)) ≤ δ / 2 := by
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 10 ^ 9 * ((3 / 2) ^ (J + 1) + (k₀ : ℝ) ^ 2 * 6 ^ (J + 1)) :=
      ⟨_, rfl⟩
    have hA0 : 0 < A := hA ▸ by positivity
    refine ⟨min 1 (δ / 2 / A), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, r = min 1 (δ / 2 / A) := ⟨_, rfl⟩
    have h1 : r ≤ 1 := hr ▸ min_le_left _ _
    have h0 : 0 < r := hr ▸ lt_min one_pos (by positivity)
    have h2 : r * A ≤ δ / 2 := (le_div_iff₀ hA0).1 (hr ▸ min_le_right _ _)
    have h3 : r ^ 2 ≤ r := by nlinarith
    rw [← hr]
    refine le_trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg (k₀ : ℝ)))
        (by positivity : (0 : ℝ) ≤ 6 ^ (J + 1))) _) (by positivity)) (le_of_eq ?_)) h2
    rw [hA]
    ring
  have H := levelField_iid P hf (k₀ * 2 ^ (J + 1))
  have hβ (k : ℕ) : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  have hβ2 : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn0'.le]
  obtain ⟨hW, hW1⟩ := H.integral_blockBound_le (r := r) (S := 1) (N := n)
    (β := fun _ => (√(n : ℝ))⁻¹) hk (fun _ => le_rfl) (fun k => by simpa using hr0.le) hr0 hr1
      le_rfl hβ (by rw [sum_const, card_range, nsmul_eq_mul, hβ2, mul_inv_cancel₀ hn0'.ne'])
  obtain ⟨W, hWd⟩ : ∃ W, W = blockBound k₀ (J + 1) n (fun _ => (√(n : ℝ))⁻¹)
    (fun k m (ω : ℕ → E) => levelFunction P f (k₀ * 2 ^ (J + 1)) m (ω k))
    (fun _ m _ => ∫ z, levelFunction P f (k₀ * 2 ^ (J + 1)) m z ∂P) := ⟨_, rfl⟩
  rw [← hWd] at hW hW1
  have hW0 (ω : ℕ → E) : 0 ≤ W ω := hWd ▸ blockBound_nonneg ω
  have hW2 : ∫ ω, W ω ∂(Measure.infinitePi fun _ : ℕ => P) ≤ δ := by
    refine hW1.trans ?_
    have h1 : 10 ^ 9 * (1 : ℝ) ^ 4 * (1 / (k₀ : ℝ)) ≤ δ / 2 := by
      rw [div_lt_iff₀ hδ0] at hk₀
      rw [one_pow, mul_one, mul_one_div, div_le_iff₀ hk₀']
      linarith
    calc _ = 10 ^ 9 * (1 : ℝ) ^ 4 * (1 / (k₀ : ℝ)) + 10 ^ 9 * 1 ^ 4 *
          (r * (3 / 2) ^ (J + 1) + r ^ 2 * (k₀ : ℝ) ^ 2 * 6 ^ (J + 1)) := by ring
      _ ≤ δ := by linarith
  have hosc : {ω : ℕ → E | ∃ s t, |P.real {z | f z ≤ s} - P.real {z | f z ≤ t}| ≤ 1 / (2 * k₀) ∧
      ε < |thresholdValue √n (empiricalLaw (samplePrefix n ω)) P f s -
        thresholdValue √n (empiricalLaw (samplePrefix n ω)) P f t|} ⊆ {ω | (ε / 10) ^ 4 ≤ W ω} := by
    rintro ω ⟨s, t, h1, h2⟩
    by_contra h3
    have h4 : W ω ≤ (ε / 10) ^ 4 := (not_le.1 h3).le
    obtain ⟨h5, h6, h7⟩ := pow_four_le_blockBound (N := n) H.hit_mono H.mean_mono hk
      (Nat.succ_pos J) hβ (fun k _ => by
        rw [hβ2, inv_mul_le_iff₀ hn0', mul_one]
        exact_mod_cast hn) ω
    rw [← hWd] at h5 h6 h7
    have h8 : LevelsWithin (levelValue √n (empiricalLaw (samplePrefix n ω)) P f
        (k₀ * 2 ^ (J + 1))) k₀ (J + 1) (ε / 10) := by
      have h9 : PowersWithin (fun m => weightedSum (fun _ => (√(n : ℝ))⁻¹)
          (fun k (ω : ℕ → E) => levelFunction P f (k₀ * 2 ^ (J + 1)) m (ω k))
          (fun _ _ => ∫ z, levelFunction P f (k₀ * 2 ^ (J + 1)) m z ∂P) n ω) k₀ (J + 1)
            (ENNReal.ofReal (W ω)) :=
        ⟨fun m hm => ENNReal.ofReal_le_ofReal (h5 m hm),
          fun m hm => ENNReal.ofReal_le_ofReal (h6 m hm),
          fun l hl => ENNReal.ofReal_le_ofReal (h7 l hl)⟩
      exact (h9.congr fun m hm => (weightedSum_iid P hf hm hn0 ω).symm).levelsWithin
        (by positivity) (ENNReal.ofReal_le_ofReal h4)
    have h10 := h8.abs_threshold_sub_le hk (Nat.succ_pos J) (Real.sqrt_nonneg _) hf h1
    have h11 : √(n : ℝ) / (k₀ * 2 ^ (J + 1) : ℕ) ≤ ε / 4 := by
      rw [div_lt_iff₀ (by positivity)] at hJ
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have h12 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
      have h13 : (2 : ℝ) ^ (J + 1) * (ε / 4) ≤ ε / 4 * (k₀ * 2 ^ (J + 1)) := by
        have h14 : (0 : ℝ) < 2 ^ (J + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h12 (mul_pos h14 (by positivity : 0 < ε / 4)).le]
      linarith
    linarith
  refine (measure_mono hosc).trans ?_
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hW0) hW ((ε / 10) ^ 4)
  have h2 : (Measure.infinitePi fun _ : ℕ => P).real {ω | (ε / 10) ^ 4 ≤ W ω} ≤ ε := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (ε / 10) ^ 4)
    calc _ ≤ δ := h1.trans hW2
      _ = _ := by rw [hδ]; ring
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h2

end CovarianceLoss.UniformPredictive
