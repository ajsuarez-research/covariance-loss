import CovarianceLoss.GaussianInterval.DisplacementTest
import CovarianceLoss.GaussianInterval.TriggerExample
import CovarianceLoss.GaussianInterval.TriggerVariance









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Finite

variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [Fintype E] in
 
theorem rnDeriv_mul_measure_singleton {y : E} (hy : ν {y} ≠ 0) :
    μ.rnDeriv ν y * ν {y} = μ {y} := by
  obtain ⟨S, -, h1, h2⟩ := Measure.mutuallySingular_singularPart μ ν
  have h3 : y ∈ S := by
    by_contra h
    exact hy (measure_mono_null (singleton_subset_iff.2 h) h2)
  have h4 : μ.singularPart ν {y} = 0 := measure_mono_null (singleton_subset_iff.2 h3) h1
  have h5 := congrArg (fun m : Measure E => m {y}) (Measure.haveLebesgueDecomposition_add μ ν)
  simp only [add_apply] at h5
  rw [h4, zero_add, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton] at h5
  exact h5.symm

theorem sum_real_singleton : ∑ y, μ.real {y} = 1 := by
  simp

 
theorem toReal_sqHellinger_fintype :
    (sqHellinger μ ν).toReal = 2⁻¹ * ∑ y, (√(μ.real {y}) - √(ν.real {y})) ^ 2 := by
  have h1 := one_sub_toReal_sqHellinger (μ := μ) (ν := ν)
  rw [integral_fintype Integrable.of_finite] at h1
  have h2 (y : E) : ν.real {y} • √((μ.rnDeriv ν y).toReal) = √(μ.real {y}) * √(ν.real {y}) := by
    rcases eq_or_ne (ν {y}) 0 with hy | hy
    · have h3 : ν.real {y} = 0 := by rw [measureReal_def, hy, ENNReal.toReal_zero]
      rw [h3, zero_smul, Real.sqrt_zero, mul_zero]
    · have h3 : μ.real {y} = (μ.rnDeriv ν y).toReal * ν.real {y} := by
        rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
          rnDeriv_mul_measure_singleton μ ν hy]
      rw [h3, Real.sqrt_mul ENNReal.toReal_nonneg, mul_assoc,
        Real.mul_self_sqrt measureReal_nonneg, smul_eq_mul, mul_comm]
  have h4 (y : E) : (√(μ.real {y}) - √(ν.real {y})) ^ 2 =
      μ.real {y} + ν.real {y} - 2 * (√(μ.real {y}) * √(ν.real {y})) := by
    rw [sub_sq, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
    ring
  simp only [h2] at h1
  simp only [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_real_singleton,
    ← Finset.mul_sum]
  linarith

theorem hellingerDist_sq_fintype :
    hellingerDist μ ν ^ 2 = 2⁻¹ * ∑ y, (√(μ.real {y}) - √(ν.real {y})) ^ 2 := by
  rw [hellingerDist, Real.sq_sqrt ENNReal.toReal_nonneg, toReal_sqHellinger_fintype]

end Finite

section Moments

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {P : Measure E}
  [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}

 
theorem integral_empMean_sub_pow_four_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) :
    Integrable (fun ω => (n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P)) ^ 4)
        (Measure.infinitePi fun _ : ℕ => P) ∧
      ∫ ω, (n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P)) ^ 4
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 64 * B ^ 4 * n ^ 2 := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure P
  have hg (n : ℕ) : StronglyMeasurable fun z : (Fin n → E) × E => f z.2 :=
    (hf.comp measurable_snd).stronglyMeasurable
  have h := boundedMartingale_centredSum (P := P) (g := fun _ _ y => f y) (C := B) hg
    fun _ _ y => hB y
  have h1 (ω : ℕ → E) : centredSum P (fun _ _ y => f y) n ω =
      n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) := by
    have h2 := smul_empiricalMean_samplePrefix f n ω
    rw [empiricalMean_real, smul_eq_mul] at h2
    rw [mul_sub, h2, centredSum, Finset.sum_sub_distrib]
    simp [nextMean]
  have h3 := h.fourth_moment_le n
  have h4 := (h.memLp n 4).integrable_norm_pow (p := 4) (by norm_num)
  have h5 (z : ℝ) : ‖z‖ ^ 4 = z ^ 4 := by
    rw [Real.norm_eq_abs, show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  simp only [h1, h5] at h3 h4
  refine ⟨h4, h3.trans (le_of_eq ?_)⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Moments

section Series

 
theorem min_one_div_sq_le {K : ℝ} (hK : 0 < K) (n : ℕ) :
    min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2) ≤ 6 * K ^ 2 * (1 / ((K + n + 1) * (K + n + 2))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_one_div]
  rcases le_total K (n + 1) with h | h
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (K + n + 1) * (K + n + 2) ≤ 6 * (n + 1 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg K]
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith

theorem tsum_min_one_div_sq_le {K : ℝ} (hK : 0 < K) :
    Summable (fun n : ℕ => min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2)) ∧
      ∑' n : ℕ, min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2) ≤ 6 * K := by
  have h1 := (hasSum_harmonic_tail hK 0).mul_left (6 * K ^ 2)
  simp only [Nat.zero_le, ite_true, Nat.cast_zero, add_zero] at h1
  have h2 (n : ℕ) : 0 ≤ min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2) := le_min zero_le_one (by positivity)
  have h3 := Summable.of_nonneg_of_le h2 (min_one_div_sq_le hK) h1.summable
  refine ⟨h3, (h3.tsum_le_tsum (min_one_div_sq_le hK) h1.summable).trans ?_⟩
  rw [h1.tsum_eq, mul_one_div, div_le_iff₀ (by linarith)]
  nlinarith

end Series

namespace ThreeState

theorem law_real_zero : law.real {0} = 1 / 2 := by
  have h := integral_law (indicator {0} 1)
  rw [integral_indicator_one (measurableSet_singleton 0)] at h
  rw [h]
  simp

theorem law_real_one : law.real {1} = 1 / 2 := by
  have h := integral_law (indicator {1} 1)
  rw [integral_indicator_one (measurableSet_singleton 1)] at h
  rw [h]
  simp

theorem law_real_two : law.real {2} = 0 := by
  have h := integral_law (indicator {2} 1)
  rw [integral_indicator_one (measurableSet_singleton 2)] at h
  rw [h]
  simp

 
theorem hellingerDist_law_sq_le (q : Measure (Fin 3)) [IsProbabilityMeasure q] :
    hellingerDist law q ^ 2 ≤
      (q.real {0} - 1 / 2) ^ 2 + (q.real {1} - 1 / 2) ^ 2 + q.real {2} / 2 := by
  have key {s : ℝ} (hs : 0 ≤ s) : (√(1 / 2) - √s) ^ 2 ≤ 2 * (s - 1 / 2) ^ 2 := by
    have h1 := Real.sq_sqrt hs
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h3 := Real.sqrt_nonneg s
    have h4 := Real.sqrt_nonneg (1 / 2 : ℝ)
    have h5 : s - 1 / 2 = (√s - √(1 / 2)) * (√s + √(1 / 2)) := by
      calc s - 1 / 2 = √s ^ 2 - √(1 / 2) ^ 2 := by rw [h1, h2]
        _ = _ := by ring
    have h6 : 1 / 2 ≤ (√s + √(1 / 2)) ^ 2 := by nlinarith [mul_nonneg h3 h4]
    rw [h5, mul_pow]
    nlinarith [sq_nonneg (√s - √(1 / 2))]
  rw [hellingerDist_sq_fintype, Fin.sum_univ_three, law_real_zero, law_real_one, law_real_two,
    Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt measureReal_nonneg]
  linarith [key (measureReal_nonneg (μ := q) (s := {0})),
    key (measureReal_nonneg (μ := q) (s := {1}))]

variable (Q₀ : Measure (Fin 3)) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 < a)

 
noncomputable def frequency (j : Fin 3) (n : ℕ) (x : Fin n → Fin 3) : ℝ :=
  empMean (indicator {j} 1) n x

theorem abs_indicator_le (j x : Fin 3) : |(indicator {j} 1 : Fin 3 → ℝ) x| ≤ 1 := by
  by_cases h : x = j
  · rw [indicator_of_mem (mem_singleton_iff.2 h), Pi.one_apply, abs_one]
  · rw [indicator_of_notMem (by rwa [mem_singleton_iff]), abs_zero]
    exact zero_le_one



theorem ae_opinion_real (j : Fin 3) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), ∀ n : ℕ,
      ((rule Q₀ ha).opinion n (samplePrefix n ω)).real {j} =
        a / (a + n) * Q₀.real {j} + n / (a + n) * frequency j n (samplePrefix n ω) := by
  have h := HarmonicRule.ae_integral_opinion_triggerRule (P := law) Q₀ ha measurableSet_trigger
    one_pos law_trigger (f := indicator {j} 1) (B := 1) (measurable_of_finite _)
    (abs_indicator_le j)
  filter_upwards [h] with ω hω n
  have h1 := hω n
  rw [integral_indicator_one (measurableSet_singleton j),
    integral_indicator_one (measurableSet_singleton j)] at h1
  exact h1

theorem measurable_statistic {n : ℕ} (g : (Fin n → Fin 3) → ℝ) :
    Measurable fun ω : ℕ → Fin 3 => g (samplePrefix n ω) :=
  (measurable_of_finite g).comp (measurable_samplePrefix n)

 
noncomputable def hellingerConst (a : ℝ) : ℝ := 3 * (17 * a ^ 2 + 1024) * (1 + a⁻¹) ^ 2

include ha in
theorem hellingerConst_pos : 0 < hellingerConst a := by
  unfold hellingerConst
  positivity

 
theorem integral_hellingerDist_pow_four_le (n : ℕ) :
    ∫ ω, hellingerDist law ((rule Q₀ ha).opinion n (samplePrefix n ω)) ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => law) ≤ hellingerConst a / (n + 1) ^ 2 := by
  have hs : 0 < a + n := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set β : Fin 3 → (ℕ → Fin 3) → ℝ := fun j ω =>
    n * (empMean (indicator {j} 1) n (samplePrefix n ω) - ∫ y, (indicator {j} 1 : Fin 3 → ℝ) y ∂law)
    with hβ
  have h4 (j : Fin 3) := integral_empMean_sub_pow_four_le (P := law) (f := indicator {j} 1)
    (B := 1) (measurable_of_finite _) (abs_indicator_le j) n
  have hq (j : Fin 3) : Q₀.real {j} ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsq (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hpt : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law),
      hellingerDist law ((rule Q₀ ha).opinion n (samplePrefix n ω)) ^ 4 ≤
        3 * (8 * (a ^ 4 + β 0 ω ^ 4) / (a + n) ^ 4 + 8 * (a ^ 4 + β 1 ω ^ 4) / (a + n) ^ 4 +
          a ^ 2 / (4 * (a + n) ^ 2)) := by
    have hfr : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law),
        frequency 2 n (samplePrefix n ω) = 0 := by
      filter_upwards [ae_hitCount_samplePrefix (P := law) (A := trigger) law_trigger] with ω hω
      have h1 := hitCount_lt_one_iff.1 ((hω n).trans_lt Nat.zero_lt_one)
      rw [frequency, empMean, Finset.sum_eq_zero fun i _ => ?_, mul_zero]
      exact indicator_of_notMem (by simpa using h1 i) _
    filter_upwards [ae_opinion_real Q₀ ha 0, ae_opinion_real Q₀ ha 1, ae_opinion_real Q₀ ha 2, hfr]
      with ω h0 h1 h2 h3
    have hmk := (rule Q₀ ha).markov_opinion n
    set q := (rule Q₀ ha).opinion n (samplePrefix n ω) with hqdef
    have hint (j : Fin 3) : ∫ y, (indicator {j} 1 : Fin 3 → ℝ) y ∂law = law.real {j} :=
      integral_indicator_one (measurableSet_singleton j)
    have key {j : Fin 3} (hj : law.real {j} = 1 / 2) (h : q.real {j} =
        a / (a + n) * Q₀.real {j} + n / (a + n) * frequency j n (samplePrefix n ω)) :
        (q.real {j} - 1 / 2) ^ 4 ≤ 8 * (a ^ 4 + β j ω ^ 4) / (a + n) ^ 4 := by
      have h5 : q.real {j} - 1 / 2 = (a * (Q₀.real {j} - 1 / 2) + β j ω) / (a + n) := by
        simp only [hβ, hint, hj]
        rw [h, frequency]
        field_simp
        ring
      have h6 : (a * (Q₀.real {j} - 1 / 2)) ^ 4 ≤ a ^ 4 := by
        have h7 : (Q₀.real {j} - 1 / 2) ^ 2 ≤ 1 := by nlinarith [(hq j).1, (hq j).2]
        have h8 : (Q₀.real {j} - 1 / 2) ^ 4 ≤ 1 := by
          nlinarith [sq_nonneg (Q₀.real {j} - 1 / 2)]
        rw [mul_pow]
        exact mul_le_of_le_one_right (by positivity) h8
      rw [h5, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine (Even.add_pow_le (by decide : Even 4)).trans ?_
      norm_num only
      exact mul_le_mul_of_nonneg_left (add_le_add_left h6 _) (by norm_num)
    have h5 := key law_real_zero (h0 n)
    have h6 := key law_real_one (h1 n)
    have h7 : (q.real {2} / 2) ^ 2 ≤ a ^ 2 / (4 * (a + n) ^ 2) := by
      rw [h2 n, h3, mul_zero, add_zero]
      have h8 : a / (a + n) * Q₀.real {2} ≤ a / (a + n) :=
        mul_le_of_le_one_right (by positivity) (hq 2).2
      have h9 : 0 ≤ a / (a + n) * Q₀.real {2} := mul_nonneg (by positivity) (hq 2).1
      calc (a / (a + n) * Q₀.real {2} / 2) ^ 2 ≤ (a / (a + n) / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = a ^ 2 / (4 * (a + n) ^ 2) := by
            field_simp
            ring
    have h8 := hellingerDist_law_sq_le q
    have h9 : hellingerDist law q ^ 4 ≤ ((q.real {0} - 1 / 2) ^ 2 + (q.real {1} - 1 / 2) ^ 2 +
        q.real {2} / 2) ^ 2 := by
      calc hellingerDist law q ^ 4 = (hellingerDist law q ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h8 2
    refine h9.trans ((hsq _ _ _).trans ?_)
    rw [← pow_mul, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h5 h6) h7) (by norm_num)
  have hi (j : Fin 3) : Integrable (fun ω => 8 * (a ^ 4 + β j ω ^ 4) / (a + n) ^ 4)
      (Measure.infinitePi fun _ : ℕ => law) :=
    (((integrable_const _).add (h4 j).1).const_mul 8).div_const _
  have hI (j : Fin 3) : ∫ ω, 8 * (a ^ 4 + β j ω ^ 4) / (a + n) ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => law) ≤ 8 * (a ^ 4 + 64 * n ^ 2) / (a + n) ^ 4 := by
    rw [integral_div, integral_const_mul, integral_add (integrable_const _) (h4 j).1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := (h4 j).2
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hb : Integrable (fun ω => 3 * (8 * (a ^ 4 + β 0 ω ^ 4) / (a + n) ^ 4 +
      8 * (a ^ 4 + β 1 ω ^ 4) / (a + n) ^ 4 + a ^ 2 / (4 * (a + n) ^ 2)))
      (Measure.infinitePi fun _ : ℕ => law) :=
    (((hi 0).add (hi 1)).add (integrable_const _)).const_mul 3
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => pow_nonneg hellingerDist_nonneg 4) hb
    hpt).trans ?_
  have h01 : Integrable (fun ω => 8 * (a ^ 4 + β 0 ω ^ 4) / (a + n) ^ 4 +
      8 * (a ^ 4 + β 1 ω ^ 4) / (a + n) ^ 4) (Measure.infinitePi fun _ : ℕ => law) :=
    (hi 0).add (hi 1)
  rw [integral_const_mul, integral_add h01 (integrable_const _), integral_add (hi 0) (hi 1)]
  simp only [integral_const, probReal_univ, one_smul]
  have h5 : 8 * (a ^ 4 + 64 * (n : ℝ) ^ 2) / (a + n) ^ 4 ≤ (8 * a ^ 2 + 512) / (a + n) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : a ^ 2 ≤ (a + n) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
    have h7 : (n : ℝ) ^ 2 ≤ (a + n) ^ 2 := pow_le_pow_left₀ hn (by linarith) 2
    have h8 : 8 * (a ^ 4 + 64 * (n : ℝ) ^ 2) ≤ (8 * a ^ 2 + 512) * (a + n) ^ 2 := by
      nlinarith [sq_nonneg a]
    calc 8 * (a ^ 4 + 64 * (n : ℝ) ^ 2) * (a + n) ^ 2
        ≤ (8 * a ^ 2 + 512) * (a + n) ^ 2 * (a + n) ^ 2 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (8 * a ^ 2 + 512) * (a + n) ^ 4 := by ring
  have h9 : 1 / (a + n) ≤ (1 + a⁻¹) / (n + 1) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    have h10 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    have h11 : 0 ≤ a⁻¹ * n := by positivity
    nlinarith
  have h12 : 1 / (a + n) ^ 2 ≤ (1 + a⁻¹) ^ 2 / (n + 1) ^ 2 := by
    rw [← div_pow, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) h9 2
  have h13 : 3 * ((8 * a ^ 2 + 512) / (a + n) ^ 2 + (8 * a ^ 2 + 512) / (a + n) ^ 2 +
      a ^ 2 / (4 * (a + n) ^ 2)) ≤ 3 * (17 * a ^ 2 + 1024) * (1 / (a + n) ^ 2) := by
    have h14 : 3 * ((8 * a ^ 2 + 512) / (a + n) ^ 2 + (8 * a ^ 2 + 512) / (a + n) ^ 2 +
        a ^ 2 / (4 * (a + n) ^ 2)) =
        3 * (16 * a ^ 2 + 1024 + a ^ 2 / 4) * (1 / (a + n) ^ 2) := by
      field_simp
      ring
    rw [h14]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg a]
  calc 3 * (∫ ω, 8 * (a ^ 4 + β 0 ω ^ 4) / (a + n) ^ 4 ∂(Measure.infinitePi fun _ : ℕ => law) +
        ∫ ω, 8 * (a ^ 4 + β 1 ω ^ 4) / (a + n) ^ 4 ∂(Measure.infinitePi fun _ : ℕ => law) +
          a ^ 2 / (4 * (a + n) ^ 2))
      ≤ 3 * ((8 * a ^ 2 + 512) / (a + n) ^ 2 + (8 * a ^ 2 + 512) / (a + n) ^ 2 +
          a ^ 2 / (4 * (a + n) ^ 2)) := by linarith [hI 0, hI 1]
    _ ≤ 3 * (17 * a ^ 2 + 1024) * (1 / (a + n) ^ 2) := h13
    _ ≤ 3 * (17 * a ^ 2 + 1024) * ((1 + a⁻¹) ^ 2 / (n + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = hellingerConst a / (n + 1) ^ 2 := by
        rw [hellingerConst]
        ring

 
theorem tsum_measure_hellingerDist_le {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => law)
        {ω | ε < hellingerDist law ((rule Q₀ ha).opinion n (samplePrefix n ω))} ≤
      ENNReal.ofReal (6 * √(hellingerConst a) / ε ^ 2) := by
  set K := √(hellingerConst a) / ε ^ 2 with hK
  have hC := hellingerConst_pos ha
  have hK0 : 0 < K := div_pos (Real.sqrt_pos.2 hC) (by positivity)
  have hK2 : K ^ 2 = hellingerConst a / ε ^ 4 := by
    rw [hK, div_pow, Real.sq_sqrt hC.le]
    ring
  obtain ⟨h1, h2⟩ := tsum_min_one_div_sq_le hK0
  have h3 (n : ℕ) : (Measure.infinitePi fun _ : ℕ => law)
      {ω | ε < hellingerDist law ((rule Q₀ ha).opinion n (samplePrefix n ω))} ≤
        ENNReal.ofReal (min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2)) := by
    set H : (ℕ → Fin 3) → ℝ := fun ω =>
      hellingerDist law ((rule Q₀ ha).opinion n (samplePrefix n ω)) with hH
    have hm : Measurable H :=
      measurable_statistic fun x => hellingerDist law ((rule Q₀ ha).opinion n x)
    have hi : Integrable (fun ω => H ω ^ 4) (Measure.infinitePi fun _ : ℕ => law) := by
      refine Integrable.of_bound (hm.pow_const 4).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      have hmk := (rule Q₀ ha).markov_opinion n
      rw [Real.norm_of_nonneg (pow_nonneg hellingerDist_nonneg 4)]
      exact pow_le_one₀ hellingerDist_nonneg hellingerDist_le_one
    have h4 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => pow_nonneg hellingerDist_nonneg 4) hi (ε ^ 4)
    have h5 : (Measure.infinitePi fun _ : ℕ => law).real {ω | ε < H ω} ≤
        (Measure.infinitePi fun _ : ℕ => law).real {ω | ε ^ 4 ≤ H ω ^ 4} :=
      measureReal_mono fun ω hω => pow_le_pow_left₀ hε.le (le_of_lt hω) 4
    have h6 : (Measure.infinitePi fun _ : ℕ => law).real {ω | ε < H ω} ≤
        K ^ 2 / (n + 1 : ℝ) ^ 2 := by
      have h7 := h4.trans (integral_hellingerDist_pow_four_le Q₀ ha n)
      rw [hK2, div_div, mul_comm (ε ^ 4), ← div_div, le_div_iff₀ (by positivity)]
      calc (Measure.infinitePi fun _ : ℕ => law).real {ω | ε < H ω} * ε ^ 4
          ≤ ε ^ 4 * (Measure.infinitePi fun _ : ℕ => law).real {ω | ε ^ 4 ≤ H ω ^ 4} := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := h7
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_min measureReal_le_one h6)
  calc ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => law)
        {ω | ε < hellingerDist law ((rule Q₀ ha).opinion n (samplePrefix n ω))}
      ≤ ∑' n : ℕ, ENNReal.ofReal (min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2)) := tsum_le_tsum h3
    _ = ENNReal.ofReal (∑' n : ℕ, min 1 (K ^ 2 / (n + 1 : ℝ) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => le_min zero_le_one (by positivity)) h1).symm
    _ ≤ ENNReal.ofReal (6 * √(hellingerConst a) / ε ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
        rw [hK, mul_div_assoc]

end ThreeState

end CovarianceLoss.GaussianInterval
