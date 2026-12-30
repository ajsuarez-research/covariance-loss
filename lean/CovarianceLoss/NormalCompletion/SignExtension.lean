import CovarianceLoss.NormalCompletion.ProductCondExp
import CovarianceLoss.GaussianInterval.PrefixMartingale
import Mathlib.Probability.Distributions.Bernoulli










namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology unitInterval

section Coins

 
def coinSign (c : Bool) : ℝ := if c then 1 else -1

theorem abs_coinSign (c : Bool) : |coinSign c| = 1 := by
  cases c <;> simp [coinSign]

theorem coinSign_sq (c : Bool) : coinSign c ^ 2 = 1 := by
  cases c <;> simp [coinSign]

theorem measurable_coinSign : Measurable coinSign := measurable_of_finite _

 
noncomputable def fairCoin : Measure Bool := bernoulliMeasure true false unitInterval.half

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

theorem integral_coinSign : ∫ c, coinSign c ∂fairCoin = 0 := by
  rw [fairCoin, integral_bernoulliMeasure]
  simp [coinSign]
  norm_num

 
noncomputable def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fairCoin

instance : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

 
theorem condExp_coinSign (j : ℕ) :
    coins[fun y => coinSign (y j) | prefixFiltration Bool j] =ᵐ[coins] 0 := by
  have h1 := condExp_prefix_next (n := j) fairCoin (g := fun _ c => coinSign c) (C := 1)
    (measurable_coinSign.comp measurable_snd).stronglyMeasurable
    fun _ c => (abs_coinSign c).le
  refine h1.trans (ae_of_all _ fun y => ?_)
  exact integral_coinSign

end Coins

section Extension

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S v : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ} {B : Ω → ℝ}

 
def extendFiltration (ℱ : Filtration ℕ m₀) (K : ℕ) :
    Filtration ℕ (m₀.prod (inferInstance : MeasurableSpace (ℕ → Bool))) where
  seq k := (ℱ (min k K)).prod (prefixFiltration Bool (k - K))
  mono' _ _ h := prod_mono (ℱ.mono (min_le_min_right K h))
    ((prefixFiltration Bool).mono (Nat.sub_le_sub_right h K))
  le' _ := prod_mono (ℱ.le _) ((prefixFiltration Bool).le _)

theorem extendFiltration_apply (ℱ : Filtration ℕ m₀) (K k : ℕ) :
    extendFiltration ℱ K k = (ℱ (min k K)).prod (prefixFiltration Bool (k - K)) := rfl

 
noncomputable def extendSum (S : ℕ → Ω → ℝ) (B : Ω → ℝ) (K N k : ℕ) (p : Ω × (ℕ → Bool)) : ℝ :=
  S (min k K) p.1 + √(B p.1 / N) * ∑ i ∈ range (k - K), coinSign (p.2 i)

 
noncomputable def extendVariance (v : ℕ → Ω → ℝ) (B : Ω → ℝ) (K N k : ℕ) (p : Ω × (ℕ → Bool)) :
    ℝ :=
  if k < K then v k p.1 else B p.1 / N

theorem extendSum_step_of_lt (N : ℕ) {k : ℕ} (hk : k < K) (p : Ω × (ℕ → Bool)) :
    extendSum S B K N (k + 1) p - extendSum S B K N k p = S (k + 1) p.1 - S k p.1 := by
  rw [extendSum, extendSum, min_eq_left hk, min_eq_left hk.le, Nat.sub_eq_zero_of_le hk,
    Nat.sub_eq_zero_of_le hk.le]
  ring

theorem extendSum_step_of_le (N : ℕ) {k : ℕ} (hk : K ≤ k) (p : Ω × (ℕ → Bool)) :
    extendSum S B K N (k + 1) p - extendSum S B K N k p =
      √(B p.1 / N) * coinSign (p.2 (k - K)) := by
  rw [extendSum, extendSum, min_eq_right hk, min_eq_right (hk.trans k.le_succ), Nat.succ_sub hk,
    sum_range_succ]
  ring

theorem extendSum_end (S : ℕ → Ω → ℝ) (B : Ω → ℝ) (K N : ℕ) (p : Ω × (ℕ → Bool)) :
    extendSum S B K N (K + N) p =
      S K p.1 + √(B p.1 / N) * ∑ i ∈ range N, coinSign (p.2 i) := by
  rw [extendSum, min_eq_right (Nat.le_add_right K N), Nat.add_sub_cancel_left]

 
theorem sum_extendVariance (v : ℕ → Ω → ℝ) (B : Ω → ℝ) (K : ℕ) {N : ℕ} (hN : N ≠ 0)
    (p : Ω × (ℕ → Bool)) :
    ∑ k ∈ range (K + N), extendVariance v B K N k p = ∑ k ∈ range K, v k p.1 + B p.1 := by
  have h1 : ∑ k ∈ range K, extendVariance v B K N k p = ∑ k ∈ range K, v k p.1 :=
    sum_congr rfl fun k hk => ite_eq_left (mem_range.1 hk)
  have h2 : ∑ k ∈ range N, extendVariance v B K N (K + k) p = B p.1 := by
    have h3 : ∀ k ∈ range N, extendVariance v B K N (K + k) p = B p.1 / N := fun k _ =>
      ite_eq_right (by omega)
    rw [sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [sum_range_add, h1, h2]

variable [IsProbabilityMeasure μ]

 
theorem martingaleRow_extend (h : MartingaleRow μ ℱ S v b K) (hB : StronglyMeasurable[ℱ K] B)
    (hB0 : ∀ ω, 0 ≤ B ω) (hB1 : ∀ ω, B ω ≤ 1) (N : ℕ) :
    MartingaleRow (μ.prod coins) (extendFiltration ℱ K) (extendSum S B K N)
      (extendVariance v B K N) (max b (1 / √N)) (K + N) := by
  have hBm : Measurable B := (hB.mono (ℱ.le K)).measurable
  have hBN : StronglyMeasurable[ℱ K] fun ω => B ω / N :=
    (continuous_id.div_const (N : ℝ)).comp_stronglyMeasurable hB
  have hs0 : StronglyMeasurable[ℱ K] fun ω => √(B ω / N) :=
    Real.continuous_sqrt.comp_stronglyMeasurable hBN
  have hs1 : ∀ ω, √(B ω / N) ≤ 1 / √N := fun ω => by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hB1 ω) N.cast_nonneg)
  have hsi : Integrable (fun ω => √(B ω / N)) μ :=
    Integrable.of_bound (hs0.mono (ℱ.le K)).aestronglyMeasurable (1 / √N) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hs1 ω)
  have hBi : Integrable (fun ω => B ω / N) μ :=
    Integrable.of_bound (hBm.div_const _).aestronglyMeasurable (1 / N) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (div_nonneg (hB0 ω) N.cast_nonneg)]
      exact div_le_div_of_nonneg_right (hB1 ω) N.cast_nonneg)
  have hci (j : ℕ) : Integrable (fun y : ℕ → Bool => coinSign (y j)) coins :=
    Integrable.of_bound (measurable_coinSign.comp (measurable_pi_apply j)).aestronglyMeasurable 1
      (ae_of_all _ fun y => (abs_coinSign _).le)
  have hone (j : ℕ) : coins[fun _ : ℕ → Bool => (1 : ℝ) | prefixFiltration Bool j] =
      fun _ => 1 := condExp_const ((prefixFiltration Bool).le j) 1
  refine
    { start := ?_
      adapted := fun k _ => ?_
      adapted_variance := fun k _ => ?_
      bound := fun k _ => ?_
      centred := fun k _ => ?_
      variance := fun k _ => ?_ }
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.start] with p hp
    rw [extendSum, Nat.zero_min, hp, Nat.zero_sub, range_zero, sum_empty, mul_zero, add_zero]
  · rw [extendFiltration_apply]
    have h1 : StronglyMeasurable[(ℱ (min k K)).prod (prefixFiltration Bool (k - K))]
        fun p : Ω × (ℕ → Bool) => S (min k K) p.1 :=
      (h.adapted _ (min_le_right k K)).comp_measurable
        (@measurable_fst _ _ (ℱ (min k K)) (prefixFiltration Bool (k - K)))
    refine h1.add ?_
    rcases le_total k K with hk | hk
    · rw [Nat.sub_eq_zero_of_le hk]
      simp only [range_zero, sum_empty, mul_zero]
      exact stronglyMeasurable_const
    · have h2 : StronglyMeasurable[(ℱ (min k K)).prod (prefixFiltration Bool (k - K))]
          fun p : Ω × (ℕ → Bool) => √(B p.1 / N) := by
        rw [min_eq_right hk]
        exact hs0.comp_measurable
          (@measurable_fst _ _ (ℱ K) (prefixFiltration Bool (k - K)))
      have h3 : StronglyMeasurable[prefixFiltration Bool (k - K)]
          fun y : ℕ → Bool => ∑ i ∈ range (k - K), coinSign (y i) :=
        Finset.stronglyMeasurable_fun_sum _ fun i hi =>
          (measurable_coinSign.comp (measurable_snd.comp
            (measurable_prefix_next (mem_range.1 hi)))).stronglyMeasurable
      exact h2.mul (h3.comp_measurable
        (@measurable_snd _ _ (ℱ (min k K)) (prefixFiltration Bool (k - K))))
  · rw [extendFiltration_apply]
    by_cases hk : k < K
    · have h1 : extendVariance v B K N k = fun p => v k p.1 := funext fun p => ite_eq_left hk
      rw [h1, min_eq_left hk.le]
      exact (h.adapted_variance k hk).comp_measurable
        (@measurable_fst _ _ (ℱ k) (prefixFiltration Bool (k - K)))
    · have h1 : extendVariance v B K N k = fun p => B p.1 / N := funext fun p => ite_eq_right hk
      rw [h1, min_eq_right (not_lt.1 hk)]
      exact hBN.comp_measurable
        (@measurable_fst _ _ (ℱ K) (prefixFiltration Bool (k - K)))
  · by_cases hk : k < K
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.bound k hk)] with p hp
      rw [extendSum_step_of_lt N hk]
      exact hp.trans (le_max_left _ _)
    · refine ae_of_all _ fun p => ?_
      rw [extendSum_step_of_le N (not_lt.1 hk), abs_mul, abs_coinSign, mul_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (hs1 _).trans (le_max_right _ _)
  · rw [extendFiltration_apply]
    by_cases hk : k < K
    · have h1 := condExp_prod_mul (ℱ.le (min k K)) ((prefixFiltration Bool).le (k - K))
        (μ := μ) (ν := coins) ((h.memLp_increment hk 1).integrable le_rfl)
        (integrable_const (1 : ℝ))
      have h2 : (fun p => extendSum S B K N (k + 1) p - extendSum S B K N k p) =
          fun p : Ω × (ℕ → Bool) => (S (k + 1) p.1 - S k p.1) * 1 := funext fun p => by
        rw [extendSum_step_of_lt N hk, mul_one]
      have h3 : μ[fun ω => S (k + 1) ω - S k ω | ℱ (min k K)] =ᵐ[μ] 0 := by
        rw [min_eq_left hk.le]
        exact h.centred k hk
      rw [h2]
      filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae h3] with p h4 h5
      rw [h4, h5, Pi.zero_apply, zero_mul, Pi.zero_apply]
    · have h1 := condExp_prod_mul (ℱ.le (min k K)) ((prefixFiltration Bool).le (k - K))
        (μ := μ) (ν := coins) hsi (hci (k - K))
      have h2 : (fun p => extendSum S B K N (k + 1) p - extendSum S B K N k p) =
          fun p : Ω × (ℕ → Bool) => √(B p.1 / N) * coinSign (p.2 (k - K)) :=
        funext fun p => extendSum_step_of_le N (not_lt.1 hk) p
      rw [h2]
      filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae (condExp_coinSign (k - K))]
        with p h4 h5
      rw [h4, h5, Pi.zero_apply, mul_zero, Pi.zero_apply]
  · rw [extendFiltration_apply]
    by_cases hk : k < K
    · have h1 := condExp_prod_mul (ℱ.le (min k K)) ((prefixFiltration Bool).le (k - K))
        (μ := μ) (ν := coins) (h.memLp_increment hk 2).integrable_sq
        (integrable_const (1 : ℝ))
      have h2 : (fun p => (extendSum S B K N (k + 1) p - extendSum S B K N k p) ^ 2) =
          fun p : Ω × (ℕ → Bool) => (S (k + 1) p.1 - S k p.1) ^ 2 * 1 := funext fun p => by
        rw [extendSum_step_of_lt N hk, mul_one]
      have h3 : μ[fun ω => (S (k + 1) ω - S k ω) ^ 2 | ℱ (min k K)] =ᵐ[μ] v k := by
        rw [min_eq_left hk.le]
        exact h.variance k hk
      rw [h2]
      filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae h3] with p h4 h5
      rw [h4, h5, hone, mul_one, extendVariance, ite_eq_left hk]
    · have h1 := condExp_prod_mul (ℱ.le (min k K)) ((prefixFiltration Bool).le (k - K))
        (μ := μ) (ν := coins) hBi (integrable_const (1 : ℝ))
      have h2 : (fun p => (extendSum S B K N (k + 1) p - extendSum S B K N k p) ^ 2) =
          fun p : Ω × (ℕ → Bool) => B p.1 / N * 1 := funext fun p => by
        rw [extendSum_step_of_le N (not_lt.1 hk), mul_pow, coinSign_sq,
          Real.sq_sqrt (div_nonneg (hB0 _) N.cast_nonneg)]
      have h3 : μ[fun ω => B ω / N | ℱ (min k K)] = fun ω => B ω / N := by
        rw [min_eq_right (not_lt.1 hk)]
        exact condExp_of_stronglyMeasurable (ℱ.le K) hBN hBi
      rw [h2]
      filter_upwards [h1] with p h4
      rw [h4, h3, hone, mul_one, extendVariance, ite_eq_right hk]

end Extension

end CovarianceLoss.NormalCompletion
