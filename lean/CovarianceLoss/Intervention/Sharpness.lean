import CovarianceLoss.Intervention.FairCoin
import CovarianceLoss.Intervention.PolicyRule














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

 
structure UnitBudget (ρ : ℕ → ℕ) : Prop where
  zero : ρ 0 = 0
  step : ∀ n, ρ (n + 1) = ρ n ∨ ρ (n + 1) = ρ n + 1

 
def spendTimes (ρ : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  {i ∈ range n | ρ (i + 1) = ρ i + 1}

namespace UnitBudget

variable {ρ : ℕ → ℕ}

theorem card_spendTimes (h : UnitBudget ρ) (n : ℕ) : #(spendTimes ρ n) = ρ n := by
  induction n with
  | zero => simp [spendTimes, h.zero]
  | succ n ih =>
    rw [spendTimes, range_add_one, filter_insert]
    split_ifs with h1
    · rw [card_insert_of_notMem (by simp), h1, ← ih, spendTimes]
    · rw [(h.step n).resolve_right h1, ← ih, spendTimes]

 
def weights (_ : UnitBudget ρ) : Weights Bool :=
  Weights.const (fun i => if ρ (i + 1) = ρ i + 1 then 1 else 0)
    (fun i => by split_ifs <;> norm_num) fun i => by split_ifs <;> norm_num

theorem weights_apply (h : UnitBudget ρ) (i : ℕ) (x : Fin i → Bool) :
    h.weights.toFun i x = if ρ (i + 1) = ρ i + 1 then 1 else 0 :=
  rfl

variable {a : ℝ} (ha : 0 ≤ a) (h : UnitBudget ρ)

 
noncomputable def coinRule : HarmonicRule Bool a :=
  (Policy.mix h.weights Policy.refresh).rule fairCoin ha

 
noncomputable def coinMixture : Mixture (h.coinRule ha) :=
  Policy.mixture h.weights Policy.refresh fairCoin ha

theorem coinMixture_weight (i : ℕ) (x : Fin i → Bool) :
    (h.coinMixture ha).weight i x = if ρ (i + 1) = ρ i + 1 then 1 else 0 :=
  rfl

 
theorem used_coinMixture (n : ℕ) (x : Fin n → Bool) : (h.coinMixture ha).used n x = ρ n := by
  rw [Mixture.used]
  simp_rw [h.coinMixture_weight ha]
  rw [← Finset.sum_range fun i => if ρ (i + 1) = ρ i + 1 then (1 : ℝ) else 0, sum_boole]
  exact_mod_cast h.card_spendTimes n

theorem withinBudget_coinMixture : (h.coinMixture ha).WithinBudget fun n => ρ n :=
  fun n x => (h.used_coinMixture ha n x).le

 
noncomputable def coinOperators : (h.coinMixture ha).BoundedOperators coinValue 0 :=
  Policy.refresh_boundedOperators h.weights fairCoin ha (B := 1)
    (measurable_of_countable coinValue).stronglyMeasurable abs_coinValue_le

 
noncomputable def coinForecast (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∫ y, coinValue y ∂((h.coinRule ha).opinion n (samplePrefix n ω))

 
theorem coinForecast_succ (n : ℕ) (ω : ℕ → Bool) :
    (a + (n + 1 : ℕ)) * h.coinForecast ha (n + 1) ω = (a + n) * h.coinForecast ha n ω +
      if ρ (n + 1) = ρ n + 1 then h.coinForecast ha n ω else coinValue (ω n) := by
  have hf : StronglyMeasurable coinValue := (measurable_of_countable coinValue).stronglyMeasurable
  have h1 := (h.coinRule ha).smul_opinion_succ ha hf abs_coinValue_le n ω
  have h2 := (h.coinMixture ha).displacement_eq hf abs_coinValue_le n (samplePrefix n ω) (ω n)
  have h3 : ∫ z, coinValue z ∂((h.coinMixture ha).kernel n (samplePrefix n ω, ω n)) =
      h.coinForecast ha n ω := rfl
  rw [HarmonicRule.displacement, sub_eq_iff_eq_add, h3, h.coinMixture_weight ha] at h2
  rw [h2, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
  rw [coinForecast, h1, coinForecast]
  split_ifs <;> ring

 
theorem coinForecast_flipCoins (n : ℕ) (ω : ℕ → Bool) :
    ∀ k ≤ n, h.coinForecast ha k (flipCoins (spendTimes ρ n) ω) = h.coinForecast ha k ω := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [coinForecast, coinForecast]
    congr 2
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : (0 : ℝ) < a + (k + 1 : ℕ) := by positivity
    refine mul_left_cancel₀ h2.ne' ?_
    rw [h.coinForecast_succ ha, h.coinForecast_succ ha, h1]
    split_ifs with h3
    · rfl
    · rw [flipCoins_of_notMem]
      simp only [spendTimes, mem_filter, not_and]
      exact fun _ => h3

 
noncomputable def coinCentering (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  √n * (h.coinForecast ha n ω - empiricalMean coinValue n (samplePrefix n ω))



theorem coinCentering_flipCoins {n : ℕ} (hn : 0 < n) (ω : ℕ → Bool) :
    h.coinCentering ha n (flipCoins (spendTimes ρ n) ω) =
      h.coinCentering ha n ω + 2 * (√n)⁻¹ * coinSum (spendTimes ρ n) ω := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h1 (ω : ℕ → Bool) : empiricalMean coinValue n (samplePrefix n ω) =
      (n : ℝ)⁻¹ * ∑ i ∈ range n, coinValue (ω i) := by
    have h2 := smul_empiricalMean_samplePrefix coinValue n ω
    rw [smul_eq_mul] at h2
    rw [← h2, inv_mul_cancel_left₀ hn0.ne']
  have h2 : ∑ i ∈ range n, coinValue (flipCoins (spendTimes ρ n) ω i) =
      ∑ i ∈ range n, coinValue (ω i) - 2 * coinSum (spendTimes ρ n) ω := by
    have h3 : 2 * coinSum (spendTimes ρ n) ω = ∑ i ∈ range n,
        (coinValue (ω i) - coinValue (flipCoins (spendTimes ρ n) ω i)) := by
      rw [← sum_subset (s₁ := spendTimes ρ n) (filter_subset _ _) fun i _ hi => by
        rw [flipCoins_of_notMem hi, sub_self], coinSum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [flipCoins_of_mem hi, coinValue_not]
      ring
    rw [h3, sum_sub_distrib]
    ring
  rw [coinCentering, coinCentering, h.coinForecast_flipCoins ha n ω n le_rfl, h1, h1, h2]
  have h4 : √(n : ℝ) * (n : ℝ)⁻¹ = (√n)⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self]
  linear_combination (2 * coinSum (spendTimes ρ n) ω) * h4

theorem measurable_coinCentering (n : ℕ) : Measurable (h.coinCentering ha n) := by
  have hf : StronglyMeasurable coinValue := (measurable_of_countable coinValue).stronglyMeasurable
  have h1 : StronglyMeasurable fun x : Fin n → Bool =>
      √(n : ℝ) * (∫ y, coinValue y ∂((h.coinRule ha).opinion n x) - empiricalMean coinValue n x) :=
    ((hf.integral_kernel (κ := (h.coinRule ha).opinion n)).sub
      (stronglyMeasurable_empiricalMean hf n)).const_mul √(n : ℝ)
  exact (h1.comp_measurable (measurable_samplePrefix n)).measurable

theorem memLp_coinCentering {n : ℕ} (hn : 0 < n) : MemLp (h.coinCentering ha n) 2 coinLaw := by
  refine MemLp.of_bound (h.measurable_coinCentering ha n).aestronglyMeasurable (√n * 2)
    (ae_of_all _ fun ω => ?_)
  have h1 : |h.coinForecast ha n ω| ≤ 1 := by
    have h2 := norm_integral_le_of_norm_le_const (f := coinValue) (C := 1)
      (μ := (h.coinRule ha).opinion n (samplePrefix n ω)) (ae_of_all _ abs_coinValue_le)
    rwa [probReal_univ, mul_one] at h2
  have h3 : |empiricalMean coinValue n (samplePrefix n ω)| ≤ 1 :=
    norm_empiricalMean_le (Ψ := coinValue) (B := 1) abs_coinValue_le hn _
  rw [coinCentering, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  linarith [abs_sub (h.coinForecast ha n ω) (empiricalMean coinValue n (samplePrefix n ω))]



theorem integral_abs_coinSum_le {n : ℕ} (hn : 0 < n) :
    (√n)⁻¹ * ∫ ω, |coinSum (spendTimes ρ n) ω| ∂coinLaw ≤
      ∫ ω, |h.coinCentering ha n ω| ∂coinLaw := by
  have hi : Integrable (fun ω => |h.coinCentering ha n ω|) coinLaw :=
    ((h.memLp_coinCentering ha hn).integrable one_le_two).abs
  have h1 := integral_flipCoins (spendTimes ρ n) hi.aestronglyMeasurable
  have hi1 : Integrable (fun ω => |h.coinCentering ha n (flipCoins (spendTimes ρ n) ω)|) coinLaw :=
    (measurePreserving_flipCoins _).integrable_comp_of_integrable hi
  have h2 (ω : ℕ → Bool) : 2 * ((√n)⁻¹ * |coinSum (spendTimes ρ n) ω|) ≤
      |h.coinCentering ha n ω| + |h.coinCentering ha n (flipCoins (spendTimes ρ n) ω)| := by
    rw [h.coinCentering_flipCoins ha hn]
    set D := h.coinCentering ha n ω
    set W := coinSum (spendTimes ρ n) ω
    have h3 : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
    have h4 : 2 * ((√(n : ℝ))⁻¹ * |W|) = |(D + 2 * (√n)⁻¹ * W) - D| := by
      rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg h3, abs_two, mul_assoc]
    rw [h4]
    linarith [abs_sub (D + 2 * (√n)⁻¹ * W) D]
  have h3 := integral_mono (((integrable_abs_coinSum _).const_mul _).const_mul 2) (hi.add hi1) h2
  rw [integral_const_mul, integral_const_mul] at h3
  have h4 : ∫ ω, ((fun ω => |h.coinCentering ha n ω|) +
      fun ω => |h.coinCentering ha n (flipCoins (spendTimes ρ n) ω)|) ω ∂coinLaw =
        2 * ∫ ω, |h.coinCentering ha n ω| ∂coinLaw := by
    simp only [Pi.add_apply]
    rw [integral_add hi hi1, h1]
    ring
  rw [h4] at h3
  linarith





theorem rate_le_integral_abs_coinCentering {n : ℕ} (hn : 0 < n) :
    (2 * √2)⁻¹ * √((ρ n : ℝ) / n) ≤ ∫ ω, |h.coinCentering ha n ω| ∂coinLaw ∧
      ∫ ω, |h.coinCentering ha n ω| ∂coinLaw ≤ √(∫ ω, h.coinCentering ha n ω ^ 2 ∂coinLaw) := by
  constructor
  · refine le_trans ?_ (h.integral_abs_coinSum_le ha hn)
    have h1 := sqrt_le_integral_abs_coinSum (spendTimes ρ n)
    rw [h.card_spendTimes] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    ring
  · have h1 : MemLp (fun ω => |h.coinCentering ha n ω|) 2 coinLaw :=
      (h.memLp_coinCentering ha hn).norm
    have h2 := variance_nonneg (fun ω => |h.coinCentering ha n ω|) coinLaw
    rw [variance_eq_sub h1] at h2
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : ∫ ω, ((fun ω => |h.coinCentering ha n ω|) ^ 2) ω ∂coinLaw =
        ∫ ω, h.coinCentering ha n ω ^ 2 ∂coinLaw := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Pi.pow_apply, sq_abs]
    rw [h3] at h2
    linarith

end UnitBudget





theorem exists_rate_le_integral_abs {a : ℝ} (ha : 0 < a) {ρ : ℕ → ℕ} (h : UnitBudget ρ) :
    ∃ (R : HarmonicRule Bool a) (M : Mixture R), M.WithinBudget (fun n => ρ n) ∧
      Nonempty (M.BoundedOperators coinValue 0) ∧ ∀ n : ℕ, 0 < n →
        (2 * √2)⁻¹ * √((ρ n : ℝ) / n) ≤ ∫ ω, ‖√n • (∫ y, coinValue y
          ∂(R.opinion n (samplePrefix n ω)) - empiricalMean coinValue n (samplePrefix n ω))‖
            ∂(Measure.infinitePi fun _ : ℕ => fairCoin) :=
  ⟨h.coinRule ha.le, h.coinMixture ha.le, h.withinBudget_coinMixture ha.le,
    ⟨h.coinOperators ha.le⟩, fun _ hn => (h.rate_le_integral_abs_coinCentering ha.le hn).1⟩

end CovarianceLoss.Intervention
