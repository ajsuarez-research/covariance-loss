import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.GaussianInterval.SkorokhodPath











namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset unitInterval

open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Row

variable {ℱ : Filtration ℕ m₀} {S v : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ}

 
theorem MartingaleRow.weighted (h : MartingaleRow μ ℱ S v b K) {β : ℕ → ℝ} {Λ : ℝ}
    (hβ : ∀ r, |β r| ≤ Λ) :
    MartingaleRow μ ℱ (fun i ω => ∑ r ∈ range i, β r * (S (r + 1) ω - S r ω))
      (fun r ω => β r ^ 2 * v r ω) (Λ * b) K where
  start := ae_of_all _ fun ω => by simp
  adapted k hk := by
    refine Finset.stronglyMeasurable_fun_sum _ fun r hr => ?_
    have h1 : r + 1 ≤ k := mem_range.1 hr
    exact (((h.adapted (r + 1) (h1.trans hk)).mono (ℱ.mono h1)).sub
      ((h.adapted r ((Nat.le_succ r).trans (h1.trans hk))).mono
        (ℱ.mono ((Nat.le_succ r).trans h1)))).const_mul _
  adapted_variance k hk := (h.adapted_variance k hk).const_mul _
  bound k hk := (h.bound k hk).mono fun ω hω => by
    rw [sum_range_succ, add_sub_cancel_left, abs_mul]
    exact mul_le_mul (hβ k) hω (abs_nonneg _) ((abs_nonneg _).trans (hβ k))
  centred k hk := by
    have h1 : (fun ω => ∑ r ∈ range (k + 1), β r * (S (r + 1) ω - S r ω) -
        ∑ r ∈ range k, β r * (S (r + 1) ω - S r ω)) = β k • fun ω => S (k + 1) ω - S k ω := by
      funext ω
      rw [sum_range_succ, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    filter_upwards [condExp_smul (μ := μ) (β k) (fun ω => S (k + 1) ω - S k ω) (ℱ k),
      h.centred k hk] with ω h2 h3
    rw [h2, Pi.smul_apply, h3]
    simp
  variance k hk := by
    have h1 : (fun ω => (∑ r ∈ range (k + 1), β r * (S (r + 1) ω - S r ω) -
        ∑ r ∈ range k, β r * (S (r + 1) ω - S r ω)) ^ 2) =
          β k ^ 2 • fun ω => (S (k + 1) ω - S k ω) ^ 2 := by
      funext ω
      rw [sum_range_succ, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [h1]
    filter_upwards [condExp_smul (μ := μ) (β k ^ 2) (fun ω => (S (k + 1) ω - S k ω) ^ 2) (ℱ k),
      h.variance k hk] with ω h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]

end Row

namespace HarmonicPath

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}
  {Θ : Ω → ℝ}

omit [IsProbabilityMeasure μ] in


theorem abs_weighted_variance_sub_le [IsProbabilityMeasure μ]
    (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (n K : ℕ) (v : ℝ) {ρ : ℕ → ℝ} {R : ℝ}
    (hρ0 : ∀ r, 0 ≤ ρ r) (hρ : ∀ r, ρ r ≤ R) :
    ∀ᵐ ω ∂μ, |∑ r ∈ range K, ρ r * stepVariance μ ℱ X c n r ω -
        v * ∑ r ∈ range K, ρ r * (n * ((s + r + 1) ^ 2)⁻¹)| ≤
      ∑ r ∈ range K, R * (n * ((s + r + 1) ^ 2)⁻¹ *
        (|Y r ω - w| + 2 * B * |X r ω - c| + D r ω + |w - c ^ 2 - v|)) := by
  have hc := h.abs_center_le
  have hR : 0 ≤ R := (hρ0 0).trans (hρ 0)
  filter_upwards [ae_all_iff.2 (h.stepVariance_ae_eq n), ae_all_iff.2 h.mean_bound,
    ae_all_iff.2 h.loss_nonneg] with ω h1 h2 h3
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (n : ℝ) * ((s + r + 1) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have h4 : ρ r * stepVariance μ ℱ X c n r ω - v * (ρ r * (n * ((s + r + 1) ^ 2)⁻¹)) =
      ρ r * (g * ((Y r ω - w) - (X r ω ^ 2 - c ^ 2) - D r ω + (w - c ^ 2 - v))) := by
    rw [h1 r, hg]
    ring
  rw [h4, ← hg, abs_mul, abs_of_nonneg (hρ0 r), abs_mul, abs_of_nonneg hg0]
  refine mul_le_mul (hρ r) (mul_le_mul_of_nonneg_left ?_ hg0) (mul_nonneg hg0 (abs_nonneg _)) hR
  have h5 : |X r ω ^ 2 - c ^ 2| ≤ 2 * B * |X r ω - c| := by
    rw [show X r ω ^ 2 - c ^ 2 = (X r ω + c) * (X r ω - c) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [abs_add_le (X r ω) c, h2 r]
  have h6 := abs_add_le ((Y r ω - w) - (X r ω ^ 2 - c ^ 2) - D r ω) (w - c ^ 2 - v)
  have h7 := abs_sub ((Y r ω - w) - (X r ω ^ 2 - c ^ 2)) (D r ω)
  have h8 := abs_sub (Y r ω - w) (X r ω ^ 2 - c ^ 2)
  rw [abs_of_nonneg (h3 r)] at h7
  linarith

theorem integrable_variance_error (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (r : ℕ)
    (κ : ℝ) : Integrable (fun ω => |Y r ω - w| + 2 * B * |X r ω - c| + D r ω + κ) μ :=
  ((((h.integrable_square r).sub (integrable_const w)).abs.add
    ((((h.memLp_mean r 1).integrable le_rfl).sub (integrable_const c)).abs.const_mul _)).add
      (h.integrable_loss hs r)).add (integrable_const _)

theorem integral_variance_error_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (r : ℕ)
    (κ : ℝ) : ∫ ω, (|Y r ω - w| + 2 * B * |X r ω - c| + D r ω + κ) ∂μ ≤
      5 * B ^ 2 / √s + κ + ∫ ω, D r ω ∂μ := by
  have hB := h.bound_nonneg
  have hY : Integrable (fun ω => |Y r ω - w|) μ :=
    ((h.integrable_square r).sub (integrable_const w)).abs
  have hX : Integrable (fun ω => 2 * B * |X r ω - c|) μ :=
    (((h.memLp_mean r 1).integrable le_rfl).sub (integrable_const c)).abs.const_mul _
  have hD : Integrable (fun ω => D r ω) μ := h.integrable_loss hs r
  have h1 : Integrable (fun ω => |Y r ω - w| + 2 * B * |X r ω - c|) μ := hY.add hX
  have h2 : Integrable (fun ω => |Y r ω - w| + 2 * B * |X r ω - c| + D r ω) μ := h1.add hD
  rw [integral_add h2 (integrable_const _), integral_add h1 hD, integral_add hY hX,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have h6 := mul_le_mul_of_nonneg_left (h.integral_abs_mean_sub_le hs r)
    (by positivity : 0 ≤ 2 * B)
  have h7 : B ^ 2 / √s + 2 * B * (2 * B / √s) = 5 * B ^ 2 / √s := by ring
  linarith [h.integral_abs_square_sub_le hs r]

omit [IsProbabilityMeasure μ] in
theorem integrable_stepVariance (n r : ℕ) : Integrable (stepVariance μ ℱ X c n r) μ :=
  integrable_condExp



theorem integral_abs_weighted_variance_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ)
    (v : ℝ) {ρ : ℕ → ℝ} {R : ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρ : ∀ r, ρ r ≤ R) :
    ∫ ω, |∑ r ∈ range K, ρ r * stepVariance μ ℱ X c n r ω -
        v * ∑ r ∈ range K, ρ r * (n * ((s + r + 1) ^ 2)⁻¹)| ∂μ ≤
      R * (5 * B ^ 2 / √s + 2 * pathLoss μ D s n + |w - c ^ 2 - v|) := by
  have hR : 0 ≤ R := (hρ0 0).trans (hρ 0)
  have hi (r : ℕ) : Integrable (fun ω => R * (n * ((s + r + 1) ^ 2)⁻¹ *
      (|Y r ω - w| + 2 * B * |X r ω - c| + D r ω + |w - c ^ 2 - v|))) μ :=
    ((h.integrable_variance_error hs r _).const_mul _).const_mul _
  have hi1 : Integrable (fun ω => ∑ r ∈ range K, ρ r * stepVariance μ ℱ X c n r ω) μ :=
    integrable_finsetSum _ fun r _ => (integrable_stepVariance n r).const_mul (ρ r)
  have hi0 : Integrable (fun ω => |∑ r ∈ range K, ρ r * stepVariance μ ℱ X c n r ω -
      v * ∑ r ∈ range K, ρ r * (n * ((s + r + 1) ^ 2)⁻¹)|) μ :=
    (hi1.sub (integrable_const _)).abs
  refine (integral_mono_ae hi0 (integrable_finsetSum _ fun r _ => hi r)
    (h.abs_weighted_variance_sub_le hs n K v hρ0 hρ)).trans ?_
  rw [integral_finsetSum _ fun r _ => hi r]
  have h5 (r : ℕ) : ∫ ω, R * (n * ((s + r + 1) ^ 2)⁻¹ *
      (|Y r ω - w| + 2 * B * |X r ω - c| + D r ω + |w - c ^ 2 - v|)) ∂μ ≤
        R * (n * ((s + r + 1) ^ 2)⁻¹ * (5 * B ^ 2 / √s + |w - c ^ 2 - v|) +
          n * ((s + r + 1) ^ 2)⁻¹ * ∫ ω, D r ω ∂μ) := by
    rw [integral_const_mul, integral_const_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.integral_variance_error_le hs r _) (by positivity)) hR
  have hG := sum_scaled_gain_le hs hn K
  have hL := h.sum_gain_loss_le hs hΘ n K
  have hκ : 0 ≤ 5 * B ^ 2 / √s + |w - c ^ 2 - v| := by positivity
  refine (sum_le_sum fun r _ => h5 r).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hR
  linarith [mul_le_mul_of_nonneg_right hG hκ]

end HarmonicPath

section Weights

variable {k : ℕ}

 
noncomputable def stepWeight (θ : Fin k → ℝ) (a : Fin k → ℕ) (r : ℕ) : ℝ :=
  ∑ j, if r < a j then θ j else 0

theorem abs_stepWeight_le (θ : Fin k → ℝ) (a : Fin k → ℕ) (r : ℕ) :
    |stepWeight θ a r| ≤ ∑ j, |θ j| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem sum_range_ite_lt {a K : ℕ} (ha : a ≤ K) (g : ℕ → ℝ) :
    ∑ r ∈ range K, (if r < a then g r else 0) = ∑ r ∈ range a, g r := by
  rw [← sum_filter]
  refine sum_congr (ext fun r => ?_) fun _ _ => rfl
  rw [mem_filter, mem_range, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.trans_le ha, h⟩⟩

 
theorem sum_stepWeight_mul (θ : Fin k → ℝ) {a : Fin k → ℕ} {K : ℕ} (ha : ∀ j, a j ≤ K)
    (S : ℕ → ℝ) : ∑ r ∈ range K, stepWeight θ a r * (S (r + 1) - S r) =
      ∑ j, θ j * (S (a j) - S 0) := by
  simp only [stepWeight, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_range_sub, mul_sum, ← sum_range_ite_lt (ha j) fun r => θ j * (S (r + 1) - S r)]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp

 
theorem sum_stepWeight_sq_mul (θ : Fin k → ℝ) {a : Fin k → ℕ} {K : ℕ} (ha : ∀ j, a j ≤ K)
    (g : ℕ → ℝ) : ∑ r ∈ range K, stepWeight θ a r ^ 2 * g r =
      ∑ i, ∑ j, θ i * θ j * ∑ r ∈ range (min (a i) (a j)), g r := by
  have h0 (r : ℕ) : stepWeight θ a r ^ 2 * g r =
      ∑ i, ∑ j, if r < min (a i) (a j) then θ i * θ j * g r else 0 := by
    rw [stepWeight, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : r < a i <;> by_cases h2 : r < a j <;> simp [h1, h2]
  simp only [h0]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, sum_range_ite_lt ((min_le_left _ _).trans (ha i)) fun r => θ i * θ j * g r]

end Weights

section Gains

variable {s : ℝ}



theorem sum_gain_mem (hs : 0 < s) (n : ℕ) {t : I} {a : ℕ} (ha : clockIndex s t = a) :
    n / s * (t - 1 / s) ≤ ∑ r ∈ range a, (n : ℝ) * ((s + r + 1) ^ 2)⁻¹ ∧
      ∑ r ∈ range a, (n : ℝ) * ((s + r + 1) ^ 2)⁻¹ ≤ n / s * t := by
  have h1 := (natCast_le_clockIndex_iff hs).1 ha.ge
  have h2 : ¬((a + 1 : ℕ) : ℕ∞) ≤ clockIndex s t := by
    rw [ha, Nat.cast_le]
    exact Nat.not_succ_le_self a
  rw [natCast_le_clockIndex_iff hs, not_le] at h2
  push_cast at h2
  have hn : (0 : ℝ) ≤ n / s := by positivity
  have h3 (y : ℝ) : (n : ℝ) * y = n / s * (s * y) := by field_simp
  rw [← mul_sum, h3]
  constructor
  · refine mul_le_mul_of_nonneg_left (le_trans ?_
      (mul_le_mul_of_nonneg_left (le_sum_inv_sq hs a) hs.le)) hn
    have h4 : s * (s + a + 1)⁻¹ = 1 - (a + 1) / (s + (a + 1)) := by
      rw [← add_assoc, eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div,
        div_eq_one_iff_eq (by positivity)]
      ring
    have h5 : 1 - 1 / s ≤ s * (s + 1)⁻¹ := by
      rw [← div_eq_mul_inv, one_sub_div hs.ne', div_le_div_iff₀ hs (by positivity)]
      nlinarith
    rw [mul_sub, h4]
    linarith
  · refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sum_inv_sq_le hs a)
      hs.le).trans ?_) hn
    have h4 : s * (s + a)⁻¹ = 1 - a / (s + a) := by
      rw [eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div, div_eq_one_iff_eq (by positivity)]
    rw [mul_sub, mul_inv_cancel₀ hs.ne', h4]
    linarith

end Gains

end CovarianceLoss.GaussianInterval
