import Mathlib.Probability.Martingale.Convergence
import Probability.Summability












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

section Remainder

variable {c : ℕ → ℝ}

 
noncomputable def remainder (c : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, c (k + n)

theorem remainder_nonneg (hc : ∀ n, 0 ≤ c n) (n : ℕ) : 0 ≤ remainder c n :=
  tsum_nonneg fun _ => hc _

theorem remainder_eq_add (hc : Summable c) (n : ℕ) : remainder c n = c n + remainder c (n + 1) := by
  rw [remainder, remainder, ((summable_nat_add_iff n).2 hc).tsum_eq_zero_add, zero_add]
  simp only [add_assoc, add_comm 1 n]

theorem tendsto_remainder (c : ℕ → ℝ) : Tendsto (remainder c) atTop (𝓝 0) :=
  tendsto_sum_nat_add c

end Remainder



theorem not_eventually_le_of_summable_mul {g w : ℕ → ℝ} {δ : ℝ} (hg : ∀ n, 0 ≤ g n)
    (hg' : ¬ Summable g) (hδ : 0 < δ) (hs : Summable fun n => g n * w n) :
    ¬ ∀ᶠ n in atTop, δ ≤ w n := by
  intro h
  refine hg' ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => hg _) (fun n => ?_)
    (((summable_nat_add_iff N).2 hs).mul_left δ⁻¹)
  calc g (n + N) = δ⁻¹ * (g (n + N) * δ) := by field_simp
    _ ≤ δ⁻¹ * (g (n + N) * w (n + N)) := by
        have h1 := hN (n + N) (Nat.le_add_left N n)
        have h2 := hg (n + N)
        gcongr



theorem eq_zero_of_summable_mul {g z : ℕ → ℝ} {l : ℝ} (hg : ∀ n, 0 ≤ g n) (hg' : ¬ Summable g)
    (hz : ∀ n, 0 ≤ z n) (hl : Tendsto z atTop (𝓝 l)) (hs : Summable fun n => g n * z n) : l = 0 := by
  refine le_antisymm (not_lt.1 fun hpos => ?_) (ge_of_tendsto' hl hz)
  exact not_eventually_le_of_summable_mul hg hg' (half_pos hpos) hs
    ((hl.eventually (lt_mem_nhds (half_lt_self hpos))).mono fun _ h => h.le)

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {Z W : ℕ → Ω → ℝ} {c : ℕ → ℝ}



structure IsAlmostSupermartingale (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Z W : ℕ → Ω → ℝ)
    (c : ℕ → ℝ) : Prop where
  adapted : StronglyAdapted ℱ Z
  integrable : ∀ n, Integrable (Z n) μ
  nonneg : ∀ n ω, 0 ≤ Z n ω
  measurable_loss : ∀ n, Measurable (W n)
  integrable_loss : ∀ n, Integrable (W n) μ
  loss_nonneg : ∀ n ω, 0 ≤ W n ω
  error_nonneg : ∀ n, 0 ≤ c n
  summable_error : Summable c
  condExp_le : ∀ n, μ[Z (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => Z n ω - W n ω + c n

namespace IsAlmostSupermartingale

variable [IsFiniteMeasure μ] (h : IsAlmostSupermartingale μ ℱ Z W c)
include h

theorem integrable_add_remainder (n : ℕ) : Integrable (fun ω => Z n ω + remainder c n) μ :=
  (h.integrable n).add (integrable_const _)

 
theorem condExp_add_remainder_le (n : ℕ) :
    μ[fun ω => Z (n + 1) ω + remainder c (n + 1) | ℱ n] ≤ᵐ[μ]
      fun ω => Z n ω + remainder c n - W n ω := by
  have h1 := condExp_add (h.integrable (n + 1)) (integrable_const (μ := μ) (remainder c (n + 1))) (ℱ n)
  have h2 : μ[fun _ : Ω => remainder c (n + 1) | ℱ n] = fun _ => remainder c (n + 1) :=
    condExp_const (ℱ.le n) _
  filter_upwards [h1, h.condExp_le n] with ω h3 h4
  have h5 := remainder_eq_add h.summable_error n
  rw [Pi.add_apply, h2] at h3
  change (μ[Z (n + 1) + fun _ => remainder c (n + 1) | ℱ n]) ω ≤ _
  rw [h3]
  linarith

 
theorem supermartingale : Supermartingale (fun n ω => Z n ω + remainder c n) ℱ μ := by
  refine supermartingale_nat (fun n => (h.adapted n).add stronglyMeasurable_const)
    h.integrable_add_remainder fun n => ?_
  filter_upwards [h.condExp_add_remainder_le n] with ω h1
  linarith [h.loss_nonneg n ω]

theorem integral_add_remainder_succ_le (n : ℕ) :
    ∫ ω, (Z (n + 1) ω + remainder c (n + 1)) ∂μ ≤
      ∫ ω, (Z n ω + remainder c n) ∂μ - ∫ ω, W n ω ∂μ := by
  rw [← integral_condExp (ℱ.le n),
    ← integral_sub (h.integrable_add_remainder n) (h.integrable_loss n)]
  exact integral_mono_ae integrable_condExp
    ((h.integrable_add_remainder n).sub (h.integrable_loss n)) (h.condExp_add_remainder_le n)

theorem sum_integral_loss_add_le (n : ℕ) :
    ∑ i ∈ range n, ∫ ω, W i ω ∂μ + ∫ ω, (Z n ω + remainder c n) ∂μ ≤
      ∫ ω, (Z 0 ω + remainder c 0) ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ]
      linarith [h.integral_add_remainder_succ_le n]

omit [IsFiniteMeasure μ] in
theorem integral_add_remainder_nonneg (n : ℕ) : 0 ≤ ∫ ω, (Z n ω + remainder c n) ∂μ :=
  integral_nonneg fun ω => add_nonneg (h.nonneg n ω) (remainder_nonneg h.error_nonneg n)

 
theorem sum_integral_loss_le (n : ℕ) :
    ∑ i ∈ range n, ∫ ω, W i ω ∂μ ≤ ∫ ω, (Z 0 ω + remainder c 0) ∂μ := by
  linarith [h.sum_integral_loss_add_le n, h.integral_add_remainder_nonneg n]

theorem summable_integral_loss : Summable fun n => ∫ ω, W n ω ∂μ :=
  summable_of_sum_range_le (fun n => integral_nonneg (h.loss_nonneg n)) h.sum_integral_loss_le

 
theorem tsum_integral_loss_le :
    ∑' n, ∫ ω, W n ω ∂μ ≤ ∫ ω, (Z 0 ω + remainder c 0) ∂μ :=
  h.summable_integral_loss.tsum_le_of_sum_range_le h.sum_integral_loss_le

 
theorem ae_summable_loss : ∀ᵐ ω ∂μ, Summable fun n => W n ω :=
  Agreement.Probability.ae_summable_of_nonneg h.measurable_loss h.loss_nonneg h.integrable_loss
    h.summable_integral_loss

 
theorem ae_exists_tendsto : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => Z n ω) atTop (𝓝 l) := by
  have hbdd : ⨆ n, eLpNorm ((-fun n ω => Z n ω + remainder c n) n) 1 μ < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_)
      (ENNReal.ofReal_lt_top (r := ∫ ω, (Z 0 ω + remainder c 0) ∂μ))
    have h1 : (-fun n ω => Z n ω + remainder c n) n = -fun ω => Z n ω + remainder c n := rfl
    rw [h1, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm
      (h.integrable_add_remainder n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable_add_remainder n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ∀ ω, ‖Z n ω + remainder c n‖ = Z n ω + remainder c n := fun ω =>
      Real.norm_of_nonneg (add_nonneg (h.nonneg n ω) (remainder_nonneg h.error_nonneg n))
    simp only [h2]
    have h3 := sum_nonneg fun i (_ : i ∈ range n) => integral_nonneg (μ := μ) (h.loss_nonneg i)
    linarith [h.sum_integral_loss_add_le n]
  filter_upwards [h.supermartingale.neg.exists_ae_tendsto_of_bdd hbdd] with ω hω
  obtain ⟨l, hl⟩ := hω
  refine ⟨-l, ?_⟩
  have h1 := (hl.neg).sub (tendsto_remainder c)
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  simp

end IsAlmostSupermartingale



theorem IsAlmostSupermartingale.ae_tendsto_zero [IsFiniteMeasure μ] {g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (hg' : ¬ Summable g)
    (h : IsAlmostSupermartingale μ ℱ Z (fun n ω => g n * Z n ω) c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
  filter_upwards [h.ae_exists_tendsto, h.ae_summable_loss] with ω h1 h2
  obtain ⟨l, hl⟩ := h1
  rwa [eq_zero_of_summable_mul hg hg' (fun n => h.nonneg n ω) hl h2] at hl

end CovarianceLoss.PersistentCoverage
