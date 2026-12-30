import CovarianceLoss.ClippedHarmonic
import CovarianceLoss.GaussianInterval.MomentConvergence

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

theorem exists_cut {ε s : ℝ} (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ j : ℕ, ε ≤ remaining s j ∧ remaining s (j+1) < ε ∧ remaining s j < ε + 1 / (s+1) := by
  have ht : Tendsto (remaining s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop)
  have hex : ∃ j : ℕ, remaining s j < ε := (ht.eventually (gt_mem_nhds he)).exists
  have hu := Nat.find_spec hex
  cases hj : Nat.find hex with
  | zero =>
    rw [hj, remaining, Nat.cast_zero, add_zero, div_self hs.ne'] at hu
    exact absurd hu (not_lt.mpr he')
  | succ j =>
    rw [hj] at hu
    have hl := Nat.find_min hex (show j < Nat.find hex by omega)
    exact ⟨j, le_of_not_gt hl, hu, by linarith [remaining_step hs j, (duration_mem hs j).2]⟩

noncomputable def error (s x ε : ℝ) : ℝ :=
  2 * (2 / √s) * (1 / √ε) + stepRate ε (2 / √s) (1 / (s+1)) +
    3 * √(ε + 1 / (s+1)) + (1 / s + x ^ 2) * (1 / √ε)

theorem error_limit {s x : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (ε : ℝ) : Tendsto (fun n => error (s n) (x n) ε) atTop (𝓝 (3 * √ε)) := by
  have h₁ : Tendsto (fun n => 2 / √(s n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs)
  have h₂ : Tendsto (fun n => 1 / (s n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hs)
  have h₃ : Tendsto (fun n => 1 / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have h₄ := (h₁.const_mul (9 * (1 / ε))).add (h₂.const_mul (14 * (1 / (ε * √ε))))
  have h₅ := (((h₁.const_mul 2).mul_const (1 / √ε)).add h₄).add
    ((h₂.const_add ε).sqrt.const_mul 3)
  simpa only [error, stepRate, mul_zero, add_zero, zero_add, zero_pow (by decide : 2 ≠ 0),
    zero_mul] using h₅.add ((h₃.add (hx.pow 2)).mul_const (1 / √ε))

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)}
  {S Y : ∀ n, ℕ → Ω n → ℝ} {s x : ℕ → ℝ} {c : ℝ} {L T : ∀ n, Ω n → ℝ}

theorem tendsto_integral_clip (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (s n) (x n) c)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hl : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω)))
    (ht : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => Y n i ω) atTop (𝓝 (T n ω))) :
    Tendsto (fun n => ∫ ω, |T n ω - clip c (L n ω)| ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro δ hδ
  let r := min (δ / 6) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  have he : r ^ 2 ≤ 1 := by nlinarith [show r ≤ 1 from min_le_right _ _]
  have hδ' : 3 * √(r ^ 2) < δ := by
    rw [Real.sqrt_sq hr.le]
    linarith [show r ≤ δ / 6 from min_le_left _ _]
  filter_upwards [(error_limit hs hx (r ^ 2)).eventually (gt_mem_nhds hδ')] with n hn
  obtain ⟨j,hj,_,hk⟩ := exists_cut (h n).pos (sq_pos_of_pos hr) he
  refine ((h n).terminal_bound (hl n) (ht n) (sq_pos_of_pos hr) j hj).trans_lt (lt_of_le_of_lt ?_ hn)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk.le)
    (by norm_num))) le_rfl

end CovarianceLoss.GaussianInterval.Clipped
