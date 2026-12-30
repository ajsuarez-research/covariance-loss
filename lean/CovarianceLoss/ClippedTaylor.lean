import CovarianceLoss.ClippedStopped
import CovarianceLoss.ClippedLimit

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

noncomputable def tailConstant : ℝ := (∫ z, |z| ∂gaussianReal 0 1) + 2

theorem tailConstant_pos : 0 < tailConstant :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem SignRow.taylor_bound [IsProbabilityMeasure μ] (h : SignRow μ ℱ S Y s x c)
    {L T : Ω → ℝ} (hl : ∀ᵐ ω ∂μ, Tendsto (fun i => S i ω) atTop (𝓝 (L ω)))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω)))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∫ ω, |T ω - clip c (L ω)| ∂μ ≤
      stoppedError s x ε + √(ε + 1 / (s+1)) * tailConstant := by
  obtain ⟨j,hj,_,hj'⟩ := exists_cut h.pos he he'
  have hl' := (h.clock.tail_sq h.clock.controlled hl j).1
  have ht' := (h.clock.tail_sq h.controlled ht j).1
  have hy := (h.controlled.process.memLp j 1).integrable le_rfl
  have hu := h.integrable_heat j
  have hv : Integrable (fun ω => clip c (L ω)) μ := by
    refine Integrable.of_bound ((lipschitz_clip c).continuous.comp_aestronglyMeasurable
      hl'.aestronglyMeasurable) c (ae_of_all _ fun ω => ?_)
    exact abs_le.mpr (clip_mem h.cutoff _)
  have h₁ := (hy.sub (ht'.integrable one_le_two)).abs
  have h₂ := (hy.sub hu).abs
  have h₃ := (hu.sub hv).abs
  have h₄ := h₁.add h₂
  refine (integral_mono ((ht'.integrable one_le_two).sub hv).abs (h₄.add h₃) ?_).trans ?_
  · intro ω
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [abs_sub_comm (Y j ω) (T ω)]
    exact (abs_sub_le _ (heat c (remaining s j) (S j ω)) _).trans
      (add_le_add (abs_sub_le _ (Y j ω) _) le_rfl)
  simp only [Pi.add_def, Pi.sub_def] at h₁ h₂ h₃ h₄ ⊢
  rw [integral_add h₄ h₃, integral_add h₁ h₂]
  refine (add_le_add (add_le_add (h.clock.tail_abs h.controlled ht j)
    (h.stopped_heat he j hj)) (h.terminal_heat hl j)).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hj'.le) tailConstant_pos.le))
  unfold tailConstant
  ring

theorem taylor_limit {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ℱ : ∀ n, Filtration ℕ (m n)} {S Y : ∀ n, ℕ → Ω n → ℝ} {s x : ℕ → ℝ}
    {L T : ∀ n, Ω n → ℝ} (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (s n) (x n) c)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hl : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω)))
    (ht : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => Y n i ω) atTop (𝓝 (T n ω))) :
    Tendsto (fun n => ∫ ω, |T n ω - clip c (L n ω)| ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro δ hδ
  have hp := tailConstant_pos
  let r := min (δ / 2 / tailConstant) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  have he : r ^ 2 ≤ 1 := by nlinarith [show r ≤ 1 from min_le_right _ _]
  have hδ' : 0 + √(r ^ 2 + 0) * tailConstant < δ := by
    rw [add_zero, zero_add, Real.sqrt_sq hr.le]
    exact ((le_div_iff₀ hp).mp (show r ≤ δ / 2 / tailConstant from min_le_left _ _)).trans_lt
      (half_lt_self hδ)
  have hv : Tendsto (fun n => 1 / (s n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hs)
  have hb := (stoppedError_limit hs hx (r ^ 2)).add
    ((hv.const_add (r ^ 2)).sqrt.mul_const tailConstant)
  filter_upwards [hb.eventually (gt_mem_nhds hδ')] with n hn
  exact ((h n).taylor_bound (hl n) (ht n) (sq_pos_of_pos hr) he).trans_lt hn

end CovarianceLoss.GaussianInterval.Clipped
