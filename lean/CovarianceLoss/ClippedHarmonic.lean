import CovarianceLoss.ClippedTail
import CovarianceLoss.GaussianInterval.ExitStep

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c : ℝ}

variable {G : ℝ} {Y : ℕ → Ω → ℝ}

variable {s x : ℝ}

noncomputable def remaining (s : ℝ) (i : ℕ) : ℝ := s / (s + i)

noncomputable def duration (s : ℝ) (i : ℕ) : ℝ := clockStep s 0 i

noncomputable def scaleSq (s : ℝ) (i : ℕ) : ℝ := s / (s + i + 1) ^ 2

noncomputable def opinion (s x y : ℝ) : ℝ := x + y / √s

noncomputable def bracket (s x : ℝ) (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  scaleSq s i * (1 - opinion s x (Y i ω) ^ 2)

theorem remaining_step (hs : 0 < s) (i : ℕ) :
    remaining s i = remaining s (i+1) + duration s i := by
  have h := clockStep_eq hs (le_refl 0) (Nat.cast_nonneg i)
  simp only [add_zero] at h
  unfold remaining duration
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← h]
  ring

theorem duration_eq (s : ℝ) (i : ℕ) :
    duration s i = s / ((s + i) * (s + i + 1)) := by simp [duration, clockStep]

theorem duration_mem (hs : 0 < s) (i : ℕ) : duration s i ∈ Icc 0 (1 / (s + 1)) := by
  refine ⟨clockStep_nonneg hs le_rfl (Nat.cast_nonneg i), ?_⟩
  rw [duration_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem scaleSq_le (hs : 0 < s) (i : ℕ) : scaleSq s i ≤ duration s i := by
  rw [scaleSq, duration_eq, sq]
  exact div_le_div_of_nonneg_left hs.le (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem duration_sub_bracket (hs : 0 < s) (x : ℝ) (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    duration s i - bracket s x Y i ω =
      scaleSq s i * (1 / (s + i) + opinion s x (Y i ω) ^ 2) := by
  rw [duration_eq, bracket, scaleSq]
  field_simp
  ring

theorem jump_le (hs : 0 < s) (i : ℕ) {d : ℝ}
    (hd : |d| ≤ 2 * √s / (s + i + 1)) :
    |d| ≤ 2 / √s ∧ d ^ 2 ≤ 4 * duration s i := by
  constructor
  · have hp := Real.sqrt_pos.mpr hs
    refine hd.trans ?_
    rw [div_le_div_iff₀ (by positivity) hp, mul_assoc, Real.mul_self_sqrt hs.le]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hs.le] at ht
  refine ht.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (scaleSq_le hs i)
    (by norm_num : (0:ℝ) ≤ 4)))
  rw [scaleSq]
  ring

structure SignRow (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (S Y : ℕ → Ω → ℝ)
    (s x c : ℝ) : Prop where
  pos : 0 < s
  cutoff : 0 ≤ c
  start : ∀ᵐ ω ∂μ, S 0 ω = 0
  adapted : ∀ i, StronglyMeasurable[ℱ i] (S i)
  tracked_start : ∀ᵐ ω ∂μ, Y 0 ω = 0
  tracked : ∀ i, StronglyMeasurable[ℱ i] (Y i)
  jump : ∀ i, ∀ᵐ ω ∂μ, |S (i+1) ω - S i ω| ≤ 2 * √s / (s + i + 1)
  centered : ∀ i, μ[fun ω => S (i+1) ω - S i ω | ℱ i] =ᵐ[μ] 0
  variance : ∀ i, μ[fun ω => (S (i+1) ω - S i ω) ^ 2 | ℱ i] =ᵐ[μ] bracket s x Y i
  update : ∀ i, ∀ᵐ ω ∂μ,
    Y (i+1) ω - Y i ω = slope c (remaining s i) (S i ω) * (S (i+1) ω - S i ω)

namespace SignRow

theorem clock (h : SignRow μ ℱ S Y s x c) :
    Clock μ ℱ S (bracket s x Y) (2 / √s) (remaining s) (duration s) (1 / (s + 1)) := by
  have hs := h.pos
  refine ⟨fun k => ⟨h.start, fun i _ => h.adapted i, ?_, fun i _ =>
    (h.jump i).mono fun ω hω => (jump_le hs i hω).1, fun i _ => h.centered i,
    fun i _ => h.variance i⟩, by positivity, by simp [remaining, hs.ne'],
    fun i => by unfold remaining; positivity, remaining_step hs, duration_mem hs,
    fun i => (h.jump i).mono fun ω hω => (jump_le hs i hω).2, ?_⟩
  · intro i _
    have hc : Continuous fun y => scaleSq s i * (1 - opinion s x y ^ 2) := by
      unfold opinion
      fun_prop
    exact hc.comp_stronglyMeasurable (h.tracked i)
  intro i
  refine ae_of_all _ fun ω => sub_nonneg.mp ?_
  rw [duration_sub_bracket hs]
  unfold scaleSq
  positivity

variable [IsProbabilityMeasure μ]

theorem controlled (h : SignRow μ ℱ S Y s x c) : Controlled μ ℱ Y (2 / √s) (duration s) :=
  h.clock.feedback_controlled h.cutoff h.tracked_start h.tracked h.update

theorem integral_zero (h : SignRow μ ℱ S Y s x c) (i : ℕ) : ∫ ω, Y i ω ∂μ = 0 := by
  have hm := h.controlled.process.condExp_add 0 i
  rw [zero_add] at hm
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae hm]
  exact integral_eq_zero_of_ae h.tracked_start

theorem integral_sq_le (h : SignRow μ ℱ S Y s x c) (i : ℕ) :
    ∫ ω, Y i ω ^ 2 ∂μ ≤ 1 - remaining s i := by
  have h₀ : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂μ = 0 := integral_eq_zero_of_ae
    (h.tracked_start.mono fun ω hω => by simp [hω])
  have hi := h.clock.energy_antitone h.controlled (Nat.zero_le i)
  simp only [h₀, h.clock.initial] at hi
  simp only [Real.norm_eq_abs, sq_abs] at hi
  linarith

theorem integral_opinion_sq (h : SignRow μ ℱ S Y s x c) (i : ℕ) :
    ∫ ω, opinion s x (Y i ω) ^ 2 ∂μ = x ^ 2 + (∫ ω, Y i ω ^ 2 ∂μ) / s := by
  have hY := h.controlled.process.memLp i 2
  have he (ω : Ω) : opinion s x (Y i ω) ^ 2 =
      (x ^ 2 + (2 * x / √s) * Y i ω) + Y i ω ^ 2 / s := by
    rw [opinion, add_sq, div_pow, Real.sq_sqrt h.pos.le]
    ring
  have hm := (hY.integrable one_le_two).const_mul (2 * x / √s)
  simp_rw [he]
  rw [integral_add (f := fun ω => x ^ 2 + (2 * x / √s) * Y i ω)
    ((integrable_const _).add hm) (hY.integrable_sq.div_const _),
    integral_add (integrable_const _) hm, integral_const_mul, h.integral_zero,
    integral_const, probReal_univ, one_smul, mul_zero, add_zero, integral_div]

theorem step_shortfall (h : SignRow μ ℱ S Y s x c) (i : ℕ) :
    ∫ ω, duration s i - bracket s x Y i ω ∂μ ≤ duration s i * (1 / s + x ^ 2) := by
  have hs := h.pos
  have hY := h.controlled.process.memLp i 2
  have hm : MemLp (fun ω => opinion s x (Y i ω)) 2 μ :=
    (memLp_const x).add (by
      simp only [div_eq_inv_mul]
      exact hY.const_smul (√s)⁻¹)
  have hi : 1 / (s + i) + (1 - remaining s i) / s = 1 / s := by
    rw [remaining]
    field_simp
    ring
  simp_rw [duration_sub_bracket hs]
  rw [integral_const_mul, integral_add (integrable_const _) hm.integrable_sq,
    integral_const, probReal_univ, one_smul, h.integral_opinion_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (scaleSq_le hs i) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ scaleSq s i by unfold scaleSq; positivity)
  linarith [div_le_div_of_nonneg_right (h.integral_sq_le i) hs.le]

theorem shortfall (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∫ ω, (∑ i ∈ range j, duration s i) - (∑ i ∈ range j, bracket s x Y i ω) ∂μ ≤
      1 / s + x ^ 2 := by
  have hi : ∀ i ∈ range j, Integrable (fun ω => duration s i - bracket s x Y i ω) μ :=
    fun i hi => (integrable_const _).sub ((h.clock.row j).integrable_variance (mem_range.mp hi))
  simp_rw [← sum_sub_distrib]
  rw [integral_finsetSum (range j) hi]
  refine (sum_le_sum fun i _ => h.step_shortfall i).trans ?_
  rw [← sum_mul]
  have hs := h.pos
  exact mul_le_of_le_one_left (by positivity) (h.clock.sum_le j)

theorem terminal_bound (h : SignRow μ ℱ S Y s x c)
    {L T : Ω → ℝ} (hl : ∀ᵐ ω ∂μ, Tendsto (fun i => S i ω) atTop (𝓝 (L ω)))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω)))
    {ε : ℝ} (he : 0 < ε) (j : ℕ) (hj : ε ≤ remaining s j) :
    ∫ ω, |T ω - clip c (L ω)| ∂μ ≤
      2 * (2 / √s) * (1 / √ε) + stepRate ε (2 / √s) (1 / (s + 1)) +
        3 * √(remaining s j) + (1 / s + x ^ 2) * (1 / √ε) :=
  (h.clock.terminal_clip_le h.cutoff h.tracked_start h.tracked h.update hl ht he j hj).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.shortfall j) (by positivity)))

end SignRow

end CovarianceLoss.GaussianInterval.Clipped
