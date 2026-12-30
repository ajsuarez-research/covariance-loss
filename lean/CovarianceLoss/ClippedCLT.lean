import CovarianceLoss.ClippedLimit

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

section Fixed

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c : ℝ}

variable {G : ℝ} {Y : ℕ → Ω → ℝ}

variable {s x : ℝ}

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem SignRow.bracket_le (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∀ᵐ ω ∂μ, ∑ i ∈ range j, bracket s x Y i ω ≤ 1 := by
  filter_upwards [ae_all_iff.2 h.clock.ceiling] with ω hω
  exact (sum_le_sum fun i _ => hω i).trans (h.clock.sum_le j)

theorem SignRow.bracket_error (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∫ ω, |(∑ i ∈ range j, bracket s x Y i ω) - 1| ∂μ ≤
      remaining s j + (1 / s + x ^ 2) := by
  have he : (fun ω => |(∑ i ∈ range j, bracket s x Y i ω) - 1|) =ᵐ[μ]
      fun ω => remaining s j +
        ((∑ i ∈ range j, duration s i) - (∑ i ∈ range j, bracket s x Y i ω)) := by
    filter_upwards [h.bracket_le j] with ω hω
    rw [abs_of_nonpos (sub_nonpos.mpr hω), h.clock.sum_gain]
    ring
  rw [integral_congr_ae he, integral_add (integrable_const _) (h.clock.integrable_shortfall j),
    integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl (h.shortfall j)

theorem SignRow.bracket_probability (h : SignRow μ ℱ S Y s x c) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    μ.real {ω | ε ≤ |(∑ i ∈ range j, bracket s x Y i ω) - 1|} ≤
      (remaining s j + (1 / s + x ^ 2)) / ε := by
  have hi : Integrable (fun ω => |(∑ i ∈ range j, bracket s x Y i ω) - 1|) μ :=
    ((integrable_finsetSum _ fun _ hi =>
      (h.clock.row j).integrable_variance (mem_range.mp hi)).sub (integrable_const _)).abs
  rw [le_div_iff₀ he, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ => abs_nonneg _) hi ε).trans
    (h.bracket_error j)

end Fixed

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)}
  {S Y : ∀ n, ℕ → Ω n → ℝ} {s x : ℕ → ℝ} {c : ℝ} {L T : ∀ n, Ω n → ℝ}
variable {K : ℕ → ℕ}

theorem row_gaussian (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (s n) (x n) c)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hK : Tendsto (fun n => remaining (s n) (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((μ n).map (S n (K n))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  refine tendsto_martingaleRow_gaussianReal (ℱ := ℱ) (S := S) (K := K) (M := 1)
    (v := fun n => bracket (s n) (x n) (Y n)) (b := fun n => 2 / √(s n))
    (fun n => (h n).clock.row _) (fun n => (h n).clock.nonneg)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs))
    (fun n => (h n).bracket_le _) ?_
  intro ε he
  rw [← ENNReal.tendsto_toReal_zero_iff (by intro n; finiteness)]
  simp only [NNReal.coe_one]
  have hr : Tendsto (fun n => 1 / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hu := (hK.add (hr.add (hx.pow 2))).div_const ε
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => (h n).bracket_probability _ he) (by simpa using hu)

theorem terminal_gaussian (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (s n) (x n) c)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hK : Tendsto (fun n => remaining (s n) (K n)) atTop (𝓝 0))
    (hL : ∀ n, Measurable (L n))
    (hl : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω))) :
    Tendsto (fun n => ((μ n).map (L n)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hS (n : ℕ) := ((((h n).clock.row (K n)).adapted (K n) le_rfl).mono
    ((ℱ n).le (K n))).measurable
  refine tendsto_map_of_lintegral_abs_sub (P := μ) hL hS (row_gaussian h hs hx hK) ?_
  have h₀ : Tendsto (fun n => ∫ ω, |S n (K n) ω - L n ω| ∂μ n) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _)
      (fun n => (h n).clock.tail_abs (h n).clock.controlled (hl n) (K n)) (by simpa using hK.sqrt)
  have hm₀ := ENNReal.tendsto_ofReal h₀
  rw [ENNReal.ofReal_zero] at hm₀
  refine hm₀.congr ?_
  intro n
  have hm := (h n).clock.controlled
  have hT := ((h n).clock.tail_sq hm (hl n) (K n)).1
  have hi := (((hm.process.memLp (K n) 2).sub hT).integrable one_le_two).abs
  simp only [Pi.sub_def] at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)]
  exact lintegral_congr_ae (ae_of_all _ fun ω => congrArg ENNReal.ofReal (abs_sub_comm _ _))

noncomputable def clippedNormal (c : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal 0 1).toProbabilityMeasure.map (clip c)

theorem terminal_clipped (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (s n) (x n) c)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hK : Tendsto (fun n => remaining (s n) (K n)) atTop (𝓝 0))
    (hL : ∀ n, Measurable (L n)) (hT : ∀ n, Measurable (T n))
    (hl : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω)))
    (ht : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => Y n i ω) atTop (𝓝 (T n ω))) :
    Tendsto (fun n => ((μ n).map (T n)).toProbabilityMeasure) atTop
      (𝓝 (clippedNormal c)) := by
  have hc := (lipschitz_clip c).continuous
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (terminal_gaussian h hs hx hK hL hl) hc
  refine tendsto_map_of_lintegral_abs_sub (P := μ) hT (Y := fun n => clip c ∘ L n)
    (fun n => hc.measurable.comp (hL n)) (hw.congr ?_) ?_
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact Measure.map_map hc.measurable (hL n)
  have h₀ := ENNReal.tendsto_ofReal (tendsto_integral_clip h hs hx hl ht)
  rw [ENNReal.ofReal_zero] at h₀
  refine h₀.congr fun n => ?_
  have hi : Integrable (clip c ∘ L n) (μ n) := by
    refine Integrable.of_bound (hc.measurable.comp (hL n)).aestronglyMeasurable c
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (clip_mem (h n).cutoff (L n ω))
  have hT' := ((h n).clock.tail_sq (h n).controlled (ht n) 0).1
  exact ofReal_integral_eq_lintegral_ofReal (((hT'.integrable one_le_two).sub hi).abs)
    (ae_of_all _ fun _ => abs_nonneg _)

theorem remaining_quadratic {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => remaining (a + k n) (k n ^ 2)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h₂ : Tendsto (fun n => a / k n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using ((tendsto_const_nhds (x := a)).div_atTop h₁).add_const 1
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold remaining; positivity)
    ?_ (h₂.div_atTop h₁)
  filter_upwards [h₁.eventually (eventually_gt_atTop 0)] with n hn
  rw [remaining, Nat.cast_pow]
  calc
    _ ≤ (a + k n) / (k n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left (by positivity))
    _ = _ := by field_simp

theorem terminal_clipped_at_repeat {k : ℕ → ℕ} {a : ℝ}
    (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (a + k n) (x n) c)
    (ha : 0 < a) (hk : Tendsto k atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hL : ∀ n, Measurable (L n)) (hT : ∀ n, Measurable (T n))
    (hl : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω)))
    (ht : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => Y n i ω) atTop (𝓝 (T n ω))) :
    Tendsto (fun n => ((μ n).map (T n)).toProbabilityMeasure) atTop (𝓝 (clippedNormal c)) :=
  terminal_clipped (s := fun n => a + k n) (K := fun n => k n ^ 2) h
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hk))
    hx (remaining_quadratic hk ha) hL hT hl ht

end CovarianceLoss.GaussianInterval.Clipped
