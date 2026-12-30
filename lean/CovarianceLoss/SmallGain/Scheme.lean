import CovarianceLoss.SmallGain.LocalMartingale
import CovarianceLoss.SmallGain.SchemePath

















namespace CovarianceLoss.SmallGain

open MeasureTheory Filter Finset Asymptotics BergerCorollary
open scoped Topology ENNReal

section Weight

variable {b : ℕ → ℝ} {B ζ : ℝ}

 
theorem tendsto_rpow_mul_stepWeight (hB : 0 < B) (hb : Tendsto b atTop (𝓝 B)) (ζ : ℝ) :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ (1 - ζ) * stepWeight ζ b i) atTop (𝓝 (1 / B)) := by
  have h1 : Tendsto (fun i : ℕ => (1 + 1 / ((i : ℝ) + 1)) ^ ζ) atTop (𝓝 1) := by
    have h2 := (tendsto_one_div_succ.const_add 1).rpow_const (p := ζ) (Or.inl (by norm_num))
    simpa using h2
  refine (h1.div hb hB.ne').congr fun i => ?_
  have h3 : (0 : ℝ) < i + 1 := by positivity
  have h4 : ((i : ℝ) + 2) ^ ζ = ((i : ℝ) + 1) ^ ζ * (1 + 1 / ((i : ℝ) + 1)) ^ ζ := by
    rw [← Real.mul_rpow h3.le (by positivity)]
    congr 1
    field_simp
    ring
  rw [Pi.div_apply, stepWeight, h4, Real.rpow_sub h3, Real.rpow_one]
  have h5 := (Real.rpow_pos_of_pos h3 ζ).ne'
  field_simp

theorem summable_stepWeight_sq (hB : 0 < B) (hb : Tendsto b atTop (𝓝 B)) (hζ : ζ < 1 / 2) :
    Summable fun i => stepWeight ζ b i ^ 2 := by
  refine summable_of_isBigO_nat (summable_succ_rpow (q := 2 * (ζ - 1)) (by linarith)) ?_
  have h1 := ((tendsto_rpow_mul_stepWeight hB hb ζ).pow 2).isBigO_one ℝ
  have h2 := (isBigO_refl (fun i : ℕ => ((i : ℝ) + 1) ^ (2 * (ζ - 1))) atTop).mul h1
  refine h2.congr (fun i => ?_) fun i => mul_one _
  have h3 : (0 : ℝ) < i + 1 := by positivity
  rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_add h3]
  have h4 : 2 * (ζ - 1) + (1 - ζ) * ((2 : ℕ) : ℝ) = 0 := by
    push_cast
    ring
  rw [h4, Real.rpow_zero, one_mul]

end Weight

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {M : ℝ → ℝ}
  {θ β B : ℝ} {x b ε : ℕ → Ω → ℝ}





structure QuasiAdaptive (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (M : ℝ → ℝ) (B : ℝ)
    (x b ε : ℕ → Ω → ℝ) : Prop where
  state : ∀ i, Measurable[ℱ i] (x (i + 1))
  gain : ∀ i, Measurable[ℱ i] (b (i + 1))
  gain_pos : ∀ i, ∀ᵐ ω ∂μ, 0 < b (i + 1) ω
  gain_lim : ∀ᵐ ω ∂μ, Tendsto (fun i => b i ω) atTop (𝓝 B)
  noise : LocalDifferences μ ℱ ε
  bounded : ∀ᵐ ω ∂μ, ∃ K, ∀ i, condSq μ ℱ ε i ω ≤ K
  step : ∀ i : ℕ, ∀ᵐ ω ∂μ, x (i + 2) ω =
    x (i + 1) ω - (M (x (i + 1) ω) + ε (i + 1) ω) / ((i + 1) * b (i + 1) ω)

 
def HasGainRate (μ : Measure Ω) (b : ℕ → Ω → ℝ) (B κ : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, (fun n => b n ω - B) =o[atTop] fun n : ℕ => (n : ℝ) ^ (-κ)

 
theorem hasGainRate_const {B κ : ℝ} : HasGainRate μ (fun _ _ => B) B κ :=
  ae_of_all _ fun _ => by simpa only [sub_self] using isLittleO_zero _ _

 
noncomputable def noiseWeight (b : ℕ → Ω → ℝ) (ζ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  stepWeight ζ (fun i => b (i + 1) ω) i

namespace QuasiAdaptive

theorem ae_schemePath (h : QuasiAdaptive μ ℱ M B x b ε) : ∀ᵐ ω ∂μ,
    SchemePath M B (fun i => x (i + 1) ω) (fun i => b (i + 1) ω) fun i => ε (i + 1) ω := by
  filter_upwards [ae_all_iff.2 h.step, ae_all_iff.2 h.gain_pos, h.gain_lim] with ω h1 h2 h3
  exact ⟨h1, h2, (tendsto_add_atTop_iff_nat 1).2 h3⟩

theorem measurable_noiseWeight (h : QuasiAdaptive μ ℱ M B x b ε) (ζ : ℝ) (i : ℕ) :
    Measurable[ℱ i] (noiseWeight b ζ i) :=
  measurable_const.div ((h.gain i).const_mul _)

variable [IsProbabilityMeasure μ]

 
theorem ae_exists_tendsto_noiseSum (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B) {ζ : ℝ}
    (hζ : ζ < 1 / 2) : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ i ∈ range n,
      stepWeight ζ (fun i => b (i + 1) ω) i * ε (i + 1) ω) atTop (𝓝 l) := by
  have hw := h.measurable_noiseWeight ζ
  filter_upwards [(h.noise.weighted hw).ae_exists_tendsto_sum, condSq_weighted h.noise hw,
    h.ae_schemePath, h.bounded] with ω h1 h2 h3 ⟨K, hK⟩
  refine h1 ?_
  simp only [h2]
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (condSq_nonneg i ω))
    (fun i => mul_le_mul_of_nonneg_left (hK i) (sq_nonneg _)) ?_
  exact (summable_stepWeight_sq hB h3.gain_lim hζ).mul_right K

 
theorem ae_tendsto_state (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B) (hM : Restoring M θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 θ) := by
  filter_upwards [h.ae_schemePath, h.ae_exists_tendsto_noiseSum hB (ζ := 0) (by norm_num)]
    with ω h1 ⟨l, hl⟩
  exact (tendsto_add_atTop_iff_nat 1).1 (h1.tendsto_state hB hM hl)



theorem ae_exists_tendsto_add_noise (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B)
    (hM : RegressionFunction M θ β) (hγ : β / B ≤ 1 / 2) {η κ : ℝ} (hη : 0 < η)
    (hH : HasHolderSlope M θ β η) (hκ : 0 < κ) (hb : HasGainRate μ b B κ) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (β / B) * (x (n + 1) ω - θ) +
      ∑ i ∈ range n, noiseWeight b (β / B) i ω * ε (i + 1) ω) atTop (𝓝 L) := by
  obtain ⟨ζ, p, hζ, hζγ, hp, hp1, hpκ, hpη, hgap⟩ :=
    exists_exponents (div_pos hM.slope_pos hB) (by linarith : β / B ≤ 1) hη hκ
  filter_upwards [h.ae_schemePath, h.ae_exists_tendsto_noiseSum hB (ζ := 0) (by norm_num),
    h.ae_exists_tendsto_noiseSum hB (ζ := ζ) (by linarith), hb] with ω h1 h2 h3 h4
  refine h1.exists_tendsto_add_noise hB hM (by linarith) hη hH ?_ hζ.le hζγ hp hp1 hpκ hpη hgap
    h2 h3
  have h5 := (h4.comp_tendsto (tendsto_add_atTop_nat 1)).isBigO
  refine h5.congr (fun i => rfl) fun i => ?_
  simp



theorem exists_limit (h : QuasiAdaptive μ ℱ M B x b ε) (hB : 0 < B)
    (hM : RegressionFunction M θ β) (hγ : β / B < 1 / 2) {η κ : ℝ} (hη : 0 < η)
    (hH : HasHolderSlope M θ β η) (hκ : 0 < κ) (hb : HasGainRate μ b B κ) :
    ∃ z : Ω → ℝ, Measurable z ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (β / B) * (x n ω - θ)) atTop (𝓝 (z ω)) := by
  have h1 : ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) ^ (β / B) * (x (n + 1) ω - θ)) atTop (𝓝 L) := by
    filter_upwards [h.ae_exists_tendsto_add_noise hB hM hγ.le hη hH hκ hb,
      h.ae_exists_tendsto_noiseSum hB hγ] with ω ⟨L, hL⟩ ⟨l, hl⟩
    refine ⟨L - l, (hL.sub hl).congr fun n => ?_⟩
    simp only [noiseWeight, add_sub_cancel_right, Nat.cast_add, Nat.cast_one]
  obtain ⟨z, hz, h2⟩ := measurable_limit_of_tendsto_metrizable_ae (fun n =>
    ((((h.state n).mono (ℱ.le n) le_rfl).sub_const θ).const_mul _).aemeasurable) h1
  refine ⟨z, hz, ?_⟩
  filter_upwards [h2] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).1 hω

end QuasiAdaptive

section Cost

 
theorem tendsto_sum_div_rpow {t : ℕ → ℝ} {A s : ℝ} (hs : s < 1)
    (h : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ s * t i) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, t i) / (n : ℝ) ^ (1 - s)) atTop (𝓝 (A / (1 - s))) := by
  have hs' : 0 < 1 - s := by linarith
  set u : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ (1 - s) - (i : ℝ) ^ (1 - s) with hu
  have hsum (n : ℕ) : ∑ i ∈ range n, u i = (n : ℝ) ^ (1 - s) := by
    have h1 := Finset.sum_range_sub (fun i : ℕ => (i : ℝ) ^ (1 - s)) n
    simpa [hu, Real.zero_rpow hs'.ne'] using h1
  have hu0 (i : ℕ) : 0 ≤ u i :=
    sub_nonneg.2 (Real.rpow_le_rpow i.cast_nonneg (by linarith) hs'.le)
  have hulim : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ s * u i) atTop (𝓝 (1 - s)) := by
    have hd : HasDerivAt (fun y : ℝ => 1 - (1 - y) ^ (1 - s)) (1 - s) 0 := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h2 := (h1.rpow_const (p := 1 - s) (Or.inl (by norm_num))).const_sub 1
      refine h2.congr_deriv ?_
      norm_num
    have h1 := hd.tendsto_slope_zero
    have h2 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_succ, Eventually.of_forall fun i =>
        (by positivity : (1 / ((i : ℝ) + 1)) ≠ 0)⟩
    refine (h1.comp h2).congr fun i => ?_
    have h3 : (0 : ℝ) < i + 1 := by positivity
    have h4 : (1 : ℝ) - 1 / (i + 1) = i / (i + 1) := by
      field_simp
      ring
    simp only [Function.comp_apply, zero_add, sub_zero, Real.one_rpow, sub_self, smul_eq_mul, hu,
      h4, Real.div_rpow i.cast_nonneg h3.le]
    rw [Real.rpow_sub h3, Real.rpow_one]
    have h5 := (Real.rpow_pos_of_pos h3 s).ne'
    field_simp
  have hinf : Tendsto (fun n => ∑ i ∈ range n, u i) atTop atTop := by
    simp only [hsum]
    exact (tendsto_rpow_atTop hs').comp tendsto_natCast_atTop_atTop
  have hupos : ∀ᶠ i in atTop, 0 < u i := by
    filter_upwards [hulim.eventually_const_lt hs'] with i hi
    exact pos_of_mul_pos_right hi (by positivity)
  have hlo : (fun i => t i - A / (1 - s) * u i) =o[atTop] u := by
    refine (isLittleO_iff_tendsto' (hupos.mono fun i hi h0 => absurd h0 hi.ne')).2 ?_
    have h1 := (h.div hulim hs'.ne').sub_const (A / (1 - s))
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hupos] with i hi
    have h2 : (((i : ℝ) + 1) ^ s) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) s).ne'
    rw [Pi.div_apply, mul_div_mul_left _ _ h2]
    field_simp
  have h1 := (hlo.sum_range hu0 hinf).tendsto_div_nhds_zero
  have h2 := h1.add_const (A / (1 - s))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h3 : (n : ℝ) ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  rw [sum_sub_distrib, ← mul_sum, hsum]
  field_simp
  ring



theorem tendsto_cost {x : ℕ → ℝ} {θ γ z : ℝ} (hγ : γ < 1 / 2)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ γ * (x n - θ)) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, (x (i + 1) - θ) ^ 2) / (n : ℝ) ^ (1 - 2 * γ)) atTop
      (𝓝 (z ^ 2 / (1 - 2 * γ))) := by
  refine tendsto_sum_div_rpow (by linarith) ?_
  refine (((tendsto_add_atTop_iff_nat 1).2 h).pow 2).congr fun i => ?_
  have h1 : (0 : ℝ) ≤ i + 1 := by positivity
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast
  rw [mul_comm γ]

end Cost

end CovarianceLoss.SmallGain
