import CovarianceLoss.ClippedTransform

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c : ℝ}

noncomputable def stepRate (ε b G : ℝ) : ℝ :=
  9 * (1 / ε) * b + 14 * (1 / (ε * √ε)) * G

theorem stepRate_nonneg {ε b G : ℝ} (he : 0 < ε) (hb : 0 ≤ b) (hG : 0 ≤ G) :
    0 ≤ stepRate ε b G := by
  unfold stepRate
  positivity

theorem abs_heat_remainder {ε b G w g d : ℝ} (he : 0 < ε) (hw : ε ≤ w)
    (hg : 0 ≤ g) (hg' : g ≤ G) (hd : |d| ≤ b) (hd' : d ^ 2 ≤ 4 * g) (c x : ℝ) :
    |heat c w (x + d) - heat c (w + g) x - slope c (w + g) x * d -
      curvature c (w + g) x * (d ^ 2 - g) / 2| ≤ stepRate ε b G * g := by
  have hw' := he.trans_le hw
  have hb := (abs_nonneg _).trans hd
  have hr := one_div_le_one_div_of_le he hw
  have ht := one_div_le_one_div_of_le (show 0 < ε * √ε by positivity)
    (mul_le_mul hw (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _) hw'.le)
  have hd3 : |d| ^ 3 ≤ b * (4 * g) := by
    rw [pow_succ', sq_abs]
    exact mul_le_mul hd hd' (sq_nonneg _) hb
  have h1 := mul_le_mul hr hd3 (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul hr hd (abs_nonneg _) (by positivity)) hg
  have h3 := mul_le_mul ht (mul_le_mul_of_nonneg_right hg' hg) (by positivity) (by positivity)
  refine (abs_heat_step c hw' hg x d).trans ?_
  unfold stepRate
  rw [div_eq_mul_inv (g ^ 2)]
  simp only [one_div] at h1 h2 h3 ⊢
  linarith only [h1, h2, h3]

theorem abs_residual_step {ε b G w g d v x y y' : ℝ} (he : 0 < ε) (hw : ε ≤ w)
    (hg : 0 ≤ g) (hg' : g ≤ G) (hd : |d| ≤ b) (hd' : d ^ 2 ≤ 4 * g) (hv : v ≤ g)
    (c : ℝ) (hy : y' - y = slope c (w + g) x * d) :
    |y' - heat c w (x + d) - (y - heat c (w + g) x) +
      (d ^ 2 - v) * (curvature c (w + g) x / 2)| ≤
        stepRate ε b G * g + (g - v) * (1 / √ε) := by
  have hp := he.trans_le (hw.trans (le_add_of_nonneg_right hg))
  have ht := abs_le.mp (abs_heat_remainder he hw hg hg' hd hd' c x)
  have ha := (abs_curvature_le c hp x).trans (one_div_le_one_div_of_le
    (by positivity) (Real.sqrt_le_sqrt (hw.trans (le_add_of_nonneg_right hg))))
  have ha' : |curvature c (w + g) x / 2| ≤ 1 / √ε := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (curvature c (w + g) x)]
  have hm := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hv)
  rw [← abs_of_nonneg (sub_nonneg.mpr hv), ← abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)] at hm
  have hm' := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith only [hy, ht.2, hm'.1], by linarith only [hy, ht.1, hm'.2]⟩

structure Clock (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (S v : ℕ → Ω → ℝ) (b : ℝ)
    (w g : ℕ → ℝ) (G : ℝ) : Prop where
  row : ∀ n, MartingaleRow μ ℱ S v b n
  nonneg : 0 ≤ b
  initial : w 0 = 1
  positive : ∀ i, 0 < w i
  step : ∀ i, w i = w (i+1) + g i
  gain : ∀ i, g i ∈ Icc 0 G
  jump : ∀ i, ∀ᵐ ω ∂μ, (S (i+1) ω - S i ω) ^ 2 ≤ 4 * g i
  ceiling : ∀ i, ∀ᵐ ω ∂μ, v i ω ≤ g i

namespace Clock

variable {G : ℝ} {Y : ℕ → Ω → ℝ}

theorem antitone (h : Clock μ ℱ S v b w g G) : Antitone w := by
  refine antitone_nat_of_succ_le fun i => ?_
  exact (le_add_of_nonneg_right (h.gain i).1).trans_eq (h.step i).symm

theorem sum_gain (h : Clock μ ℱ S v b w g G) (j : ℕ) : ∑ i ∈ range j, g i = 1 - w j := by
  induction j with
  | zero => simp [h.initial]
  | succ i ih =>
    rw [sum_range_succ, ih]
    linarith [h.step i]

theorem sum_le (h : Clock μ ℱ S v b w g G) (j : ℕ) : ∑ i ∈ range j, g i ≤ 1 := by
  rw [h.sum_gain]
  exact sub_le_self _ (h.positive _).le

theorem residual_le (h : Clock μ ℱ S v b w g G) (hy₀ : ∀ᵐ ω ∂μ, Y 0 ω = 0)
    (hy : ∀ i, ∀ᵐ ω ∂μ, Y (i+1) ω - Y i ω = slope c (w i) (S i ω) * (S (i+1) ω - S i ω))
    {ε : ℝ} (he : 0 < ε) (j : ℕ) (hj : ε ≤ w j) :
    ∀ᵐ ω ∂μ, |Y j ω - heat c (w j) (S j ω) + transform S v (halfCurvature c w S) j ω| ≤
      stepRate ε b G * (∑ i ∈ range j, g i) +
        ((∑ i ∈ range j, g i) - (∑ i ∈ range j, v i ω)) * (1 / √ε) := by
  induction j with
  | zero =>
    filter_upwards [hy₀, (h.row 0).start] with ω hy' hs
    simp [hy', hs, heat_zero, transform]
  | succ i ih =>
    filter_upwards [ih (hj.trans (h.antitone (Nat.le_succ i))), hy i, h.jump i, h.ceiling i,
      (h.row (i+1)).bound i (Nat.lt_succ_self _)] with ω h₀ h₁ h₂ h₃ h₄
    rw [h.step i] at h₁
    have hr := abs_residual_step he hj (h.gain i).1 (h.gain i).2 h₄ h₂ h₃ c h₁
    rw [add_sub_cancel, ← h.step i] at hr
    have ht := transform_step S v (halfCurvature c w S) i ω
    simp only [halfCurvature] at ht
    rw [sum_range_succ, sum_range_succ]
    exact abs_le.mpr ⟨by linarith only [ht, (abs_le.mp h₀).1, (abs_le.mp hr).1],
      by linarith only [ht, (abs_le.mp h₀).2, (abs_le.mp hr).2]⟩

theorem abs_clip_le (h : Clock μ ℱ S v b w g G) (hy₀ : ∀ᵐ ω ∂μ, Y 0 ω = 0)
    (hy : ∀ i, ∀ᵐ ω ∂μ, Y (i+1) ω - Y i ω = slope c (w i) (S i ω) * (S (i+1) ω - S i ω))
    (hc : 0 ≤ c) {ε : ℝ} (he : 0 < ε) (j : ℕ) (hj : ε ≤ w j) :
    ∀ᵐ ω ∂μ, |Y j ω - clip c (S j ω)| ≤
      |transform S v (halfCurvature c w S) j ω| + (stepRate ε b G + √(w j)) +
        ((∑ i ∈ range j, g i) - (∑ i ∈ range j, v i ω)) * (1 / √ε) := by
  filter_upwards [h.residual_le hy₀ hy he j hj] with ω hr
  have ht := mul_le_of_le_one_right (stepRate_nonneg he h.nonneg
    ((h.gain 0).1.trans (h.gain 0).2)) (h.sum_le j)
  have hu := abs_heat_sub_clip hc (h.positive j) (S j ω)
  have hv := le_abs_self (transform S v (halfCurvature c w S) j ω)
  have hw := neg_le_abs (transform S v (halfCurvature c w S) j ω)
  exact abs_le.mpr ⟨by linarith only [ht, (abs_le.mp hr).1, (abs_le.mp hu).1, hv],
    by linarith only [ht, (abs_le.mp hr).2, (abs_le.mp hu).2, hw]⟩

variable [IsProbabilityMeasure μ]

theorem integrable_shortfall (h : Clock μ ℱ S v b w g G) (j : ℕ) :
    Integrable (fun ω => (∑ i ∈ range j, g i) - (∑ i ∈ range j, v i ω)) μ :=
  (integrable_const _).sub (integrable_finsetSum _ fun _ hi =>
    (h.row j).integrable_variance (mem_range.mp hi))

theorem integral_clip_le (h : Clock μ ℱ S v b w g G) (hy₀ : ∀ᵐ ω ∂μ, Y 0 ω = 0)
    (hy : ∀ i, ∀ᵐ ω ∂μ, Y (i+1) ω - Y i ω = slope c (w i) (S i ω) * (S (i+1) ω - S i ω))
    (hc : 0 ≤ c) {ε : ℝ} (he : 0 < ε) (j : ℕ) (hj : ε ≤ w j) :
    ∫ ω, |Y j ω - clip c (S j ω)| ∂μ ≤
      2 * b * (1 / √ε) + (stepRate ε b G + √(w j)) +
        (∫ ω, (∑ i ∈ range j, g i) - (∑ i ∈ range j, v i ω) ∂μ) * (1 / √ε) := by
  have hm := transform_martingale h.row (halfCurvature_adapted h.row h.positive c)
    (fun i => ae_of_all μ (halfCurvature_bound h.positive c S i)) h.jump h.ceiling
  have hi := ((hm.memLp j 1).integrable le_rfl).abs
  have hs := (h.integrable_shortfall j).mul_const (1 / √ε)
  have ha := hi.add (integrable_const (stepRate ε b G + √(w j)))
  refine (integral_mono_of_nonneg (ae_of_all μ fun _ => abs_nonneg _) (ha.add hs)
    (h.abs_clip_le hy₀ hy hc he j hj)).trans ?_
  simp only [Pi.add_def] at ha ⊢
  rw [integral_add ha hs, integral_add hi (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_mul_const]
  exact add_le_add (add_le_add (transform_integral_abs h.row h.jump h.ceiling
    (fun i => (h.gain i).1) h.nonneg h.positive (h.sum_le j) he
      (fun i hi => hj.trans (h.antitone hi.le)) c) le_rfl) le_rfl

end Clock

end CovarianceLoss.GaussianInterval.Clipped
