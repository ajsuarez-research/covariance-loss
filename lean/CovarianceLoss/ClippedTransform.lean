import CovarianceLoss.ClippedStep

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c : ℝ}

noncomputable def transform (S v A : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, ((S (i+1) ω - S i ω) ^ 2 - v i ω) * A i ω

theorem transform_step (S v A : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    transform S v A (k+1) ω - transform S v A k ω =
      ((S (k+1) ω - S k ω) ^ 2 - v k ω) * A k ω := by
  simp only [transform, sum_range_succ, add_sub_cancel_left]

theorem transform_adapted (h : ∀ n, MartingaleRow μ ℱ S v b n)
    (hA : ∀ i, StronglyMeasurable[ℱ i] (A i)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (transform S v A k) := by
  refine (range k).stronglyMeasurable_fun_sum (f := fun i ω =>
    ((S (i+1) ω - S i ω) ^ 2 - v i ω) * A i ω) ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hs := ((h k).adapted (i+1) hi').mono (ℱ.mono hi')
  have ht := ((h k).adapted i hi'.le).mono (ℱ.mono hi'.le)
  have hv := ((h k).adapted_variance i hi').mono (ℱ.mono hi'.le)
  exact (((hs.sub ht).pow 2).sub hv).mul ((hA i).mono (ℱ.mono hi'.le))

variable [IsProbabilityMeasure μ]

theorem transform_centered (h : ∀ n, MartingaleRow μ ℱ S v b n)
    (hA : ∀ i, StronglyMeasurable[ℱ i] (A i)) (ha : ∀ i, ∀ᵐ ω ∂μ, |A i ω| ≤ a i) (i : ℕ) :
    μ[fun ω => transform S v A (i+1) ω - transform S v A i ω | ℱ i] =ᵐ[μ] 0 := by
  have hi : i < i+1 := Nat.lt_succ_self _
  let f := fun ω => (S (i+1) ω - S i ω) ^ 2
  have hf : Integrable f μ := ((h (i+1)).memLp_increment hi 2).integrable_sq
  have hv := (h (i+1)).integrable_variance hi
  have hz : μ[f - v i | ℱ i] =ᵐ[μ] 0 := by
    refine (condExp_sub hf hv (ℱ i)).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le i) ((h (i+1)).adapted_variance i hi) hv]
    exact ((h (i+1)).variance i hi).mono fun ω hω => by
      rw [Pi.sub_apply, hω, sub_self, Pi.zero_apply]
  have hp : Integrable ((f - v i) • A i) μ :=
    (hf.sub hv).smul_bdd (a i) ((hA i).mono (ℱ.le i)).aestronglyMeasurable (ha i)
  have he : (fun ω => transform S v A (i+1) ω - transform S v A i ω) = (f - v i) • A i :=
    funext (transform_step S v A i)
  rw [he]
  refine (condExp_smul_of_aestronglyMeasurable_right (hf.sub hv) hp
    (hA i).aestronglyMeasurable).trans ?_
  filter_upwards [hz] with ω hω
  rw [Pi.smul_apply', hω, Pi.zero_apply, zero_smul]

theorem transform_martingale (h : ∀ n, MartingaleRow μ ℱ S v b n)
    (hA : ∀ i, StronglyMeasurable[ℱ i] (A i)) (ha : ∀ i, ∀ᵐ ω ∂μ, |A i ω| ≤ a i)
    (hd : ∀ i, ∀ᵐ ω ∂μ, (S (i+1) ω - S i ω) ^ 2 ≤ 4 * g i)
    (hv : ∀ i, ∀ᵐ ω ∂μ, v i ω ≤ g i) :
    BoundedMartingale μ ℱ (transform S v A) (fun i => min (b ^ 2) (4 * g i) * a i) := by
  refine ⟨ae_of_all _ (by simp [transform]), transform_adapted h hA, ?_,
    transform_centered h hA ha⟩
  intro i
  have hi : i < i+1 := Nat.lt_succ_self _
  filter_upwards [ha i, hd i, hv i, (h (i+1)).variance_nonneg hi,
    (h (i+1)).variance_le hi, (h (i+1)).bound i hi] with ω ha' hd' hv' h₀ h₁ h₂
  rw [transform_step, Real.norm_eq_abs, abs_mul]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  refine mul_le_mul ?_ ha' (abs_nonneg _) (le_min (sq_nonneg _) (by linarith))
  exact le_min (abs_le.mpr ⟨by nlinarith, by linarith⟩)
    (abs_le.mpr ⟨by nlinarith, by linarith⟩)

theorem transform_second_moment (h : ∀ n, MartingaleRow μ ℱ S v b n)
    (hA : ∀ i, StronglyMeasurable[ℱ i] (A i)) (ha : ∀ i, ∀ᵐ ω ∂μ, |A i ω| ≤ a i)
    (hd : ∀ i, ∀ᵐ ω ∂μ, (S (i+1) ω - S i ω) ^ 2 ≤ 4 * g i)
    (hv : ∀ i, ∀ᵐ ω ∂μ, v i ω ≤ g i) (hg : ∀ i, 0 ≤ g i)
    {j : ℕ} (hs : ∑ i ∈ range j, g i ≤ 1) {C : ℝ} (hC : ∀ i < j, |a i| ≤ C) :
    ∫ ω, transform S v A j ω ^ 2 ∂μ ≤ (2 * b * C) ^ 2 := by
  have hm := (transform_martingale h hA ha hd hv).second_moment_le j
  simp only [Real.norm_eq_abs, sq_abs] at hm
  refine hm.trans ?_
  calc
    _ ≤ ∑ i ∈ range j, (2 * b * C) ^ 2 * g i := by
      refine sum_le_sum fun i hi => ?_
      have hn := le_min (sq_nonneg b) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hg i))
      have h₁ := mul_le_mul (min_le_left (b ^ 2) (4 * g i)) (min_le_right (b ^ 2) (4 * g i))
        hn (sq_nonneg b)
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hC i (mem_range.mp hi)) 2
      rw [sq_abs] at h₂
      rw [mul_pow, sq (min _ _)]
      exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by have := hg i; positivity)).trans (le_of_eq (by ring))
    _ = (2 * b * C) ^ 2 * ∑ i ∈ range j, g i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hs

noncomputable def halfCurvature (c : ℝ) (w : ℕ → ℝ) (S : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  curvature c (w i) (S i ω) / 2

omit [IsProbabilityMeasure μ] in
theorem halfCurvature_adapted (h : ∀ n, MartingaleRow μ ℱ S v b n)
    (hw : ∀ i, 0 < w i) (c : ℝ) (i : ℕ) :
    StronglyMeasurable[ℱ i] (halfCurvature c w S i) := by
  have hc : Continuous fun x => curvature c (w i) x / 2 :=
    (((continuous_heatDensity (hw i)).comp (continuous_id.add continuous_const)).sub
      ((continuous_heatDensity (hw i)).comp (continuous_id.sub continuous_const))).div_const _
  exact hc.comp_stronglyMeasurable ((h i).adapted i le_rfl)

theorem halfCurvature_bound (hw : ∀ i, 0 < w i) (c : ℝ) (S : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    |halfCurvature c w S i ω| ≤ 1 / √(w i) := by
  rw [halfCurvature, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_curvature_le c (hw i) (S i ω), abs_nonneg (curvature c (w i) (S i ω))]

theorem transform_integral_abs (h : ∀ n, MartingaleRow μ ℱ S v b n)
    (hd : ∀ i, ∀ᵐ ω ∂μ, (S (i+1) ω - S i ω) ^ 2 ≤ 4 * g i)
    (hv : ∀ i, ∀ᵐ ω ∂μ, v i ω ≤ g i) (hg : ∀ i, 0 ≤ g i) (hb : 0 ≤ b)
    (hw : ∀ i, 0 < w i) {j : ℕ} (hs : ∑ i ∈ range j, g i ≤ 1)
    {ε : ℝ} (he : 0 < ε) (hle : ∀ i < j, ε ≤ w i) (c : ℝ) :
    ∫ ω, |transform S v (halfCurvature c w S) j ω| ∂μ ≤ 2 * b * (1 / √ε) := by
  have ha := halfCurvature_adapted h hw c
  have hp := fun i => ae_of_all μ (halfCurvature_bound hw c S i)
  have hm := transform_martingale h ha hp hd hv
  have hs' := transform_second_moment h ha hp hd hv hg hs (C := 1 / √ε) (by
    intro i hi
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / √(w i))]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (hle i hi)))
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 * b * (1 / √ε))] using
    integral_abs_le_sqrt (hm.memLp j 2) hs'

end CovarianceLoss.GaussianInterval.Clipped
