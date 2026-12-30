import CovarianceLoss.DistributionLimit.LevelPath
import CovarianceLoss.UniformLoss.BlockTail
import CovarianceLoss.UniformLoss.TailMoment














namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.DistributionLimit

open scoped ENNReal Topology unitInterval

universe u

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ} {s : ℝ}

theorem abs_levelPath_le (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ)
    (M : ProbabilityMeasure E) (t : ℝ) : |levelPath s q f M t| ≤ √s := by
  rw [levelPath, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg s) ?_
  have h1 : (M : Measure E).real {x | f x ≤ t} ≤ 1 := measureReal_le_one
  have h2 : q.real {x | f x ≤ t} ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ (M : Measure E).real {x | f x ≤ t} := measureReal_nonneg
  have h4 : 0 ≤ q.real {x | f x ≤ t} := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

 
noncomputable def levelOscillation (s : ℝ) (q : Measure E) (f : E → ℝ) (ρ : ℚ → ℚ)
    (M : ProbabilityMeasure E) : ℝ :=
  ⨆ r : ℚ, |levelPath s q f M r - levelPath s q f M (ρ r)|

section Basic

variable (q : Measure E) [IsProbabilityMeasure q] (ρ : ℚ → ℚ) (M : ProbabilityMeasure E)

theorem abs_levelPath_sub_le (t u : ℝ) :
    |levelPath s q f M t - levelPath s q f M u| ≤ 2 * √s := by
  have h1 := abs_levelPath_le (s := s) q f M t
  have h2 := abs_levelPath_le (s := s) q f M u
  linarith [abs_sub (levelPath s q f M t) (levelPath s q f M u)]

theorem bddAbove_levelOscillation :
    BddAbove (range fun r : ℚ => |levelPath s q f M r - levelPath s q f M (ρ r)|) :=
  ⟨2 * √s, by rintro _ ⟨r, rfl⟩; exact abs_levelPath_sub_le q M _ _⟩

theorem le_levelOscillation (r : ℚ) :
    |levelPath s q f M r - levelPath s q f M (ρ r)| ≤ levelOscillation s q f ρ M :=
  le_ciSup (bddAbove_levelOscillation q ρ M) r

theorem levelOscillation_nonneg : 0 ≤ levelOscillation s q f ρ M :=
  (abs_nonneg _).trans (le_levelOscillation q ρ M 0)

theorem levelOscillation_le : levelOscillation s q f ρ M ≤ 2 * √s :=
  ciSup_le fun _ => abs_levelPath_sub_le q M _ _

end Basic

theorem measurable_levelOscillation (hf : Measurable f) (s : ℝ) (q : Measure E) (ρ : ℚ → ℚ) :
    Measurable (levelOscillation s q f ρ) := by
  have h (t : ℝ) : Measurable fun M : ProbabilityMeasure E => levelPath s q f M t :=
    (measurable_pi_apply t).comp (measurable_levelPath hf s q)
  exact Measurable.iSup fun r => ((h r).sub (h (ρ r))).norm

 
theorem stickLaw_level_tail (hs : 1 ≤ s) (q : Measure E) [IsProbabilityMeasure q]
    (hf : Measurable f) {K : ℕ} (hK : 0 < K) {ρ : ℚ → ℚ}
    (hρ : ∀ r : ℚ, blockIndex K (featureLevel q f (ρ r)) = blockIndex K (featureLevel q f r))
    {u : ℝ} (hu : 0 < u) :
    stickLaw s (zero_lt_one.trans_le hs) q {M | u < levelOscillation s q f ρ M} ≤
      ENNReal.ofReal (256 * (1536 / K + 3072 / s) / u ^ 4 + 144 / s ^ 2) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let A : Set (ℝ → ℝ) := {g | ∃ r : ℚ, u < |g r - g (ρ r)|}
  have hA : MeasurableSet A := by
    have h1 : A = ⋃ r : ℚ, {g : ℝ → ℝ | u < |g r - g (ρ r)|} := by
      ext g
      simp only [A, mem_ofPred_eq, mem_iUnion]
    rw [h1]
    refine MeasurableSet.iUnion fun r => measurableSet_lt measurable_const ?_
    have h2 : Measurable fun g : ℝ → ℝ => g r - g (ρ r) :=
      (measurable_pi_apply (r : ℝ)).sub (measurable_pi_apply (ρ r : ℝ))
    exact h2.norm
  have hZ : Measurable fun (D : ProbabilityMeasure I) (t : ℝ) =>
      scaledPath s D (featureLevel q f t) :=
    Measurable.of_eval fun t => measurable_scaledPath s _
  have h1 : stickLaw s hs0 q {M | levelPath s q f M ∈ A} =
      stickLaw s hs0 (volume : Measure I)
        {D | (fun t => scaledPath s D (featureLevel q f t)) ∈ A} := by
    have h2 := congrArg (fun ν : Measure (ℝ → ℝ) => ν A) (map_levelPath hs0 q hf)
    rw [Measure.map_apply (measurable_levelPath hf s q) hA, Measure.map_apply hZ hA] at h2
    exact h2
  have h3 : {M : ProbabilityMeasure E | u < levelOscillation s q f ρ M} ⊆
      {M | levelPath s q f M ∈ A} := fun M hM => exists_lt_of_lt_ciSup hM
  refine (measure_mono h3).trans (h1.le.trans ?_)
  have h4 := stickLaw_oscillation_tail hs (show 0 < u / 4 by positivity) hK
  have h5 : (1536 / (K : ℝ) + 3072 / s) / (u / 4) ^ 4 =
      256 * (1536 / K + 3072 / s) / u ^ 4 := by
    rw [div_pow]
    field_simp
    ring
  rw [h5] at h4
  refine (measure_mono ?_).trans h4
  rintro D ⟨r, hr⟩
  by_contra h6
  simp only [mem_ofPred_eq, not_exists, not_lt] at h6
  have h7 := h6 (featureLevel q f r)
  have h8 := h6 (featureLevel q f (ρ r))
  rw [hρ] at h8
  rw [abs_le] at h7 h8
  refine absurd hr (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [h7.1, h7.2, h8.1, h8.2]

 
theorem integral_sq_levelOscillation_le (hs : 1 ≤ s) (q : Measure E) [IsProbabilityMeasure q]
    (hf : Measurable f) {K : ℕ} (hK : 0 < K) {ρ : ℚ → ℚ}
    (hρ : ∀ r : ℚ, blockIndex K (featureLevel q f (ρ r)) = blockIndex K (featureLevel q f r)) :
    ∫ M, levelOscillation s q f ρ M ^ 2 ∂stickLaw s (zero_lt_one.trans_le hs) q ≤
      2400 * √(1 / K + 1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := integral_sq_le_of_tail (μ := stickLaw s hs0 q)
    (measurable_levelOscillation hf s q ρ).aemeasurable (levelOscillation_nonneg q ρ)
    (levelOscillation_le q ρ) (B := 256 * (1536 / K + 3072 / s)) (by positivity)
    (p := 144 / s ^ 2) (by positivity) fun u hu => stickLaw_level_tail hs q hf hK hρ hu
  refine h1.trans ?_
  have h2 : (2 * √s) ^ 2 * (144 / s ^ 2) = 576 * (1 / s) := by
    rw [mul_pow, Real.sq_sqrt hs0.le]
    field_simp
    ring
  have h3 : 1 / s ≤ √(1 / K + 1 / s) := by
    have h4 : 1 / s ≤ 1 := by
      rw [div_le_one hs0]
      exact hs
    refine Real.le_sqrt_of_sq_le ?_
    have h5 : (1 / s) ^ 2 ≤ 1 / s := by
      have h6 : 0 ≤ 1 / s := by positivity
      nlinarith
    have h6 : 0 ≤ 1 / (K : ℝ) := by positivity
    linarith
  have h4 : √(256 * (1536 / K + 3072 / s)) ≤ 912 * √(1 / K + 1 / s) := by
    rw [show (912 : ℝ) = √(912 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have h5 : 0 ≤ 1 / (K : ℝ) := by positivity
    have h6 : 0 ≤ 1 / s := by positivity
    rw [div_eq_mul_one_div 1536 (K : ℝ), div_eq_mul_one_div 3072 s]
    nlinarith
  rw [h2]
  linarith

end CovarianceLoss.UniformLoss
