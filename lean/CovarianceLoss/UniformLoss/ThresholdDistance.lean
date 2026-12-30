import CovarianceLoss.DistributionLimit.LevelPath













namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.DistributionLimit

open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] {f : E → ℝ}

 
noncomputable def thresholdDist (f : E → ℝ) (P Q : Measure E) : ℝ :=
  ⨆ t : ℝ, |P.real {x | f x ≤ t} - Q.real {x | f x ≤ t}|

section Basic

variable (f) (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem abs_real_sub_real_le_one (A : Set E) : |P.real A - Q.real A| ≤ 1 := by
  have h1 : P.real A ≤ 1 := measureReal_le_one
  have h2 : Q.real A ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real A := measureReal_nonneg
  have h4 : 0 ≤ Q.real A := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

theorem le_thresholdDist (t : ℝ) :
    |P.real {x | f x ≤ t} - Q.real {x | f x ≤ t}| ≤ thresholdDist f P Q :=
  le_ciSup (f := fun t : ℝ => |P.real {x | f x ≤ t} - Q.real {x | f x ≤ t}|)
    ⟨1, by rintro _ ⟨r, rfl⟩; exact abs_real_sub_real_le_one P Q _⟩ t

theorem thresholdDist_nonneg : 0 ≤ thresholdDist f P Q :=
  (abs_nonneg _).trans (le_thresholdDist f P Q 0)

theorem thresholdDist_le_one : thresholdDist f P Q ≤ 1 :=
  ciSup_le fun _ => abs_real_sub_real_le_one P Q _

theorem thresholdDist_triangle (Q' : Measure E) [IsProbabilityMeasure Q'] :
    thresholdDist f P Q ≤ thresholdDist f P Q' + thresholdDist f Q' Q :=
  ciSup_le fun t => (abs_sub_le _ (Q'.real {x | f x ≤ t}) _).trans
    (add_le_add (le_thresholdDist f P Q' t) (le_thresholdDist f Q' Q t))

end Basic

theorem thresholdDist_comm (f : E → ℝ) (P Q : Measure E) :
    thresholdDist f P Q = thresholdDist f Q P := by
  simp only [thresholdDist, abs_sub_comm]

 
theorem thresholdDist_le_of_rat (hf : Measurable f) (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {c : ℝ}
    (h : ∀ r : ℚ, |P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}| ≤ c) : thresholdDist f P Q ≤ c := by
  refine ciSup_le fun t => ?_
  have h1 : Tendsto (fun u : ℝ => |P.real {x | f x ≤ u} - Q.real {x | f x ≤ u}|) (𝓝[>] t)
      (𝓝 |P.real {x | f x ≤ t} - Q.real {x | f x ≤ t}|) :=
    ((tendsto_real_le_nhdsGT hf P t).sub (tendsto_real_le_nhdsGT hf Q t)).abs
  by_contra h2
  rw [not_le] at h2
  obtain ⟨u, hu, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t)).1 (h1.eventually_const_lt h2)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (mem_Ioi.1 hu)
  exact absurd (h r) (not_le.2 (h3 ⟨hr1, hr2⟩))

 
theorem thresholdDist_eq_iSup_rat (hf : Measurable f) (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    thresholdDist f P Q = ⨆ r : ℚ, |P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}| := by
  refine le_antisymm (thresholdDist_le_of_rat hf P Q fun r => ?_)
    (ciSup_le fun r => le_thresholdDist f P Q r)
  exact le_ciSup (f := fun r : ℚ => |P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}|)
    ⟨1, by rintro _ ⟨r, rfl⟩; exact abs_real_sub_real_le_one P Q _⟩ r

 
theorem measurable_thresholdDist {Ω : Type*} [MeasurableSpace Ω] (hf : Measurable f)
    (κ η : Kernel Ω E) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable fun ω => thresholdDist f (κ ω) (η ω) := by
  simp only [thresholdDist_eq_iSup_rat hf]
  refine Measurable.iSup fun r => ?_
  have hA : MeasurableSet {x | f x ≤ (r : ℝ)} := measurableSet_le hf measurable_const
  exact ((κ.measurable_coe hA).ennreal_toReal.sub (η.measurable_coe hA).ennreal_toReal).norm

 
theorem ofReal_mul_sq_thresholdDist_le (hf : Measurable f) (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (c * thresholdDist f P Q ^ 2) ≤
      ⨆ r : ℚ, ENNReal.ofReal (c * (P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}) ^ 2) := by
  set S := ⨆ r : ℚ, ENNReal.ofReal (c * (P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}) ^ 2) with hS
  rcases eq_or_ne S ∞ with h | h
  · rw [h]
    exact le_top
  rcases hc.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  have h1 (r : ℚ) : |P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}| ≤ √(S.toReal / c) := by
    have h2 : c * (P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}) ^ 2 ≤ S.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal h).1 (le_iSup (fun r : ℚ =>
        ENNReal.ofReal (c * (P.real {x | f x ≤ r} - Q.real {x | f x ≤ r}) ^ 2)) r)
    refine Real.abs_le_sqrt ?_
    rwa [le_div_iff₀ h0, mul_comm]
  have h3 := pow_le_pow_left₀ (thresholdDist_nonneg f P Q) (thresholdDist_le_of_rat hf P Q h1) 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ h0, mul_comm] at h3
  exact ENNReal.ofReal_le_of_le_toReal h3

end CovarianceLoss.UniformLoss
