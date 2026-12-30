import CovarianceLoss.GaussianInterval.QuantileSpace









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

theorem lawQuantile_map_const_add (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (ν.map fun x => c + x) p = c + lawQuantile ν p := by
  refine eq_of_forall_ge_iff fun x => ?_
  have hset : (fun x => c + x) ⁻¹' Iic x = Iic (x - c) := by
    ext y
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [lawQuantile_le_iff _ hp.1 hp.2, map_measureReal_apply (measurable_const_add c)
    measurableSet_Iic, hset, ← lawQuantile_le_iff ν hp.1 hp.2]
  constructor <;> intro h <;> linarith

theorem lawQuantile_map_const_mul (ν : Measure ℝ) [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (ν.map fun x => a * x) p = a * lawQuantile ν p := by
  refine eq_of_forall_ge_iff fun x => ?_
  have hset : (fun x => a * x) ⁻¹' Iic x = Iic (x / a) := by
    ext y
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ ha, mul_comm]
  rw [lawQuantile_le_iff _ hp.1 hp.2, map_measureReal_apply (measurable_const_mul a)
    measurableSet_Iic, hset, ← lawQuantile_le_iff ν hp.1 hp.2, le_div_iff₀ ha, mul_comm]

private theorem half_levels {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 ∧ (1 - u) / 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩

theorem lawMidpoint_map_const_add (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawMidpoint (ν.map fun x => c + x) u = c + lawMidpoint ν u := by
  rw [lawMidpoint, lawMidpoint, lawQuantile_map_const_add ν c (half_levels hu).1,
    lawQuantile_map_const_add ν c (half_levels hu).2]
  ring

theorem lawHalfWidth_map_const_add (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawHalfWidth (ν.map fun x => c + x) u = lawHalfWidth ν u := by
  rw [lawHalfWidth, lawHalfWidth, lawQuantile_map_const_add ν c (half_levels hu).1,
    lawQuantile_map_const_add ν c (half_levels hu).2]
  ring

theorem halfWidthSq_map_const_add (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    halfWidthSq (ν.map fun x => c + x) = halfWidthSq ν := by
  rw [halfWidthSq, halfWidthSq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [lawHalfWidth_map_const_add ν c hu]

theorem halfWidthSq_gaussianReal : halfWidthSq (gaussianReal 0 1) = 1 := by
  rw [halfWidthSq, ← lintegral_sq_centralQuantile]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h1 := normalQuantile_stdCDF
  have hsym : normalQuantile ((1 - u) / 2) = -normalQuantile ((1 + u) / 2) := by
    have hx := stdCDF_normalQuantile (half_levels hu).1.1 (half_levels hu).1.2
    rw [← normalQuantile_stdCDF (-normalQuantile ((1 + u) / 2)), stdCDF_neg, hx]
    congr 1
    ring
  simp only [lawHalfWidth, lawQuantile_gaussianReal, hsym, centralQuantile]
  congr 2
  ring

 
theorem wassersteinTwo_map_const_add (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (c : ℝ) :
    wassersteinTwo (ν.map fun x => c + x) (ν'.map fun x => c + x) = wassersteinTwo ν ν' := by
  rw [wassersteinTwo, wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile,
    quadraticTransportSq_eq_lintegral_lawQuantile]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  simp only [lawQuantile_map_const_add ν c hp, lawQuantile_map_const_add ν' c hp,
    add_sub_add_left_eq_sub]

 
theorem wassersteinTwo_map_const_add_const_add (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c c' : ℝ) :
    wassersteinTwo (ν.map fun x => c + x) (ν.map fun x => c' + x) = ENNReal.ofReal |c - c'| := by
  rw [wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile]
  have h : ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile (ν.map fun x => c + x) p -
      lawQuantile (ν.map fun x => c' + x) p) ^ 2) =
      ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (|c - c'| ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    simp only [lawQuantile_map_const_add ν c hp, lawQuantile_map_const_add ν c' hp,
      add_sub_add_right_eq_sub, sq_abs]
  rw [h, setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

 
theorem wassersteinTwo_map_const_mul (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {a : ℝ} (ha : 0 < a) :
    wassersteinTwo (ν.map fun x => a * x) (ν'.map fun x => a * x) =
      ENNReal.ofReal a * wassersteinTwo ν ν' := by
  rw [wassersteinTwo, wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile,
    quadraticTransportSq_eq_lintegral_lawQuantile]
  have hm : Measurable fun p : ℝ =>
      ENNReal.ofReal ((lawQuantile ν p - lawQuantile ν' p) ^ 2) :=
    (((measurable_lawQuantile_right ν).sub
      (measurable_lawQuantile_right ν')).pow_const 2).ennreal_ofReal
  have h : ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile (ν.map fun x => a * x) p -
      lawQuantile (ν'.map fun x => a * x) p) ^ 2) =
      ENNReal.ofReal (a ^ 2) *
        ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile ν p - lawQuantile ν' p) ^ 2) := by
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    simp only [lawQuantile_map_const_mul ν ha hp, lawQuantile_map_const_mul ν' ha hp]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow ha.le,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

 
theorem tendsto_wassersteinTwo_left {ι : Type*} {l : Filter ι} {νs : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (νs i)] {ν γ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ] (h : Tendsto (fun i => wassersteinTwo (νs i) ν) l (𝓝 0)) :
    Tendsto (fun i => wassersteinTwo (νs i) γ) l (𝓝 (wassersteinTwo ν γ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun i => wassersteinTwo ν γ - wassersteinTwo (νs i) ν)
    (h := fun i => wassersteinTwo (νs i) ν + wassersteinTwo ν γ) ?_ ?_ (fun i => ?_)
    fun i => wassersteinTwo_triangle _ _ _
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inr (by simp))
  · simpa using h.add tendsto_const_nhds
  · rw [tsub_le_iff_right, add_comm, wassersteinTwo_comm (νs i) ν]
    exact wassersteinTwo_triangle _ _ _

 
theorem second_moment_rpow_le (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν') ^ (1 / 2 : ℝ) + wassersteinTwo ν ν' := by
  have hsq : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := by fun_prop
  rw [← lintegral_comp_lawQuantile ν hsq, ← lintegral_comp_lawQuantile ν' hsq,
    ← eLpNorm_two_eq (measurable_lawQuantile_right ν),
    ← eLpNorm_two_eq (measurable_lawQuantile_right ν'), wassersteinTwo_eq_eLpNorm]
  have h := eLpNorm_add_le (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun p => lawQuantile ν' p) (g := fun p => lawQuantile ν p - lawQuantile ν' p)
    (by norm_num)
  refine (le_of_eq ?_).trans h
  congr 1
  funext p
  simp

 
theorem ofReal_abs_mean_sub_le {ν ν' : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : Integrable (fun x => x) ν) (h' : Integrable (fun x => x) ν') :
    ENNReal.ofReal |∫ x, x ∂ν - ∫ x, x ∂ν'| ≤ wassersteinTwo ν ν' := by
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor
    simp
  have hI : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ], Integrable (fun x => x) ρ →
      Integrable (fun p => lawQuantile ρ p) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro ρ _ hρ
    have h1 : Integrable (fun x : ℝ => x) ((volume.restrict (Ioo (0 : ℝ) 1)).map
        fun p => lawQuantile ρ p) := by
      rw [map_lawQuantile ρ]
      exact hρ
    exact h1.comp_measurable (measurable_lawQuantile_right ρ)
  have hE : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      ∫ x, x ∂ρ = ∫ p in Ioo (0 : ℝ) 1, lawQuantile ρ p := by
    intro ρ _
    conv_lhs => rw [← map_lawQuantile ρ]
    exact integral_map (measurable_lawQuantile_right ρ).aemeasurable
      measurable_id.aestronglyMeasurable
  have hd : AEStronglyMeasurable (fun p => lawQuantile ν p - lawQuantile ν' p)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((measurable_lawQuantile_right ν).sub (measurable_lawQuantile_right ν')).aestronglyMeasurable
  rw [hE ν, hE ν', ← integral_sub (hI h) (hI h'), wassersteinTwo_eq_eLpNorm,
    ← Real.eNorm_eq_ofReal_abs]
  calc ‖∫ p in Ioo (0 : ℝ) 1, (lawQuantile ν p - lawQuantile ν' p)‖ₑ
      ≤ ∫⁻ p in Ioo (0 : ℝ) 1, ‖lawQuantile ν p - lawQuantile ν' p‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun p => lawQuantile ν p - lawQuantile ν' p) 1
          (volume.restrict (Ioo (0 : ℝ) 1)) := (eLpNorm_one_eq_lintegral_eNorm hd).symm
    _ ≤ eLpNorm (fun p => lawQuantile ν p - lawQuantile ν' p) 2
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

end CovarianceLoss.GaussianInterval
