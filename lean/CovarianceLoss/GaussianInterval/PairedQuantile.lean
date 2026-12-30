import CovarianceLoss.GaussianInterval.WidthLimit

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Pairing

theorem wassersteinTwo_sq (ν ν' : Measure ℝ) :
    wassersteinTwo ν ν' ^ 2 = quadraticTransportSq ν ν' :=
  wassersteinTwo_sq_eq_quadraticTransportSq ν ν'

 
theorem wassersteinTwo_sq_eq_paired (ν ν' : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    wassersteinTwo ν ν' ^ 2 = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
      ((lawMidpoint ν u - lawMidpoint ν' u) ^ 2 +
        (lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) := by
  have hG : Measurable fun p : ℝ => ENNReal.ofReal ((lawQuantile ν p - lawQuantile ν' p) ^ 2) :=
    (((measurable_lawQuantile_right ν).sub
      (measurable_lawQuantile_right ν')).pow_const 2).ennreal_ofReal
  have hm : Measurable fun u : ℝ => ENNReal.ofReal
      ((lawMidpoint ν u - lawMidpoint ν' u) ^ 2 +
        (lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) :=
    ((((measurable_lawMidpoint_right ν).sub (measurable_lawMidpoint_right ν')).pow_const 2).add
      (((measurable_lawHalfWidth_right ν).sub
        (measurable_lawHalfWidth_right ν')).pow_const 2)).ennreal_ofReal
  have hpt : ∀ u : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal
      ((lawMidpoint ν u - lawMidpoint ν' u) ^ 2 +
        (lawHalfWidth ν u - lawHalfWidth ν' u) ^ 2) =
      ENNReal.ofReal ((lawQuantile ν ((1 + u) / 2) - lawQuantile ν' ((1 + u) / 2)) ^ 2) +
        ENNReal.ofReal ((lawQuantile ν ((1 - u) / 2) - lawQuantile ν' ((1 - u) / 2)) ^ 2) := by
    intro u
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      lawMidpoint, lawMidpoint, lawHalfWidth, lawHalfWidth]
    congr 1
    ring
  have h := lintegral_pairing hG
  simp only [← hpt] at h
  rw [lintegral_const_mul _ hm] at h
  rw [wassersteinTwo_sq, quadraticTransportSq_eq_lintegral_lawQuantile]
  exact ((ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h).symm

private theorem normalQuantile_lower {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    normalQuantile ((1 - u) / 2) = -normalQuantile ((1 + u) / 2) := by
  have hx := stdCDF_normalQuantile (p := (1 + u) / 2) (by linarith [hu.1]) (by linarith [hu.2])
  rw [← normalQuantile_stdCDF (-normalQuantile ((1 + u) / 2)), stdCDF_neg, hx]
  congr 1
  ring

theorem lawMidpoint_gaussianReal {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawMidpoint (gaussianReal 0 1) u = 0 := by
  rw [lawMidpoint, lawQuantile_gaussianReal, normalQuantile_lower hu]
  ring

theorem lawHalfWidth_gaussianReal {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawHalfWidth (gaussianReal 0 1) u = centralQuantile u := by
  rw [lawHalfWidth, lawQuantile_gaussianReal, normalQuantile_lower hu, centralQuantile]
  ring

end Pairing

section Law

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]



theorem toReal_wassersteinTwo_sq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (wassersteinTwo ρ (gaussianReal 0 1)).toReal ^ 2 = ∫ u in Ioo (0 : ℝ) 1,
      (lawMidpoint ρ u ^ 2 + (lawHalfWidth ρ u - centralQuantile u) ^ 2) := by
  have hm : Measurable fun u : ℝ =>
      lawMidpoint ρ u ^ 2 + (lawHalfWidth ρ u - centralQuantile u) ^ 2 :=
    ((measurable_lawMidpoint_right ρ).pow_const 2).add
      (((measurable_lawHalfWidth_right ρ).sub measurable_centralQuantile).pow_const 2)
  rw [← ENNReal.toReal_pow, wassersteinTwo_sq_eq_paired,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => by positivity)
      hm.aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [lawMidpoint_gaussianReal hu, lawHalfWidth_gaussianReal hu, sub_zero]

theorem integral_sq_centralQuantile : ∫ u in Ioo (0 : ℝ) 1, centralQuantile u ^ 2 = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _)
    (measurable_centralQuantile.pow_const 2).aestronglyMeasurable, lintegral_sq_centralQuantile,
    ENNReal.toReal_one]

theorem memLp_centralQuantile :
    MemLp centralQuantile 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine (memLp_two_iff_integrable_sq measurable_centralQuantile.aestronglyMeasurable).mpr
    ⟨(measurable_centralQuantile.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _),
    lintegral_sq_centralQuantile]
  exact ENNReal.one_lt_top

omit [IsProbabilityMeasure ρ] in
private theorem lintegral_sq_lt_top (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ρ < ∞ := by
  have h := h2.integrable_sq.2
  rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)] at h

theorem memLp_lawMidpoint (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    MemLp (fun u => lawMidpoint ρ u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hm := measurable_lawMidpoint_right ρ
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
  refine lt_of_le_of_lt ?_ (lintegral_sq_lt_top h2)
  rw [← lintegral_sq_lawMidpoint_add_sq_lawHalfWidth ρ]
  exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

theorem memLp_lawHalfWidth (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    MemLp (fun u => lawHalfWidth ρ u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hm := measurable_lawHalfWidth_right ρ
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
  refine lt_of_le_of_lt ?_ (lintegral_sq_lt_top h2)
  rw [← lintegral_sq_lawMidpoint_add_sq_lawHalfWidth ρ]
  exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

theorem toReal_halfWidthSq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (halfWidthSq ρ).toReal = ∫ u in Ioo (0 : ℝ) 1, lawHalfWidth ρ u ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _)
    ((measurable_lawHalfWidth_right ρ).pow_const 2).aestronglyMeasurable]
  rfl

 
theorem integral_sq_lawMidpoint_add (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∫ u in Ioo (0 : ℝ) 1, (lawMidpoint ρ u ^ 2 + lawHalfWidth ρ u ^ 2) = ∫ x, x ^ 2 ∂ρ := by
  have hm : Measurable fun u : ℝ => lawMidpoint ρ u ^ 2 + lawHalfWidth ρ u ^ 2 :=
    ((measurable_lawMidpoint_right ρ).pow_const 2).add
      ((measurable_lawHalfWidth_right ρ).pow_const 2)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => by positivity)
    hm.aestronglyMeasurable, lintegral_sq_lawMidpoint_add_sq_lawHalfWidth,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x : ℝ => sq_nonneg x)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) ρ)]

private theorem integral_sq_eq (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    ∫ x, x ^ 2 ∂ρ = (∫ x, x ∂ρ) ^ 2 + Var[fun x => x; ρ] := by
  rw [variance_eq_sub h2]
  simp only [Pi.pow_apply]
  ring

 
theorem paired_quantile_identity (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    (wassersteinTwo ρ (gaussianReal 0 1)).toReal ^ 2 =
      (∫ x, x ∂ρ) ^ 2 + Var[fun x => x; ρ] + 1 -
        2 * ∫ u in Ioo (0 : ℝ) 1, lawHalfWidth ρ u * centralQuantile u := by
  have hr := memLp_lawHalfWidth h2
  have hz := memLp_centralQuantile
  have hmr : Integrable (fun u => lawMidpoint ρ u ^ 2 + lawHalfWidth ρ u ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_lawMidpoint h2).integrable_sq.add hr.integrable_sq
  have hmrz : Integrable (fun u => lawMidpoint ρ u ^ 2 + lawHalfWidth ρ u ^ 2 +
      centralQuantile u ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := hmr.add hz.integrable_sq
  have hrz : Integrable (fun u => lawHalfWidth ρ u * centralQuantile u)
      (volume.restrict (Ioo (0 : ℝ) 1)) := hr.integrable_mul hz
  have hpt : ∀ u : ℝ, lawMidpoint ρ u ^ 2 + (lawHalfWidth ρ u - centralQuantile u) ^ 2 =
      (lawMidpoint ρ u ^ 2 + lawHalfWidth ρ u ^ 2) + centralQuantile u ^ 2 -
        2 * (lawHalfWidth ρ u * centralQuantile u) := fun u => by ring
  rw [toReal_wassersteinTwo_sq]
  simp only [hpt]
  rw [integral_sub hmrz (hrz.const_mul 2),
    integral_add hmr hz.integrable_sq, integral_const_mul, integral_sq_lawMidpoint_add,
    integral_sq_centralQuantile, integral_sq_eq h2]

 
theorem integral_lawHalfWidth_mul_le (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    ∫ u in Ioo (0 : ℝ) 1, lawHalfWidth ρ u * centralQuantile u ≤ √(halfWidthSq ρ).toReal := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioo (0 : ℝ) 1))
    Real.HolderConjugate.two_two
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => lawHalfWidth_nonneg ρ hu)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => (centralQuantile_pos hu).le)
    (by simpa using memLp_lawHalfWidth h2) (by simpa using memLp_centralQuantile)
  simp only [Real.rpow_two] at h
  rwa [integral_sq_centralQuantile, Real.one_rpow, mul_one, ← toReal_halfWidthSq,
    ← Real.sqrt_eq_rpow] at h



theorem variance_eq_halfWidthSq_add (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    Var[fun x => x; ρ] = (halfWidthSq ρ).toReal +
      ∫ u in Ioo (0 : ℝ) 1, (lawMidpoint ρ u - ∫ x, x ∂ρ) ^ 2 := by
  set d := ∫ x, x ∂ρ with hd
  have hp : IsProbabilityMeasure (ρ.map fun x => -d + x) := by infer_instance
  have h1 := integral_sq_lawMidpoint_add (ρ.map fun x => -d + x)
  have h3 : ∫ u in Ioo (0 : ℝ) 1, (lawMidpoint (ρ.map fun x => -d + x) u ^ 2 +
      lawHalfWidth (ρ.map fun x => -d + x) u ^ 2) =
      ∫ u in Ioo (0 : ℝ) 1, ((lawMidpoint ρ u - d) ^ 2 + lawHalfWidth ρ u ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [lawMidpoint_map_const_add ρ (-d) hu, lawHalfWidth_map_const_add ρ (-d) hu]
    ring
  have h4 : Integrable (fun u => (lawMidpoint ρ u - d) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((memLp_lawMidpoint h2).sub (memLp_const d)).integrable_sq
  rw [h3, integral_map (by fun_prop) (by fun_prop),
    integral_add h4 (memLp_lawHalfWidth h2).integrable_sq, ← toReal_halfWidthSq] at h1
  rw [variance_eq_integral (by fun_prop), ← hd, add_comm, h1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

theorem halfWidthSq_le_variance (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    (halfWidthSq ρ).toReal ≤ Var[fun x => x; ρ] := by
  rw [variance_eq_halfWidthSq_add h2]
  exact le_add_of_nonneg_right (integral_nonneg fun u => sq_nonneg _)

 
theorem paired_quantile_le (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    (∫ x, x ∂ρ) ^ 2 + (Var[fun x => x; ρ] - (halfWidthSq ρ).toReal) +
        (√(halfWidthSq ρ).toReal - 1) ^ 2 ≤
      (wassersteinTwo ρ (gaussianReal 0 1)).toReal ^ 2 := by
  have h1 := integral_lawHalfWidth_mul_le h2
  have h3 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := halfWidthSq ρ))
  rw [paired_quantile_identity h2]
  nlinarith

 
theorem sq_sqrt_variance_sub_one_eq (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    (√Var[fun x => x; ρ] - 1) ^ 2 + 2 * (√Var[fun x => x; ρ] - √(halfWidthSq ρ).toReal) =
      Var[fun x => x; ρ] - (halfWidthSq ρ).toReal + (√(halfWidthSq ρ).toReal - 1) ^ 2 := by
  have h1 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := halfWidthSq ρ))
  have h3 := Real.sq_sqrt (ENNReal.toReal_nonneg.trans (halfWidthSq_le_variance h2))
  linear_combination h3 - h1

 
theorem sq_mean_add_sq_sqrt_variance_le (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    (∫ x, x ∂ρ) ^ 2 + (√Var[fun x => x; ρ] - 1) ^ 2 ≤
      (wassersteinTwo ρ (gaussianReal 0 1)).toReal ^ 2 := by
  have h1 := paired_quantile_le h2
  have h3 := sq_sqrt_variance_sub_one_eq h2
  have h4 := Real.sqrt_le_sqrt (halfWidthSq_le_variance h2)
  linarith

 
noncomputable def shortfallRadius (ρ : Measure ℝ) : ℝ :=
  min 1 √((wassersteinTwo ρ (gaussianReal 0 1)).toReal ^ 2 - (∫ x, x ∂ρ) ^ 2)

theorem shortfallRadius_nonneg (ρ : Measure ℝ) : 0 ≤ shortfallRadius ρ :=
  le_min zero_le_one (Real.sqrt_nonneg _)

theorem shortfallRadius_le_one (ρ : Measure ℝ) : shortfallRadius ρ ≤ 1 := min_le_left _ _

theorem shortfallRadius_le (ρ : Measure ℝ) :
    shortfallRadius ρ ≤ (wassersteinTwo ρ (gaussianReal 0 1)).toReal := by
  refine (min_le_right _ _).trans ?_
  rw [Real.sqrt_le_left ENNReal.toReal_nonneg]
  exact sub_le_self _ (sq_nonneg _)

theorem two_mul_shortfallRadius_sub_sq_nonneg (ρ : Measure ℝ) :
    0 ≤ 2 * shortfallRadius ρ - shortfallRadius ρ ^ 2 := by
  nlinarith [shortfallRadius_nonneg ρ, shortfallRadius_le_one ρ]

 
theorem one_sub_variance_le (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    1 - Var[fun x => x; ρ] ≤ 2 * shortfallRadius ρ - shortfallRadius ρ ^ 2 := by
  have h1 := sq_mean_add_sq_sqrt_variance_le h2
  have hs : √Var[fun x => x; ρ] ^ 2 = Var[fun x => x; ρ] := Real.sq_sqrt (variance_nonneg _ _)
  have hs0 := Real.sqrt_nonneg Var[fun x => x; ρ]
  have h3 : 1 - √Var[fun x => x; ρ] ≤ shortfallRadius ρ := by
    refine le_min (by linarith) (Real.le_sqrt_of_sq_le ?_)
    nlinarith
  have h4 := shortfallRadius_le_one ρ
  nlinarith

theorem wassersteinTwo_gaussianReal_ne_top (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    wassersteinTwo ρ (gaussianReal 0 1) ≠ ∞ := by
  have h1 : Integrable (fun u => lawMidpoint ρ u ^ 2 +
      (lawHalfWidth ρ u - centralQuantile u) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_lawMidpoint h2).integrable_sq.add
      ((memLp_lawHalfWidth h2).sub memLp_centralQuantile).integrable_sq
  have h3 := h1.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => by positivity)] at h3
  have h4 : wassersteinTwo ρ (gaussianReal 0 1) ^ 2 < ∞ := by
    rw [wassersteinTwo_sq_eq_paired]
    refine lt_of_le_of_lt (le_of_eq ?_) h3
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [lawMidpoint_gaussianReal hu, lawHalfWidth_gaussianReal hu, sub_zero]
  exact fun h => absurd h4 (by simp [h])



theorem abs_moments_le (h2 : MemLp (fun x : ℝ => x) 2 ρ) :
    |∫ x, x ∂ρ| ≤ (wassersteinTwo ρ (gaussianReal 0 1)).toReal ∧
      ∫ u in Ioo (0 : ℝ) 1, (lawMidpoint ρ u - ∫ x, x ∂ρ) ^ 2 ≤
        (wassersteinTwo ρ (gaussianReal 0 1)).toReal ^ 2 ∧
      |Var[fun x => x; ρ] - 1| ≤ (wassersteinTwo ρ (gaussianReal 0 1)).toReal *
        (2 + (wassersteinTwo ρ (gaussianReal 0 1)).toReal) ∧
      |(halfWidthSq ρ).toReal - 1| ≤ (wassersteinTwo ρ (gaussianReal 0 1)).toReal *
        (2 + (wassersteinTwo ρ (gaussianReal 0 1)).toReal) := by
  set D := (wassersteinTwo ρ (gaussianReal 0 1)).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hroot : ∀ w : ℝ, 0 ≤ w → (√w - 1) ^ 2 ≤ D ^ 2 → |w - 1| ≤ D * (2 + D) := by
    intro w hw h
    have h3 := abs_le_of_sq_le_sq h hD0
    have h4 := Real.sq_sqrt hw
    have h5 := Real.sqrt_nonneg w
    rw [abs_le] at h3 ⊢
    constructor <;> nlinarith [h3.1, h3.2]
  have h1 := paired_quantile_le h2
  have h3 := halfWidthSq_le_variance h2
  have h4 := variance_eq_halfWidthSq_add h2
  have h5 := sq_mean_add_sq_sqrt_variance_le h2
  have h6 := sq_nonneg (∫ x, x ∂ρ)
  have h7 := sq_nonneg (√(halfWidthSq ρ).toReal - 1)
  have h8 := sq_nonneg (√Var[fun x => x; ρ] - 1)
  refine ⟨abs_le_of_sq_le_sq (by linarith) hD0, by linarith, ?_, ?_⟩
  · exact hroot _ (variance_nonneg _ _) (by linarith)
  · exact hroot _ ENNReal.toReal_nonneg (by linarith)

end Law

section Sharp

 
theorem wassersteinTwo_gaussianReal_mul {c : ℝ} (hc : 0 < c) :
    wassersteinTwo (gaussianReal 0 (c ^ 2).toNNReal) (gaussianReal 0 1) =
      ENNReal.ofReal |c - 1| := by
  have h1 : gaussianReal 0 (c ^ 2).toNNReal = (gaussianReal 0 1).map fun x => c * x := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg c)
  have hF : Measurable fun x : ℝ => ENNReal.ofReal ((c - 1) ^ 2) * ENNReal.ofReal (x ^ 2) := by
    fun_prop
  have h3 : wassersteinTwo (gaussianReal 0 (c ^ 2).toNNReal) (gaussianReal 0 1) ^ 2 =
      ENNReal.ofReal |c - 1| ^ 2 := by
    rw [wassersteinTwo_sq, quadraticTransportSq_eq_lintegral_lawQuantile, h1]
    calc ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile ((gaussianReal 0 1).map
            fun x => c * x) p - lawQuantile (gaussianReal 0 1) p) ^ 2)
        = ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((c - 1) ^ 2) *
            ENNReal.ofReal (lawQuantile (gaussianReal 0 1) p ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
          simp only [lawQuantile_map_const_mul (gaussianReal 0 1) hc hp]
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          ring
      _ = ENNReal.ofReal |c - 1| ^ 2 := by
          rw [lintegral_comp_lawQuantile (gaussianReal 0 1) hF, lintegral_const_mul _ (by fun_prop),
            lintegral_sq_gaussianReal, ENNReal.coe_one, mul_one,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h3




theorem shortfall_gaussianReal {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    shortfallRadius (gaussianReal 0 ((1 - ε) ^ 2).toNNReal) = ε ∧
      1 - Var[fun x => x; gaussianReal 0 ((1 - ε) ^ 2).toNNReal] = 2 * ε - ε ^ 2 := by
  constructor
  · rw [shortfallRadius, wassersteinTwo_gaussianReal_mul (by linarith [hε.2]),
      integral_id_gaussianReal, ENNReal.toReal_ofReal (abs_nonneg _), sub_sub_cancel_left, abs_neg,
      abs_of_pos hε.1, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hε.1.le,
      min_eq_right hε.2.le]
  · rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    ring

end Sharp

end CovarianceLoss.GaussianInterval
