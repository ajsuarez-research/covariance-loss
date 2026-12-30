import CovarianceLoss.GaussianInterval.MixtureQuantile
import CovarianceLoss.SpectralCollapse.EventLimsup
import Mathlib.MeasureTheory.Integral.Layercake
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

section Density

 
noncomputable def scaleRatio (w u s : ℝ) : ℝ := √(w / u) * Real.exp (-(s * (1 / u - 1 / w)))

theorem scaleRatio_nonneg (w u s : ℝ) : 0 ≤ scaleRatio w u s :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem measurable_scaleRatio (w : ℝ) : Measurable fun p : ℝ × ℝ => scaleRatio w p.1 p.2 := by
  unfold scaleRatio
  fun_prop

 
noncomputable def mixtureRatio (β : Measure ℝ) (w s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (scaleRatio w u s) ∂β

theorem measurable_mixtureRatio_sq (β : Measure ℝ) [SFinite β] (w : ℝ) :
    Measurable fun t : ℝ => mixtureRatio β w (t ^ 2 / 2) := by
  have h : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (scaleRatio w p.2 (p.1 ^ 2 / 2)) :=
    ((measurable_scaleRatio w).comp (measurable_snd.prodMk (by fun_prop))).ennreal_ofReal
  exact h.lintegral_prod_right'

theorem gaussianPDF_eq_mul_scaleRatio {w u : ℝ≥0} (hw : 0 < w) (hu : 0 < u) (t : ℝ) :
    gaussianPDF 0 u t = gaussianPDF 0 w t * ENNReal.ofReal (scaleRatio w u (t ^ 2 / 2)) := by
  have hw' : (0 : ℝ) < w := hw
  have hu' : (0 : ℝ) < u := hu
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, scaleRatio, sub_zero]
  have h1 : (√(2 * π * u))⁻¹ = (√(2 * π * w))⁻¹ * √(w / u) := by
    rw [Real.sqrt_mul (by positivity) (u : ℝ), Real.sqrt_mul (by positivity) (w : ℝ),
      Real.sqrt_div hw'.le]
    have h2 := Real.sqrt_pos.2 hw'
    have h3 := Real.sqrt_pos.2 hu'
    have h4 : 0 < √(2 * π) := by positivity
    field_simp
  have h2 : Real.exp (-t ^ 2 / (2 * u)) =
      Real.exp (-t ^ 2 / (2 * w)) * Real.exp (-(t ^ 2 / 2 * (1 / u - 1 / w))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h1, h2]
  ring

variable {β : Measure ℝ}

theorem gaussianReal_sqrt_mul_mem {w : ℝ≥0} (hw : 0 < w) {u : ℝ} (hu : 0 < u) {S : Set ℝ}
    (hS : MeasurableSet S) : gaussianReal 0 1 {y | √u * y ∈ S} =
      ∫⁻ t in S, gaussianPDF 0 w t * ENNReal.ofReal (scaleRatio w u (t ^ 2 / 2)) := by
  have h0 : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.le
  have h1 : gaussianReal 0 1 {y | √u * y ∈ S} = gaussianReal 0 u.toNNReal S := by
    rw [← map_sqrt_mul_gaussianReal u.toNNReal, Measure.map_apply (by fun_prop) hS, h0]
    rfl
  rw [h1, gaussianReal_apply 0 (Real.toNNReal_pos.2 hu).ne']
  refine lintegral_congr fun t => ?_
  rw [gaussianPDF_eq_mul_scaleRatio hw (Real.toNNReal_pos.2 hu), h0]

theorem setLIntegral_mixtureRatio (β : Measure ℝ) [SFinite β] {w : ℝ≥0} (hw : 0 < w) {S : Set ℝ}
    (hS : MeasurableSet S) : ∫⁻ t in S, mixtureRatio β w (t ^ 2 / 2) ∂(gaussianReal 0 w) =
      ∫⁻ t in S, gaussianPDF 0 w t * mixtureRatio β w (t ^ 2 / 2) := by
  rw [gaussianReal_of_var_ne_zero 0 hw.ne', setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_gaussianPDF _ _) (measurable_mixtureRatio_sq β w) hS]
  rfl

theorem gaussianPDF_mul_mixtureRatio (β : Measure ℝ) (w : ℝ≥0) (t : ℝ) :
    gaussianPDF 0 w t * mixtureRatio β w (t ^ 2 / 2) =
      ∫⁻ u, gaussianPDF 0 w t * ENNReal.ofReal (scaleRatio w u (t ^ 2 / 2)) ∂β := by
  have h : Measurable fun u : ℝ => ENNReal.ofReal (scaleRatio w u (t ^ 2 / 2)) :=
    ((measurable_scaleRatio w).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  exact (lintegral_const_mul _ h).symm

 
theorem rootMixture_eq_withDensity [SFinite β] (hβ : ∀ᵐ u ∂β, 0 < u) {w : ℝ≥0} (hw : 0 < w) :
    rootMixture β (gaussianReal 0 1) =
      (gaussianReal 0 w).withDensity fun t => mixtureRatio β w (t ^ 2 / 2) := by
  have h0 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (scaleRatio w p.1 (p.2 ^ 2 / 2)) :=
    ((measurable_scaleRatio w).comp (measurable_fst.prodMk (by fun_prop))).ennreal_ofReal
  have hm : Measurable fun p : ℝ × ℝ =>
      gaussianPDF 0 w p.2 * ENNReal.ofReal (scaleRatio w p.1 (p.2 ^ 2 / 2)) :=
    ((measurable_gaussianPDF 0 w).comp measurable_snd).mul h0
  ext S hS
  rw [rootMixture_apply β _ hS, withDensity_apply _ hS, setLIntegral_mixtureRatio β hw hS,
    lintegral_congr_ae (hβ.mono fun u hu => gaussianReal_sqrt_mul_mem hw hu hS),
    lintegral_congr fun t => gaussianPDF_mul_mixtureRatio β w t]
  exact lintegral_lintegral_swap hm.aemeasurable

theorem rootMixture_gaussianReal_apply [SFinite β] (hβ : ∀ᵐ u ∂β, 0 < u) {w : ℝ≥0} (hw : 0 < w)
    {S : Set ℝ} (hS : MeasurableSet S) : rootMixture β (gaussianReal 0 1) S =
      ∫⁻ t in S, mixtureRatio β w (t ^ 2 / 2) ∂(gaussianReal 0 w) := by
  rw [rootMixture_eq_withDensity hβ hw, withDensity_apply _ hS]



theorem mixtureRatio_lt_one (hβ : ∀ᵐ u ∂β, 0 < u) {w : ℝ} (hw : 0 < w)
    (hne : ¬ ∀ᵐ u ∂β, u = w) {r s t : ℝ} (hrs : r < s) (hst : s < t)
    (hr : mixtureRatio β w r ≤ 1) (ht : mixtureRatio β w t ≤ 1) : mixtureRatio β w s < 1 := by
  obtain ⟨θ, hθ0, hθ1, hs⟩ : ∃ θ : ℝ, 0 < θ ∧ 0 < 1 - θ ∧ s = (1 - θ) * r + θ * t := by
    have h0 : 0 < t - r := by linarith
    refine ⟨(s - r) / (t - r), div_pos (by linarith) h0, ?_, ?_⟩
    · rw [sub_pos, div_lt_one h0]
      linarith
    · field_simp
      ring
  have hexp (u : ℝ) : -(s * (1 / u - 1 / w)) =
      (1 - θ) • (-(r * (1 / u - 1 / w))) + θ • (-(t * (1 / u - 1 / w))) := by
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hle {u : ℝ} : scaleRatio w u s ≤ (1 - θ) * scaleRatio w u r + θ * scaleRatio w u t := by
    have h1 := mul_le_mul_of_nonneg_left (convexOn_exp.2 (mem_univ (-(r * (1 / u - 1 / w))))
      (mem_univ (-(t * (1 / u - 1 / w)))) hθ1.le hθ0.le (by ring)) (Real.sqrt_nonneg (w / u))
    rw [← hexp u, smul_eq_mul, smul_eq_mul] at h1
    unfold scaleRatio
    linarith
  have hlt {u : ℝ} (hu : 0 < u) (huw : u ≠ w) :
      scaleRatio w u s < (1 - θ) * scaleRatio w u r + θ * scaleRatio w u t := by
    have h2 : -(r * (1 / u - 1 / w)) ≠ -(t * (1 / u - 1 / w)) := by
      intro h3
      have h4 : (t - r) * (1 / u - 1 / w) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith
      · rw [sub_eq_zero, one_div, one_div, inv_inj] at h5
        exact huw h5
    have h1 := mul_lt_mul_of_pos_left (strictConvexOn_exp.2 (mem_univ _) (mem_univ _) h2 hθ1 hθ0
      (by ring)) (Real.sqrt_pos.2 (div_pos hw hu))
    rw [← hexp u, smul_eq_mul, smul_eq_mul] at h1
    unfold scaleRatio
    linarith
  have hm (x : ℝ) : Measurable fun u => ENNReal.ofReal (scaleRatio w u x) :=
    ((measurable_scaleRatio w).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hsum (u : ℝ) : ENNReal.ofReal ((1 - θ) * scaleRatio w u r + θ * scaleRatio w u t) =
      ENNReal.ofReal (1 - θ) * ENNReal.ofReal (scaleRatio w u r) +
        ENNReal.ofReal θ * ENNReal.ofReal (scaleRatio w u t) := by
    rw [ENNReal.ofReal_add (mul_nonneg hθ1.le (scaleRatio_nonneg _ _ _))
      (mul_nonneg hθ0.le (scaleRatio_nonneg _ _ _)), ENNReal.ofReal_mul hθ1.le,
      ENNReal.ofReal_mul hθ0.le]
  have hbound : ∫⁻ u, (ENNReal.ofReal (1 - θ) * ENNReal.ofReal (scaleRatio w u r) +
      ENNReal.ofReal θ * ENNReal.ofReal (scaleRatio w u t)) ∂β ≤ 1 := by
    rw [lintegral_add_left ((hm r).const_mul _), lintegral_const_mul _ (hm r),
      lintegral_const_mul _ (hm t)]
    refine (add_le_add (mul_le_mul_right hr _) (mul_le_mul_right ht _)).trans_eq ?_
    rw [mul_one, mul_one, ← ENNReal.ofReal_add hθ1.le hθ0.le, sub_add_cancel, ENNReal.ofReal_one]
  have hae : (fun u => ENNReal.ofReal (scaleRatio w u s)) ≤ᵐ[β] fun u =>
      ENNReal.ofReal (1 - θ) * ENNReal.ofReal (scaleRatio w u r) +
        ENNReal.ofReal θ * ENNReal.ofReal (scaleRatio w u t) :=
    ae_of_all _ fun u => (ENNReal.ofReal_le_ofReal hle).trans_eq (hsum u)
  refine (lintegral_strict_mono_of_ae_le_of_frequently_ae_lt
    (((hm r).const_mul _).add ((hm t).const_mul _)).aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae hae).trans hbound)) hae
        ?_).trans_le hbound
  refine ((not_eventually.1 hne).and_eventually hβ).mono fun u hu => ne_of_lt ?_
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (scaleRatio_nonneg _ _ _)).2
    (hlt hu.2 hu.1)).trans_eq (hsum u)

end Density

section Crossing

variable {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, 0 < u) {w : ℝ≥0} (hw : 0 < w)

include hβ hw

theorem exists_mixtureRatio_le_one {J : Set ℝ} (hJ : MeasurableSet J) (hvol : volume J ≠ 0)
    (h : (rootMixture β (gaussianReal 0 1)).real J ≤ (gaussianReal 0 w).real J) :
    ∃ t ∈ J, mixtureRatio β w (t ^ 2 / 2) ≤ 1 := by
  by_contra! hcon
  have h1 : gaussianReal 0 w J ≠ 0 := fun h2 =>
    hvol (gaussianReal_absolutelyContinuous' 0 hw.ne' h2)
  have h2 := setLIntegral_strict_mono (f := fun _ => 1) hJ h1 (measurable_mixtureRatio_sq β w)
    (by rw [setLIntegral_one]; exact measure_ne_top _ _) (ae_of_all _ hcon)
  rw [← rootMixture_gaussianReal_apply hβ hw hJ, setLIntegral_one] at h2
  exact absurd ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
    (not_le.2 h2)

theorem exists_one_le_mixtureRatio {J : Set ℝ} (hJ : MeasurableSet J) (hvol : volume J ≠ 0)
    (h : (gaussianReal 0 w).real J ≤ (rootMixture β (gaussianReal 0 1)).real J) :
    ∃ t ∈ J, 1 ≤ mixtureRatio β w (t ^ 2 / 2) := by
  by_contra! hcon
  have h1 : gaussianReal 0 w J ≠ 0 := fun h2 =>
    hvol (gaussianReal_absolutelyContinuous' 0 hw.ne' h2)
  have h2 := setLIntegral_strict_mono (g := fun _ => 1) hJ h1 measurable_const
    (by
      rw [← rootMixture_gaussianReal_apply hβ hw hJ]
      exact measure_ne_top _ _) (ae_of_all _ hcon)
  rw [← rootMixture_gaussianReal_apply hβ hw hJ, setLIntegral_one] at h2
  exact absurd ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
    (not_le.2 h2)

variable (hne : ¬ ∀ᵐ u ∂β, u = (w : ℝ))

include hne

 
theorem rootMixture_real_Iic_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : (rootMixture β (gaussianReal 0 1)).real (Iic x) ≤ (gaussianReal 0 w).real (Iic x)) :
    (rootMixture β (gaussianReal 0 1)).real (Iic y) < (gaussianReal 0 w).real (Iic y) := by
  have hna1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hna2 := nullSingletonClass_gaussianReal (μ := 0) hw.ne'
  have hna := nullSingletonClass_rootMixture (gaussianReal 0 1) hβ
  have hhalf : (rootMixture β (gaussianReal 0 1)).real (Iic 0) =
      (gaussianReal 0 w).real (Iic 0) := by
    have h1 := real_Iic_neg (rootMixture_neg β 1) 0
    have h2 := real_Iic_neg (ν := gaussianReal 0 w)
      (by rw [gaussianReal_map_neg, neg_zero]) 0
    rw [neg_zero] at h1 h2
    linarith
  have hsplit (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hpq : p ≤ q) :
      μ.real (Iic q) = μ.real (Iic p) + μ.real (Ioc p q) := by
    have hd : Disjoint (Iic p) (Ioc p q) := disjoint_left.2 fun z hz hz2 => hz2.1.not_ge hz
    rw [← Iic_union_Ioc_eq_Iic hpq, measureReal_union hd measurableSet_Ioc]
  have hcompl (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
      μ.real (Ioi p) = 1 - μ.real (Iic p) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hvol {p q : ℝ} (hpq : p < q) : volume (Ioc p q) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hpq)).ne'
  have hs1 := hsplit (rootMixture β (gaussianReal 0 1)) hx.le
  have hs2 := hsplit (gaussianReal 0 w) hx.le
  have hs3 := hsplit (rootMixture β (gaussianReal 0 1)) hxy.le
  have hs4 := hsplit (gaussianReal 0 w) hxy.le
  by_contra! hy
  obtain ⟨t₁, ht₁, h1⟩ := exists_mixtureRatio_le_one hβ hw measurableSet_Ioc (hvol hx)
    (by linarith)
  obtain ⟨t₂, ht₂, h2⟩ := exists_one_le_mixtureRatio hβ hw measurableSet_Ioc (hvol hxy)
    (by linarith)
  obtain ⟨t₃, ht₃, h3⟩ := exists_mixtureRatio_le_one hβ hw (measurableSet_Ioi (a := y))
    (by
      rw [Real.volume_Ioi]
      exact ENNReal.top_ne_zero)
    (by
      rw [hcompl, hcompl]
      linarith)
  have h12 : t₁ < t₂ := ht₁.2.trans_lt ht₂.1
  have h23 : t₂ < t₃ := ht₂.2.trans_lt ht₃
  have h0 : 0 < t₁ := ht₁.1
  exact absurd h2 (not_le.2 (mixtureRatio_lt_one hβ hw hne (r := t₁ ^ 2 / 2) (t := t₃ ^ 2 / 2)
    (by nlinarith) (by nlinarith) h1 h3))

end Crossing

section Moments

 
theorem lintegral_sq_posPart_rootMixture {β : Measure ℝ} (hβ : ∀ᵐ u ∂β, 0 ≤ u) (γ : Measure ℝ)
    [IsProbabilityMeasure γ] : ∫⁻ x, ENNReal.ofReal (max x 0 ^ 2) ∂(rootMixture β γ) =
      (∫⁻ u, ENNReal.ofReal u ∂β) * ∫⁻ y, ENNReal.ofReal (max y 0 ^ 2) ∂γ := by
  rw [lintegral_rootMixture β γ (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr_ae (hβ.mono fun u hu => ?_)
  have h1 (y : ℝ) : ENNReal.ofReal (max (√u * y) 0 ^ 2) =
      ENNReal.ofReal u * ENNReal.ofReal (max y 0 ^ 2) := by
    rw [← ENNReal.ofReal_mul hu]
    congr 1
    have h2 : max (√u * y) 0 = √u * max y 0 := by
      rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg u), mul_zero]
    rw [h2, mul_pow, Real.sq_sqrt hu]
  simp only [h1]
  exact lintegral_const_mul _ (by fun_prop)

 
theorem lintegral_sq_posPart_eq (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (max x 0 ^ 2) ∂μ = ∫⁻ t in Ioi 0, μ (Ioi √t) := by
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun x => by positivity) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < √t := Real.sqrt_pos.2 ht
  congr 1
  ext x
  constructor
  · intro h
    have h1 : t < max x 0 ^ 2 := h
    have h2 := (Real.sqrt_lt_sqrt (le_of_lt ht) h1).trans_eq (Real.sqrt_sq (le_max_right x 0))
    exact (lt_max_iff.1 h2).resolve_right (not_lt.2 ht0.le)
  · intro h
    have h1 : √t < x := h
    change t < max x 0 ^ 2
    rw [max_eq_left (ht0.trans h1).le]
    exact Real.lt_sq_of_sqrt_lt h1



theorem not_forall_real_Iic_lt {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∫⁻ x, ENNReal.ofReal (max x 0 ^ 2) ∂μ = ∫⁻ x, ENNReal.ofReal (max x 0 ^ 2) ∂ν)
    (hfin : ∫⁻ x, ENNReal.ofReal (max x 0 ^ 2) ∂ν ≠ ∞) :
    ¬ ∀ x, 0 < x → μ.real (Iic x) < ν.real (Iic x) := by
  intro hlt
  rw [lintegral_sq_posPart_eq, lintegral_sq_posPart_eq] at h
  rw [lintegral_sq_posPart_eq] at hfin
  have hm : Measurable fun t : ℝ => μ (Ioi √t) :=
    Antitone.measurable fun s t hst => measure_mono (Ioi_subset_Ioi (Real.sqrt_le_sqrt hst))
  have h1 := setLIntegral_strict_mono (μ := volume) (s := Ioi (0 : ℝ)) (f := fun t => ν (Ioi √t))
    (g := fun t => μ (Ioi √t)) measurableSet_Ioi
    (by
      rw [Real.volume_Ioi]
      exact ENNReal.top_ne_zero) hm hfin (ae_of_all _ fun t ht => ?_)
  · exact h1.ne h.symm
  · have h2 := hlt √t (Real.sqrt_pos.2 ht)
    refine (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    change ν.real (Ioi √t) < μ.real (Ioi √t)
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
    linarith

end Moments

section Main

variable {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : ∀ᵐ u ∂β, 0 < u) {w : ℝ≥0} (hw : 0 < w)
  (hne : ¬ ∀ᵐ u ∂β, u = (w : ℝ)) (hmean : ∫⁻ u, ENNReal.ofReal u ∂β = w)

include hβ hw hne hmean



theorem exists_scale_crossing : ∃ x₀ : ℝ, 0 < x₀ ∧
    (rootMixture β (gaussianReal 0 1)).real (Iic x₀) = (gaussianReal 0 w).real (Iic x₀) ∧
    (∀ x, 0 < x → x < x₀ →
      (gaussianReal 0 w).real (Iic x) < (rootMixture β (gaussianReal 0 1)).real (Iic x)) ∧
    ∀ x, x₀ < x →
      (rootMixture β (gaussianReal 0 1)).real (Iic x) < (gaussianReal 0 w).real (Iic x) := by
  have hna1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hna2 := nullSingletonClass_gaussianReal (μ := 0) hw.ne'
  have hna := nullSingletonClass_rootMixture (gaussianReal 0 1) hβ
  have hN : gaussianReal 0 w = rootMixture (Measure.dirac (w : ℝ)) (gaussianReal 0 1) := by
    rw [← map_sqrt_mul_gaussianReal w, rootMixture, Measure.dirac_prod,
      Measure.map_map measurable_sqrt_mul (by fun_prop)]
    rfl
  have hc : ∫⁻ y, ENNReal.ofReal (max y 0 ^ 2) ∂(gaussianReal 0 1) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 1)) ?_
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
    · have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)).1 h1.2 |>.ne
    · rcases le_total 0 y with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_pow two_ne_zero]
        positivity
  have hm1 := lintegral_sq_posPart_rootMixture (hβ.mono fun u hu => hu.le) (gaussianReal 0 1)
  have hm2 := lintegral_sq_posPart_rootMixture (β := Measure.dirac (w : ℝ))
    ((ae_dirac_iff measurableSet_Ici).2 w.coe_nonneg) (gaussianReal 0 1)
  rw [← hN, lintegral_dirac' _ (by fun_prop), ENNReal.ofReal_coe_nnreal] at hm2
  rw [hmean] at hm1
  have hfin : (w : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (max y 0 ^ 2) ∂(gaussianReal 0 1) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hc
  have h1 := not_forall_real_Iic_lt (hm1.trans hm2.symm) (hm2 ▸ hfin)
  have h2 := not_forall_real_Iic_lt (hm2.trans hm1.symm) (hm1 ▸ hfin)
  push Not at h1 h2
  obtain ⟨x, hx0, hx⟩ := h1
  obtain ⟨y, hy0, hy⟩ := h2
  have hxy : x ≤ y := by
    by_contra h
    exact absurd (rootMixture_real_Iic_lt hβ hw hne hy0 (not_le.1 h) hy) (not_lt.2 hx)
  have hcont : Continuous fun z => (gaussianReal 0 w).real (Iic z) -
      (rootMixture β (gaussianReal 0 1)).real (Iic z) := by
    have h3 := SpectralCollapse.continuous_cdf_of_nullSingletonClass (gaussianReal 0 w)
    have h4 := SpectralCollapse.continuous_cdf_of_nullSingletonClass
      (rootMixture β (gaussianReal 0 1))
    refine (h3.sub h4).congr fun z => ?_
    rw [Pi.sub_apply, cdf_eq_real, cdf_eq_real]
  obtain ⟨x₀, hx₀, h0⟩ := intermediate_value_Icc hxy hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.2 hx, sub_nonneg.2 hy⟩)
  have h0' : (rootMixture β (gaussianReal 0 1)).real (Iic x₀) = (gaussianReal 0 w).real (Iic x₀) :=
    (sub_eq_zero.1 h0).symm
  have hpos : 0 < x₀ := hx0.trans_le hx₀.1
  refine ⟨x₀, hpos, h0', fun z hz hzx => ?_, fun z hz =>
    rootMixture_real_Iic_lt hβ hw hne hpos hz h0'.le⟩
  by_contra! h
  exact (rootMixture_real_Iic_lt hβ hw hne hz hzx h).ne h0'

end Main

end CovarianceLoss.GaussianInterval
