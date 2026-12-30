import CovarianceLoss.GaussianInterval.Mass
import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
noncomputable def normalQuantile (p : ℝ) : ℝ :=
  StatLean.HypothesisTesting.quantile stdCDF p

theorem stdCDF_pos (x : ℝ) : 0 < stdCDF x :=
  (cdf_nonneg _ (x - 1)).trans_lt (strictMono_stdCDF (by linarith))

theorem stdCDF_lt_one (x : ℝ) : stdCDF x < 1 :=
  (strictMono_stdCDF (show x < x + 1 by linarith)).trans_le (cdf_le_one _ _)

theorem normalQuantile_stdCDF (x : ℝ) : normalQuantile (stdCDF x) = x := by
  have h : {y : ℝ | stdCDF x ≤ stdCDF y} = Ici x := by
    ext y
    exact strictMono_stdCDF.le_iff_le
  rw [normalQuantile, StatLean.HypothesisTesting.quantile, h, csInf_Ici]

private theorem exists_stdCDF_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ x, stdCDF x = p := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const hp0).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_lt hp1).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_stdCDF ⟨a, ha.le⟩ ⟨b, hb.le⟩

theorem stdCDF_normalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdCDF (normalQuantile p) = p := by
  obtain ⟨x, rfl⟩ := exists_stdCDF_eq hp0 hp1
  rw [normalQuantile_stdCDF]

theorem normalQuantile_le_iff {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    normalQuantile p ≤ c ↔ p ≤ stdCDF c := by
  rw [← strictMono_stdCDF.le_iff_le, stdCDF_normalQuantile hp0 hp1]

private theorem normalQuantile_of_notMem {p : ℝ} (hp : p ∉ Ioo (0 : ℝ) 1) : normalQuantile p = 0 := by
  rw [normalQuantile, StatLean.HypothesisTesting.quantile]
  rcases le_or_gt p 0 with h | h
  · have hu : {y : ℝ | p ≤ stdCDF y} = univ :=
      eq_univ_of_forall fun y => h.trans (stdCDF_pos y).le
    rw [hu, Real.sInf_univ]
  · have he : {y : ℝ | p ≤ stdCDF y} = ∅ :=
      eq_empty_of_forall_notMem fun y hy =>
        hp ⟨h, lt_of_le_of_lt hy (stdCDF_lt_one y)⟩
    rw [he, Real.sInf_empty]

theorem measurable_normalQuantile : Measurable normalQuantile := by
  refine measurable_of_Iic fun c => ?_
  have h : normalQuantile ⁻¹' Iic c
      = (Ioo 0 1 ∩ Iic (stdCDF c)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_p : ℝ | 0 ≤ c}) := by
    ext p
    by_cases hp : p ∈ Ioo (0 : ℝ) 1
    · constructor
      · exact fun h => Or.inl ⟨hp, (normalQuantile_le_iff hp.1 hp.2).1 h⟩
      · rintro (h | h)
        · exact (normalQuantile_le_iff hp.1 hp.2).2 h.2
        · exact absurd hp h.1
    · have h0 := normalQuantile_of_notMem hp
      constructor
      · intro h
        refine Or.inr ⟨hp, ?_⟩
        have h1 : normalQuantile p ≤ c := h
        rwa [h0] at h1
      · rintro (h | h)
        · exact absurd h.1 hp
        · have h1 : (0 : ℝ) ≤ c := h.2
          show normalQuantile p ≤ c
          rwa [h0]
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

 
noncomputable def centralQuantile (u : ℝ) : ℝ := normalQuantile ((1 + u) / 2)

theorem measurable_centralQuantile : Measurable centralQuantile :=
  measurable_normalQuantile.comp (by fun_prop)

 
theorem two_mul_stdCDF_centralQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    2 * stdCDF (centralQuantile u) - 1 = u := by
  rw [centralQuantile, stdCDF_normalQuantile (by linarith [hu.1]) (by linarith [hu.2])]
  ring

 
theorem centralQuantile_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < centralQuantile u := by
  rw [← strictMono_stdCDF.lt_iff_lt, stdCDF_zero]
  linarith [two_mul_stdCDF_centralQuantile hu, hu.1]

theorem centralQuantile_two_mul_stdCDF (x : ℝ) : centralQuantile (2 * stdCDF x - 1) = x := by
  rw [centralQuantile, show (1 + (2 * stdCDF x - 1)) / 2 = stdCDF x by ring,
    normalQuantile_stdCDF]

private theorem image_two_mul_stdCDF : (fun x => 2 * stdCDF x - 1) '' Ioi 0 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := strictMono_stdCDF (mem_Ioi.1 hx)
    rw [stdCDF_zero] at h1
    have h2 := stdCDF_lt_one x
    exact ⟨show (0 : ℝ) < 2 * stdCDF x - 1 by linarith,
      show 2 * stdCDF x - 1 < 1 by linarith⟩
  · intro hu
    exact ⟨centralQuantile u, centralQuantile_pos hu, two_mul_stdCDF_centralQuantile hu⟩

theorem integral_sq_mul_stdPDF : ∫ x, x ^ 2 * stdPDF x = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp),
    integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  rw [← NNReal.coe_one, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [stdPDF, smul_eq_mul]
  ring

theorem integrable_sq_mul_stdPDF : Integrable fun x => x ^ 2 * stdPDF x := by
  by_contra h
  have h1 := integral_sq_mul_stdPDF
  rw [integral_undef h] at h1
  exact zero_ne_one h1

private theorem integral_Ioi_two_mul_stdPDF_mul_sq :
    ∫ x in Ioi (0 : ℝ), 2 * stdPDF x * x ^ 2 = 1 := by
  have h2 := integral_comp_abs (f := fun x => x ^ 2 * stdPDF x)
  have h3 : (fun x : ℝ => |x| ^ 2 * stdPDF |x|) = fun x => x ^ 2 * stdPDF x := by
    funext x
    rcases abs_choice x with h | h <;> simp [h, stdPDF_neg]
  rw [h3, integral_sq_mul_stdPDF] at h2
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

 
theorem lintegral_sq_centralQuantile :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u ^ 2) = 1 := by
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x => 2 * stdCDF x - 1) (2 * stdPDF x) (Ioi 0) x :=
    fun x _ => (((hasDerivAt_stdCDF x).const_mul 2).sub_const 1).hasDerivWithinAt
  have hm : MonotoneOn (fun x => 2 * stdCDF x - 1) (Ioi 0) := fun x _ y _ hxy => by
    have h := strictMono_stdCDF.monotone hxy
    show 2 * stdCDF x - 1 ≤ 2 * stdCDF y - 1
    linarith
  have hint : IntegrableOn (fun x => 2 * stdPDF x * x ^ 2) (Ioi 0) := by
    have h := (integrable_sq_mul_stdPDF.const_mul 2).integrableOn (s := Ioi (0 : ℝ))
    refine h.congr (ae_of_all _ fun x => ?_)
    ring
  have hcongr : ∀ x : ℝ, ENNReal.ofReal (2 * stdPDF x)
      * ENNReal.ofReal (centralQuantile (2 * stdCDF x - 1) ^ 2)
        = ENNReal.ofReal (2 * stdPDF x * x ^ 2) := fun x => by
    rw [centralQuantile_two_mul_stdCDF,
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (stdPDF_pos x).le)]
  rw [← image_two_mul_stdCDF,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hm]
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => mul_nonneg (mul_nonneg zero_le_two (stdPDF_pos x).le) (sq_nonneg x)),
    integral_Ioi_two_mul_stdPDF_mul_sq, ENNReal.ofReal_one]

end CovarianceLoss.GaussianInterval
