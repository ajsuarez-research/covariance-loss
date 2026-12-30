import CovarianceLoss.GaussianInterval.Quantile
import CovarianceLoss.NormalMean.SquaredError


























open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Real Topology

namespace CovarianceLoss.NormalMean



noncomputable def inclusionExcess (β q a : ℝ) : ℝ := β * a + q * (1 - a) - min β q

theorem inclusionExcess_nonneg {β q a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ inclusionExcess β q a := by
  rw [inclusionExcess]
  nlinarith [min_le_left β q, min_le_right β q]

 
theorem eq_one_of_inclusionExcess {β q a : ℝ} (h : inclusionExcess β q a = 0) (hlt : β < q) :
    a = 1 := by
  rw [inclusionExcess, min_eq_left hlt.le] at h
  have h1 : (q - β) * (1 - a) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith

 
theorem eq_zero_of_inclusionExcess {β q a : ℝ} (h : inclusionExcess β q a = 0) (hlt : q < β) :
    a = 0 := by
  rw [inclusionExcess, min_eq_right hlt.le] at h
  have h1 : (β - q) * a = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith

theorem gaussianPDFReal_eq_stdPDF (m t : ℝ) {b : ℝ≥0} (hb : b ≠ 0) :
    gaussianPDFReal m b t = stdPDF ((t - m) / √b) / √b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast pos_iff_ne_zero.2 hb
  rw [stdPDF_eq, gaussianPDFReal, div_pow, Real.sq_sqrt hb'.le, Real.sqrt_mul (by positivity)]
  have h1 : -(t - m) ^ 2 / (2 * (b : ℝ)) = -((t - m) ^ 2 / b) / 2 := by
    field_simp
  rw [h1]
  field_simp



noncomputable def usualRisk (z : ℝ) : ℝ := stdPDF z * (2 * z) + (2 - 2 * stdCDF z)

theorem usualRisk_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ usualRisk z := by
  have h1 := stdPDF_pos z
  have h2 := stdCDF_lt_one z
  have h3 : 0 ≤ stdPDF z * (2 * z) := by positivity
  rw [usualRisk]
  linarith



theorem lintegral_min_eq (m : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {z : ℝ} (hz : 0 < z) :
    ∫⁻ t, ENNReal.ofReal (min (stdPDF z / √b) (gaussianPDFReal m b t)) =
      ENNReal.ofReal (usualRisk z) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast pos_iff_ne_zero.2 hb
  have hs : 0 < √(b : ℝ) := Real.sqrt_pos.2 hb'
  set I := Icc (m - √b * z) (m + √b * z) with hI
  have hin : ∀ t ∈ I, min (stdPDF z / √b) (gaussianPDFReal m b t) = stdPDF z / √b := by
    intro t ht
    rw [gaussianPDFReal_eq_stdPDF m t hb]
    refine min_eq_left (div_le_div_of_nonneg_right ?_ hs.le)
    have h1 : ((t - m) / √b) ^ 2 ≤ z ^ 2 := by
      rw [sq_le_sq, abs_of_pos hz, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    rcases h1.eq_or_lt with h2 | h2
    · rw [stdPDF_eq, stdPDF_eq, h2]
    · exact (stdPDF_lt_of_sq_lt h2).le
  have hout : ∀ t ∈ Iᶜ, min (stdPDF z / √b) (gaussianPDFReal m b t) = gaussianPDFReal m b t := by
    intro t ht
    rw [gaussianPDFReal_eq_stdPDF m t hb]
    refine min_eq_right (div_le_div_of_nonneg_right ?_ hs.le)
    refine (stdPDF_lt_of_sq_lt ?_).le
    rw [sq_lt_sq, abs_of_pos hz, abs_div, abs_of_pos hs, lt_div_iff₀ hs]
    by_contra h1
    rw [not_lt, abs_le] at h1
    exact ht ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h1 : ∫⁻ t in I, ENNReal.ofReal (min (stdPDF z / √b) (gaussianPDFReal m b t)) =
      ENNReal.ofReal (stdPDF z * (2 * z)) := by
    rw [setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hin t ht], setLIntegral_const,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by have := stdPDF_pos z; positivity)]
    congr 1
    field_simp
    ring
  have h2 : ∫⁻ t in Iᶜ, ENNReal.ofReal (min (stdPDF z / √b) (gaussianPDFReal m b t)) =
      ENNReal.ofReal (2 - 2 * stdCDF z) := by
    rw [setLIntegral_congr_fun measurableSet_Icc.compl fun t ht => by rw [hout t ht]]
    have h3 : ∫⁻ t in Iᶜ, ENNReal.ofReal (gaussianPDFReal m b t) = gaussianReal m b Iᶜ := by
      rw [gaussianReal_apply m hb]
      rfl
    rw [h3, prob_compl_eq_one_sub measurableSet_Icc, ← ofReal_measureReal,
      gaussianReal_real_Icc_centered m hb (by positivity), mul_div_cancel_left₀ z hs.ne',
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ?_]
    · congr 1
      ring
    · have h4 := (strictMono_stdCDF hz).le
      rw [stdCDF_zero] at h4
      linarith
  rw [← lintegral_add_compl _ (measurableSet_Icc (a := m - √b * z) (b := m + √b * z)), ← hI, h1, h2,
    ← ENNReal.ofReal_add (by have := stdPDF_pos z; positivity) (by linarith [stdCDF_lt_one z]),
    usualRisk]

variable {Ω : Type*} [MeasurableSpace Ω] {R₀ : Measure Ω} {T : Ω → ℝ} {a : Ω → ℝ → ℝ}



noncomputable def lengthRisk (R₀ : Measure Ω) (T : Ω → ℝ) (z : ℝ) (a : Ω → ℝ → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (ENNReal.ofReal (stdPDF z) * ∫⁻ t, ENNReal.ofReal (a ω t)) + ENNReal.ofReal (1 - a ω h)
    ∂(shiftLaw R₀ T h)

 
noncomputable def usual (T : Ω → ℝ) (z : ℝ) (ω : Ω) (t : ℝ) : ℝ := if |t - T ω| ≤ z then 1 else 0

 
noncomputable def posteriorExcess (T : Ω → ℝ) (z : ℝ) (a : Ω → ℝ → ℝ) (b : ℝ≥0) (ω : Ω) (t : ℝ) :
    ℝ :=
  inclusionExcess (stdPDF z / √b) (gaussianPDFReal (b * T ω) b t) (a ω t)

theorem measurable_posteriorExcess (hT : Measurable T) (ha : Measurable (Function.uncurry a))
    (z : ℝ) (b : ℝ≥0) :
    Measurable fun p : Ω × ℝ => posteriorExcess T z a b p.1 p.2 := by
  have h1 : Measurable fun p : Ω × ℝ => gaussianPDFReal (b * T p.1) b p.2 :=
    measurable_uncurry_gaussianPDFReal.comp
      (f := fun p : Ω × ℝ => ((b : ℝ) * T p.1, b, p.2)) (by fun_prop)
  have h2 : Measurable fun p : Ω × ℝ => a p.1 p.2 := ha
  exact ((h2.const_mul _).add (h1.mul (h2.const_sub 1))).sub (measurable_const.min h1)

 
theorem lintegral_posteriorExcess_add (ha : Measurable (Function.uncurry a))
    (h0 : ∀ ω t, 0 ≤ a ω t) (h1 : ∀ ω t, a ω t ≤ 1) {b : ℝ≥0} (hb : b ≠ 0) {z : ℝ} (hz : 0 < z)
    (ω : Ω) :
    (∫⁻ t, ENNReal.ofReal (posteriorExcess T z a b ω t)) + ENNReal.ofReal (usualRisk z) =
      ENNReal.ofReal (stdPDF z / √b) * (∫⁻ t, ENNReal.ofReal (a ω t)) +
        ∫⁻ h, ENNReal.ofReal (1 - a ω h) ∂(gaussianReal (b * T ω) b) := by
  have hm : Measurable (a ω) := ha.comp measurable_prodMk_left
  have hq : Measurable (gaussianPDFReal (b * T ω) b) := measurable_gaussianPDFReal _ _
  have hβ : 0 ≤ stdPDF z / √b := div_nonneg (stdPDF_pos z).le (Real.sqrt_nonneg _)
  rw [← lintegral_min_eq (b * T ω) hb hz, ← lintegral_add_right _ (by fun_prop),
    lintegral_gaussianReal hb _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun t => ?_
  have hqt := gaussianPDFReal_nonneg (b * T ω) b t
  rw [posteriorExcess, ← ENNReal.ofReal_add (inclusionExcess_nonneg (h0 ω t) (h1 ω t))
      (le_min hβ hqt),
    ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul hqt,
    ← ENNReal.ofReal_add (mul_nonneg hβ (h0 ω t)) (mul_nonneg hqt (by linarith [h1 ω t]))]
  congr 1
  rw [inclusionExcess]
  ring

section Uniqueness

variable [IsProbabilityMeasure R₀] (hT : Measurable T) (hlaw : R₀.map T = gaussianReal 0 1)
  (ha : Measurable (Function.uncurry a)) (h0 : ∀ ω t, 0 ≤ a ω t) (h1 : ∀ ω t, a ω t ≤ 1)
  {z : ℝ} (hz : 0 < z)
  (hrisk : ∀ᵐ h : ℝ, lengthRisk R₀ T z a h ≤ ENNReal.ofReal (usualRisk z))

include hT hlaw ha h0 h1 hz hrisk




theorem lintegral_posteriorExcess_mixedLaw_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (posteriorExcess T z a (shrink v) ω t) ∂volume
        ∂(mixedLaw R₀ T (shrink v)) ≤
      ENNReal.ofReal (1 - shrink v) *
        (ENNReal.ofReal (1 / √(shrink v)) * ENNReal.ofReal (usualRisk z)) := by
  have hprob : IsProbabilityMeasure (mixedLaw R₀ T (shrink v)) :=
    isProbabilityMeasure_mixedLaw hT hlaw hv
  have hb := shrink_ne_zero hv
  have hbpos := shrink_pos hv
  have hblt := shrink_lt_one v
  set b := shrink v with hbdef
  have hs : 0 < √(b : ℝ) := Real.sqrt_pos.2 hbpos
  have hs1 : √(b : ℝ) ≤ 1 := Real.sqrt_le_one.2 hblt.le
  have hφ := stdPDF_pos z
  set M := mixedLaw R₀ T b with hM
  set L : Ω → ℝ≥0∞ := fun ω => ∫⁻ t, ENNReal.ofReal (a ω t) with hL
  set N : Ω → ℝ≥0∞ := fun ω => ∫⁻ h, ENNReal.ofReal (1 - a ω h) ∂(gaussianReal (b * T ω) b) with hN
  have ha' : Measurable fun p : Ω × ℝ => a p.1 p.2 := ha
  have hLm : Measurable L := ha'.ennreal_ofReal.lintegral_prod_right'
  have hDm : Measurable fun p : Ω × ℝ => ENNReal.ofReal (posteriorExcess T z a b p.1 p.2) :=
    (measurable_posteriorExcess hT ha z b).ennreal_ofReal
  have hbayes : ∫⁻ ω, (ENNReal.ofReal (stdPDF z) * L ω + N ω) ∂M ≤
      ENNReal.ofReal (usualRisk z) := by
    have h2 : ∫⁻ h, lengthRisk R₀ T z a h ∂(gaussianReal 0 v) ≤ ENNReal.ofReal (usualRisk z) := by
      refine (lintegral_mono_ae ((gaussianReal_absolutelyContinuous 0 hv).ae_le hrisk)).trans ?_
      simp
    simp only [lengthRisk] at h2
    rw [lintegral_mixture R₀ hT hv (F := fun ω h => ENNReal.ofReal (stdPDF z) * L ω +
      ENNReal.ofReal (1 - a ω h)) (((hLm.comp measurable_fst).const_mul _).add
        (ha'.const_sub 1).ennreal_ofReal)] at h2
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h2
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hlen : ENNReal.ofReal (stdPDF z) * ∫⁻ ω, L ω ∂M ≤ ENNReal.ofReal (usualRisk z) := by
    rw [← lintegral_const_mul _ hLm]
    exact (lintegral_mono fun ω => le_self_add).trans hbayes
  have hκ : 0 ≤ 1 / √(b : ℝ) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hs, one_mul]
    exact hs1
  have hprice : ENNReal.ofReal (stdPDF z / √b) =
      ENNReal.ofReal (stdPDF z) + ENNReal.ofReal (1 / √b - 1) * ENNReal.ofReal (stdPDF z) := by
    rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_add hφ.le (mul_nonneg hκ hφ.le)]
    congr 1
    ring
  have hsum : ∫⁻ ω, (∫⁻ t, ENNReal.ofReal (posteriorExcess T z a b ω t)) ∂M +
      ENNReal.ofReal (usualRisk z) ≤
        ENNReal.ofReal (1 / √b - 1) * ENNReal.ofReal (usualRisk z) +
          ENNReal.ofReal (usualRisk z) := by
    calc ∫⁻ ω, (∫⁻ t, ENNReal.ofReal (posteriorExcess T z a b ω t)) ∂M +
          ENNReal.ofReal (usualRisk z)
        = ∫⁻ ω, ((∫⁻ t, ENNReal.ofReal (posteriorExcess T z a b ω t)) +
            ENNReal.ofReal (usualRisk z)) ∂M := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ ω, (ENNReal.ofReal (1 / √b - 1) * ENNReal.ofReal (stdPDF z) * L ω +
            (ENNReal.ofReal (stdPDF z) * L ω + N ω)) ∂M := by
          refine lintegral_congr fun ω => ?_
          rw [lintegral_posteriorExcess_add ha h0 h1 hb hz ω, hprice]
          simp only [hL, hN]
          ring
      _ ≤ _ := by
          rw [lintegral_add_left (hLm.const_mul _), lintegral_const_mul _ hLm, mul_assoc]
          gcongr
  refine (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (p := 1 - (b : ℝ)) (by linarith)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [mul_one_div, div_sub_one hs.ne']
  refine div_le_div_of_nonneg_right ?_ hs.le
  have h2 : (b : ℝ) ≤ √b := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith





theorem ae_eq_usual_of_lengthRisk_le : ∀ᵐ ω ∂R₀, ∀ᵐ t : ℝ, a ω t = usual T z ω t := by
  have hlim : Tendsto (fun n : ℕ => ((shrink (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) :=
    tendsto_shrink_succ
  have hsq : Tendsto (fun n : ℕ => √((shrink (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := by
    simpa using hlim.sqrt
  have hb0 (n : ℕ) : shrink ((n : ℝ≥0) + 1) ≠ 0 := shrink_ne_zero (by positivity)
  have hmeas (n : ℕ) : Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (posteriorExcess T z a (shrink (n + 1)) p.1 p.2) :=
    (measurable_posteriorExcess hT ha z _).ennreal_ofReal
  have hmeas1 : Measurable fun p : Ω × ℝ => ENNReal.ofReal (posteriorExcess T z a 1 p.1 p.2) :=
    (measurable_posteriorExcess hT ha z 1).ennreal_ofReal
  have hpoint (p : Ω × ℝ) : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (posteriorExcess T z a (shrink (n + 1)) p.1 p.2)) atTop
        (𝓝 (ENNReal.ofReal (posteriorExcess T z a 1 p.1 p.2))) := by
    refine ENNReal.tendsto_ofReal ?_
    have hβ : Tendsto (fun n : ℕ => stdPDF z / √((shrink (n + 1) : ℝ≥0) : ℝ)) atTop
        (𝓝 (stdPDF z / √((1 : ℝ≥0) : ℝ))) := by
      rw [NNReal.coe_one, Real.sqrt_one]
      exact tendsto_const_nhds.div hsq one_ne_zero
    have hq : Tendsto (fun n : ℕ => gaussianPDFReal ((shrink (n + 1) : ℝ≥0) * T p.1)
        (shrink (n + 1)) p.2) atTop (𝓝 (gaussianPDFReal (((1 : ℝ≥0) : ℝ) * T p.1) 1 p.2)) := by
      simp only [gaussianPDFReal_eq_stdPDF _ _ (hb0 _), gaussianPDFReal_eq_stdPDF _ _ one_ne_zero]
      rw [NNReal.coe_one, Real.sqrt_one]
      exact ((continuous_stdPDF.tendsto _).comp
        ((tendsto_const_nhds.sub (hlim.mul_const _)).div hsq one_ne_zero)).div hsq one_ne_zero
    exact ((hβ.mul_const _).add (hq.mul_const _)).sub (hβ.min hq)
  have hfatou := lintegral_liminf_le (μ := R₀.prod volume) (u := atTop) hmeas
  simp only [fun p => (hpoint p).liminf_eq] at hfatou
  have hbound (n : ℕ) : ∫⁻ p, ENNReal.ofReal (posteriorExcess T z a (shrink (n + 1)) p.1 p.2)
      ∂(R₀.prod volume) ≤ ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1)) *
        (ENNReal.ofReal (1 / √(shrink ((n : ℝ≥0) + 1))) * ENNReal.ofReal (usualRisk z)) := by
    rw [lintegral_prod _ (hmeas n).aemeasurable]
    exact lintegral_le_sqrt_of_mixedLaw hT _ (hmeas n).lintegral_prod_right'
      (lintegral_posteriorExcess_mixedLaw_le hT hlaw ha h0 h1 hz hrisk (by positivity))
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1)) *
      (ENNReal.ofReal (1 / √(shrink ((n : ℝ≥0) + 1))) * ENNReal.ofReal (usualRisk z))) atTop
        (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal √(1 - (shrink (n + 1) : ℝ≥0))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).sqrt
      rwa [sub_self, Real.sqrt_zero, ENNReal.ofReal_zero] at h
    have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / √((shrink (n + 1) : ℝ≥0) : ℝ)) *
        ENNReal.ofReal (usualRisk z)) atTop
          (𝓝 (ENNReal.ofReal (1 / 1) * ENNReal.ofReal (usualRisk z))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_const_nhds.div hsq one_ne_zero))
        (Or.inr ENNReal.ofReal_ne_top)
    have h4 := ENNReal.Tendsto.mul h2 (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)) h3 (Or.inr ENNReal.zero_ne_top)
    rwa [zero_mul] at h4
  have hint : ∫⁻ p, ENNReal.ofReal (posteriorExcess T z a 1 p.1 p.2) ∂(R₀.prod volume) = 0 :=
    le_antisymm (hfatou.trans ((liminf_le_liminf (Eventually.of_forall hbound)).trans
      hzero.liminf_eq.le)) zero_le
  rw [lintegral_eq_zero_iff hmeas1] at hint
  filter_upwards [Measure.ae_ae_of_ae_prod hint] with ω hω
  have hends : ∀ᵐ t : ℝ, t ≠ T ω - z ∧ t ≠ T ω + z :=
    (Measure.ae_ne volume (T ω - z)).and (Measure.ae_ne volume (T ω + z))
  filter_upwards [hω, hends] with t h2 h3
  have h4 : posteriorExcess T z a 1 ω t = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 h2) (inclusionExcess_nonneg (h0 ω t) (h1 ω t))
  rw [posteriorExcess, gaussianPDFReal_eq_stdPDF _ _ one_ne_zero] at h4
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, one_mul] at h4
  rw [usual]
  split_ifs with h5
  · refine eq_one_of_inclusionExcess h4 (stdPDF_lt_of_sq_lt ?_)
    rw [sq_lt_sq, abs_of_pos hz]
    refine lt_of_le_of_ne h5 fun h6 => ?_
    rcases abs_eq hz.le |>.1 h6 with h7 | h7
    · exact h3.2 (by linarith)
    · exact h3.1 (by linarith)
  · refine eq_zero_of_inclusionExcess h4 (stdPDF_lt_of_sq_lt ?_)
    rw [sq_lt_sq, abs_of_pos hz]
    exact not_le.1 h5

end Uniqueness

omit [MeasurableSpace Ω] in
theorem usual_nonneg (z : ℝ) (ω : Ω) (t : ℝ) : 0 ≤ usual T z ω t := by
  rw [usual]
  split_ifs <;> norm_num

omit [MeasurableSpace Ω] in
theorem usual_le_one (z : ℝ) (ω : Ω) (t : ℝ) : usual T z ω t ≤ 1 := by
  rw [usual]
  split_ifs <;> norm_num

theorem measurable_usual (hT : Measurable T) (z : ℝ) :
    Measurable (Function.uncurry (usual T z)) := by
  have hset : MeasurableSet {p : Ω × ℝ | |p.2 - T p.1| ≤ z} :=
    measurableSet_le (by fun_prop) measurable_const
  exact Measurable.ite hset measurable_const measurable_const

 
theorem lintegral_ite_abs_sub_le (c r : ℝ) :
    ∫⁻ t, ENNReal.ofReal (if |t - c| ≤ r then 1 else 0) = ENNReal.ofReal (2 * r) := by
  have h1 (t : ℝ) : ENNReal.ofReal (if |t - c| ≤ r then 1 else 0) =
      (Icc (c - r) (c + r)).indicator 1 t := by
    have h2 : |t - c| ≤ r ↔ t ∈ Icc (c - r) (c + r) := by
      rw [abs_le, mem_Icc]
      constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
    by_cases h3 : t ∈ Icc (c - r) (c + r)
    · rw [ite_eq_left (h2.2 h3), indicator_of_mem h3, ENNReal.ofReal_one, Pi.one_apply]
    · rw [ite_eq_right fun h4 => h3 (h2.1 h4), indicator_of_notMem h3, ENNReal.ofReal_zero]
  simp only [h1]
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  congr 1
  ring



theorem lengthRisk_interval {C r : Ω → ℝ} (hC : Measurable C) (hr : Measurable r) (z h : ℝ) :
    lengthRisk R₀ T z (fun ω t => if |t - C ω| ≤ r ω then 1 else 0) h =
      ENNReal.ofReal (stdPDF z) * ∫⁻ ω, ENNReal.ofReal (2 * r ω) ∂(shiftLaw R₀ T h) +
        shiftLaw R₀ T h {ω | r ω < |C ω - h|} := by
  have hset : MeasurableSet {ω | r ω < |C ω - h|} := measurableSet_lt hr (by fun_prop)
  have h1 (ω : Ω) : ENNReal.ofReal (1 - if |h - C ω| ≤ r ω then 1 else 0) =
      {ω | r ω < |C ω - h|}.indicator 1 ω := by
    by_cases h2 : ω ∈ {ω | r ω < |C ω - h|}
    · have h3 : ¬ |h - C ω| ≤ r ω := by
        rw [abs_sub_comm, not_le]
        exact h2
      rw [ite_eq_right h3, indicator_of_mem h2, sub_zero, ENNReal.ofReal_one, Pi.one_apply]
    · have h3 : |h - C ω| ≤ r ω := by
        rw [abs_sub_comm]
        exact not_lt.1 h2
      rw [ite_eq_left h3, indicator_of_notMem h2, sub_self, ENNReal.ofReal_zero]
  simp only [lengthRisk, lintegral_ite_abs_sub_le, h1]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_indicator_one hset]

 
theorem lengthRisk_usual [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {z : ℝ} (hz : 0 < z) (h : ℝ) :
    lengthRisk R₀ T z (usual T z) h = ENNReal.ofReal (usualRisk z) := by
  have hprob := isProbabilityMeasure_shiftLaw hT hlaw h
  have h1 := lengthRisk_interval (R₀ := R₀) (T := T) hT (measurable_const (a := z)) z h
  have hset : MeasurableSet {ω | |T ω - h| ≤ z} := measurableSet_le (by fun_prop) measurable_const
  have h2 : {ω | z < |T ω - h|} = {ω | |T ω - h| ≤ z}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  have h3 : {ω | |T ω - h| ≤ z} = T ⁻¹' Icc (h - z) (h + z) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  have h4 := (strictMono_stdCDF hz).le
  rw [stdCDF_zero] at h4
  rw [show usual T z = fun ω t => if |t - T ω| ≤ z then 1 else 0 from rfl, h1, h2,
    prob_compl_eq_one_sub hset, h3, ← Measure.map_apply hT measurableSet_Icc, map_shiftLaw hT hlaw,
    ← ofReal_measureReal, gaussianReal_real_Icc_centered h one_ne_zero hz.le, lintegral_const,
    measure_univ, mul_one, ← ENNReal.ofReal_mul (stdPDF_pos z).le, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by simpa using by linarith), ← ENNReal.ofReal_add
      (by have := stdPDF_pos z; positivity) (by simpa using by linarith [stdCDF_lt_one z]),
    usualRisk]
  congr 2
  simp only [NNReal.coe_one, Real.sqrt_one, div_one]
  ring

 
theorem centre_eq_of_ae_eq {c m r z : ℝ} (hr : 0 ≤ r) (hz : 0 < z)
    (h : ∀ᵐ t : ℝ, (if |t - c| ≤ r then (1 : ℝ) else 0) = if |t - m| ≤ z then 1 else 0) :
    c = m ∧ r = z := by
  have hrz : r = z := by
    have h1 : ∫⁻ t, ENNReal.ofReal (if |t - c| ≤ r then 1 else 0) =
        ∫⁻ t, ENNReal.ofReal (if |t - m| ≤ z then 1 else 0) :=
      lintegral_congr_ae (h.mono fun t ht => by simp only [ht])
    rw [lintegral_ite_abs_sub_le, lintegral_ite_abs_sub_le,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h1
    linarith
  subst hrz
  refine ⟨?_, rfl⟩
  have hd := Measure.dense_of_ae h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, ht, h1, h2⟩ := hd.exists_between (show c - r < min (m - r) (c + r) from
      lt_min (by linarith) (by linarith))
    have h3 : |t - c| ≤ r := abs_le.2 ⟨by linarith, by linarith [min_le_right (m - r) (c + r)]⟩
    have h4 : ¬ |t - m| ≤ r := fun h5 => by
      linarith [(abs_le.1 h5).1, min_le_left (m - r) (c + r)]
    have h5 : (if |t - c| ≤ r then (1 : ℝ) else 0) = if |t - m| ≤ r then 1 else 0 := ht
    rw [ite_eq_left h3, ite_eq_right h4] at h5
    exact one_ne_zero h5
  · obtain ⟨t, ht, h1, h2⟩ := hd.exists_between (show max (m + r) (c - r) < c + r from
      max_lt (by linarith) (by linarith))
    have h3 : |t - c| ≤ r := abs_le.2 ⟨by linarith [le_max_right (m + r) (c - r)], by linarith⟩
    have h4 : ¬ |t - m| ≤ r := fun h5 => by
      linarith [(abs_le.1 h5).2, le_max_left (m + r) (c - r)]
    have h5 : (if |t - c| ≤ r then (1 : ℝ) else 0) = if |t - m| ≤ r then 1 else 0 := ht
    rw [ite_eq_left h3, ite_eq_right h4] at h5
    exact one_ne_zero h5




theorem interval_eq_of_lengthRisk_le [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {C r : Ω → ℝ} (hC : Measurable C) (hr : Measurable r)
    (hr0 : ∀ ω, 0 ≤ r ω) {z : ℝ} (hz : 0 < z)
    (hrisk : ∀ᵐ h : ℝ,
      ENNReal.ofReal (stdPDF z) * ∫⁻ ω, ENNReal.ofReal (2 * r ω) ∂(shiftLaw R₀ T h) +
        shiftLaw R₀ T h {ω | r ω < |C ω - h|} ≤ ENNReal.ofReal (usualRisk z)) :
    ∀ᵐ ω ∂R₀, C ω = T ω ∧ r ω = z := by
  have hset : MeasurableSet {p : Ω × ℝ | |p.2 - C p.1| ≤ r p.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h1 := ae_eq_usual_of_lengthRisk_le (R₀ := R₀) (T := T)
    (a := fun ω t => if |t - C ω| ≤ r ω then 1 else 0) hT hlaw
    (Measurable.ite hset measurable_const measurable_const)
    (fun ω t => by split_ifs <;> norm_num)
    (fun ω t => by split_ifs <;> norm_num) hz
    (by simpa only [lengthRisk_interval hC hr] using hrisk)
  filter_upwards [h1] with ω hω
  exact centre_eq_of_ae_eq (hr0 ω) hz hω





theorem interval_eq_of_coverage_of_length [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {C r : Ω → ℝ} (hC : Measurable C) (hr : Measurable r)
    (hr0 : ∀ ω, 0 ≤ r ω) {z : ℝ} (hz : 0 < z)
    (hcov : ∀ᵐ h : ℝ, ENNReal.ofReal (2 * stdCDF z - 1) ≤ shiftLaw R₀ T h {ω | |C ω - h| ≤ r ω})
    (hlen : ∀ᵐ h : ℝ, ∫⁻ ω, ENNReal.ofReal (r ω) ∂(shiftLaw R₀ T h) ≤ ENNReal.ofReal z) :
    ∀ᵐ ω ∂R₀, C ω = T ω ∧ r ω = z := by
  refine interval_eq_of_lengthRisk_le hT hlaw hC hr hr0 hz ?_
  filter_upwards [hcov, hlen] with h h1 h2
  have hprob := isProbabilityMeasure_shiftLaw hT hlaw h
  have hφ := stdPDF_pos z
  have hset : MeasurableSet {ω | |C ω - h| ≤ r ω} := measurableSet_le (by fun_prop) hr
  have h3 : {ω | r ω < |C ω - h|} = {ω | |C ω - h| ≤ r ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  have h4 := (strictMono_stdCDF hz).le
  rw [stdCDF_zero] at h4
  have h5 : shiftLaw R₀ T h {ω | r ω < |C ω - h|} ≤ ENNReal.ofReal (2 - 2 * stdCDF z) := by
    rw [h3, prob_compl_eq_one_sub hset]
    refine (tsub_le_tsub_left h1 1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1
    ring
  have h6 : ∫⁻ ω, ENNReal.ofReal (2 * r ω) ∂(shiftLaw R₀ T h) ≤ ENNReal.ofReal (2 * z) := by
    simp only [ENNReal.ofReal_mul (zero_le_two (α := ℝ))]
    rw [lintegral_const_mul _ (by fun_prop)]
    gcongr
  rw [usualRisk, ENNReal.ofReal_add (by positivity) (by linarith [stdCDF_lt_one z]),
    ENNReal.ofReal_mul hφ.le]
  gcongr




theorem lengthRisk_fixed_point [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) {z : ℝ} (hz : 0 < z) (t₀ : ℝ) :
    (∀ h, h ≠ t₀ → lengthRisk R₀ T z (fun ω t => if t = t₀ then 1 else usual T z ω t) h =
      ENNReal.ofReal (usualRisk z)) ∧
    lengthRisk R₀ T z (fun ω t => if t = t₀ then 1 else usual T z ω t) t₀ <
      ENNReal.ofReal (usualRisk z) := by
  have hlen (ω : Ω) : ∫⁻ t, ENNReal.ofReal (if t = t₀ then 1 else usual T z ω t) =
      ENNReal.ofReal (2 * z) := by
    rw [← lintegral_ite_abs_sub_le (T ω) z]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume t₀] with t ht
    rw [ite_eq_right ht]
    rfl
  have husual (h : ℝ) := lengthRisk_usual (R₀ := R₀) hT hlaw hz h
  have hlenu (ω : Ω) : ∫⁻ t, ENNReal.ofReal (usual T z ω t) = ENNReal.ofReal (2 * z) :=
    lintegral_ite_abs_sub_le (T ω) z
  refine ⟨fun h hh => ?_, ?_⟩
  · rw [← husual h]
    simp only [lengthRisk, hlen, hlenu, ite_eq_right hh]
  · have hprob := isProbabilityMeasure_shiftLaw hT hlaw t₀
    have hφ := stdPDF_pos z
    simp only [lengthRisk, hlen, ite_eq_left, sub_self, ENNReal.ofReal_zero, add_zero]
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul hφ.le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), usualRisk]
    linarith [stdCDF_lt_one z]



noncomputable def observationRisk (z : ℝ) (a : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal (stdPDF z) * ∫⁻ t, ENNReal.ofReal (a x t)) + ENNReal.ofReal (1 - a x θ)
    ∂(gaussianReal θ 1)





theorem ae_eq_usual_of_observation {a : ℝ → ℝ → ℝ} (ha : Measurable (Function.uncurry a))
    (h0 : ∀ x t, 0 ≤ a x t) (h1 : ∀ x t, a x t ≤ 1) {z : ℝ} (hz : 0 < z)
    (hrisk : ∀ᵐ θ : ℝ, observationRisk z a θ ≤
      observationRisk z (fun x t => if |t - x| ≤ z then 1 else 0) θ) :
    ∀ᵐ p : ℝ × ℝ, a p.1 p.2 = if |p.2 - p.1| ≤ z then 1 else 0 := by
  have hrw (a' : ℝ → ℝ → ℝ) (θ : ℝ) :
      observationRisk z a' θ = lengthRisk (gaussianReal 0 1) id z a' θ := by
    rw [observationRisk, lengthRisk, shiftLaw_id]
  have h2 := ae_eq_usual_of_lengthRisk_le (R₀ := gaussianReal 0 1) (T := id) (a := a)
    measurable_id Measure.map_id ha h0 h1 hz (by
      filter_upwards [hrisk] with θ hθ
      rw [hrw, hrw] at hθ
      exact hθ.trans (lengthRisk_usual measurable_id Measure.map_id hz θ).le)
  have h3 := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h2
  have hset : MeasurableSet {p : ℝ × ℝ | a p.1 p.2 = if |p.2 - p.1| ≤ z then 1 else 0} :=
    measurableSet_eq_fun ha (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const)
  rw [Measure.volume_eq_prod]
  exact (Measure.ae_prod_iff_ae_ae hset).2 h3

end CovarianceLoss.NormalMean
