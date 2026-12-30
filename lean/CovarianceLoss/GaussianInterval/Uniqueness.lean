import CovarianceLoss.GaussianInterval.Tangent
import CovarianceLoss.GaussianInterval.Quantile
import CovarianceLoss.GaussianInterval.Mixture










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem Icc_eq_abs_le (c r : ℝ) : Icc (c - r) (c + r) = {h : ℝ | |c - h| ≤ r} := by
  ext h
  constructor
  · rintro ⟨h1, h2⟩
    show |c - h| ≤ r
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h1
    have h2 : |c - h| ≤ r := h1
    rw [abs_le] at h2
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

 
theorem slack_eq_stdCDF {b : ℝ≥0} (hb : b ≠ 0) (m c q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    slack b m c r q = r ^ 2 - b * q ^ 2 - b * q / stdPDF q
      * (stdCDF ((c + r - m) / √b) - stdCDF ((c - r - m) / √b) - (2 * stdCDF q - 1)) := by
  rw [slack, gaussianReal_real_Icc m hb (by linarith)]

section FixedMixture

variable {R₀ : Measure Ω} {T : Ω → ℝ} {C r : Ω → ℝ → ℝ}

theorem measurable_slack (hT : Measurable T) (hC : Measurable (Function.uncurry C))
    (hr : Measurable (Function.uncurry r)) (hr0 : ∀ ω u, 0 ≤ r ω u) {b : ℝ≥0} (hb : b ≠ 0) :
    Measurable fun p : Ω × ℝ =>
      slack b (b * T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2) := by
  have hC' : Measurable fun p : Ω × ℝ => C p.1 p.2 := hC
  have hr' : Measurable fun p : Ω × ℝ => r p.1 p.2 := hr
  have hq : Measurable fun p : Ω × ℝ => centralQuantile p.2 :=
    measurable_centralQuantile.comp measurable_snd
  have hT' : Measurable fun p : Ω × ℝ => T p.1 := hT.comp measurable_fst
  have hΦ : Measurable stdCDF := continuous_stdCDF.measurable
  have hφ : Measurable stdPDF := continuous_stdPDF.measurable
  simp_rw [slack_eq_stdCDF hb _ _ _ (hr0 _ _)]
  fun_prop

 
private theorem measurable_coverage [SFinite R₀] (hT : Measurable T)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r)) :
    Measurable fun p : ℝ × ℝ => shiftLaw R₀ T p.1 {ω | |C ω p.2 - p.1| ≤ r ω p.2} := by
  have hS : MeasurableSet {x : (ℝ × ℝ) × Ω | |C x.2 x.1.2 - x.1.1| ≤ r x.2 x.1.2} := by
    have hC' : Measurable fun x : (ℝ × ℝ) × Ω => C x.2 x.1.2 :=
      hC.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hr' : Measurable fun x : (ℝ × ℝ) × Ω => r x.2 x.1.2 :=
      hr.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact measurableSet_le (by fun_prop) hr'
  have hg : Measurable fun x : (ℝ × ℝ) × Ω =>
      ENNReal.ofReal (Real.exp (x.1.1 * T x.2 - x.1.1 ^ 2 / 2))
        * ({x : (ℝ × ℝ) × Ω | |C x.2 x.1.2 - x.1.1| ≤ r x.2 x.1.2}.indicator 1 x : ℝ≥0∞) :=
    Measurable.mul (by fun_prop) (measurable_one.indicator hS)
  have heq : ∀ p : ℝ × ℝ, shiftLaw R₀ T p.1 {ω | |C ω p.2 - p.1| ≤ r ω p.2}
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (p.1 * T ω - p.1 ^ 2 / 2))
        * ({x : (ℝ × ℝ) × Ω | |C x.2 x.1.2 - x.1.1| ≤ r x.2 x.1.2}.indicator 1 (p, ω) : ℝ≥0∞)
          ∂R₀ := fun p => by
    have hp : MeasurableSet {ω | |C ω p.2 - p.1| ≤ r ω p.2} := hS.preimage measurable_prodMk_left
    rw [← lintegral_indicator_one hp, lintegral_shiftLaw R₀ hT p.1 (measurable_one.indicator hp)]
    rfl
  simp_rw [heq]
  exact hg.lintegral_prod_right'



theorem ae_le_lintegral_mass [SFinite R₀] (hT : Measurable T)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ENNReal.ofReal u
      ≤ ∫⁻ ω, gaussianReal (shrink v * T ω) (shrink v) (Icc (C ω u - r ω u) (C ω u + r ω u))
          ∂(mixedLaw R₀ T (shrink v)) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ |
      ENNReal.ofReal p.2 ≤ shiftLaw R₀ T p.1 {ω | |C ω p.2 - p.1| ≤ r ω p.2}} :=
    measurableSet_le (by fun_prop) (measurable_coverage hT hC hr)
  have hswap : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ h ∂(gaussianReal 0 v),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u} :=
    (Measure.ae_ae_comm hmeas).1 (ae_of_all _ hcov)
  filter_upwards [hswap] with u hu
  have hCu : Measurable fun ω => C ω u := hC.comp measurable_prodMk_right
  have hru : Measurable fun ω => r ω u := hr.comp measurable_prodMk_right
  have hS : MeasurableSet {x : Ω × ℝ | |C x.1 u - x.2| ≤ r x.1 u} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hmix := lintegral_mixture R₀ hT hv
    (F := fun ω h => {x : Ω × ℝ | |C x.1 u - x.2| ≤ r x.1 u}.indicator 1 (ω, h))
    (measurable_one.indicator hS)
  have hL : ∀ h, ∫⁻ ω, {x : Ω × ℝ | |C x.1 u - x.2| ≤ r x.1 u}.indicator 1 (ω, h)
      ∂(shiftLaw R₀ T h) = shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u} := fun h =>
    lintegral_indicator_one (hS.preimage measurable_prodMk_right)
  have hR : ∀ ω, ∫⁻ h, {x : Ω × ℝ | |C x.1 u - x.2| ≤ r x.1 u}.indicator 1 (ω, h)
      ∂(gaussianReal (shrink v * T ω) (shrink v))
        = gaussianReal (shrink v * T ω) (shrink v) (Icc (C ω u - r ω u) (C ω u + r ω u)) :=
    fun ω => by
      rw [Icc_eq_abs_le]
      exact lintegral_indicator_one (hS.preimage measurable_prodMk_left)
  simp_rw [hL, hR] at hmix
  rw [← hmix]
  calc ENNReal.ofReal u = ∫⁻ _, ENNReal.ofReal u ∂(gaussianReal 0 v) := by simp
    _ ≤ _ := lintegral_mono_ae hu

 
theorem lintegral_slack_add_le {M : Measure Ω} [IsProbabilityMeasure M] (hT : Measurable T)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ ω u, 0 ≤ r ω u) {b : ℝ≥0} (hb : b ≠ 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcov : ENNReal.ofReal u
      ≤ ∫⁻ ω, gaussianReal (b * T ω) b (Icc (C ω u - r ω u) (C ω u + r ω u)) ∂M) :
    ∫⁻ ω, ENNReal.ofReal (slack b (b * T ω) (C ω u) (r ω u) (centralQuantile u)) ∂M
        + ENNReal.ofReal (b * centralQuantile u ^ 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (r ω u ^ 2) ∂M := by
  have hq := centralQuantile_pos hu
  have hφ := stdPDF_pos (centralQuantile u)
  have hk : 0 ≤ (b : ℝ) * centralQuantile u / stdPDF (centralQuantile u) := by positivity
  have hslack : Measurable fun ω => ENNReal.ofReal
      (slack b (b * T ω) (C ω u) (r ω u) (centralQuantile u)) :=
    ((measurable_slack hT hC hr hr0 hb).comp measurable_prodMk_right).ennreal_ofReal
  have hr2 : Measurable fun ω => ENNReal.ofReal (r ω u ^ 2) :=
    ((hr.comp measurable_prodMk_right).pow_const 2).ennreal_ofReal
  have hpt : ∀ ω, ENNReal.ofReal (slack b (b * T ω) (C ω u) (r ω u) (centralQuantile u))
        + ENNReal.ofReal (b * centralQuantile u ^ 2)
        + ENNReal.ofReal (b * centralQuantile u / stdPDF (centralQuantile u))
          * gaussianReal (b * T ω) b (Icc (C ω u - r ω u) (C ω u + r ω u))
      = ENNReal.ofReal (r ω u ^ 2)
        + ENNReal.ofReal (b * centralQuantile u / stdPDF (centralQuantile u))
          * ENNReal.ofReal u := fun ω => by
    have hs := slack_nonneg (b * T ω) (C ω u) hb (hr0 ω u) hq
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hk,
      ← ENNReal.ofReal_add hs (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hk measureReal_nonneg),
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hk hu.1.le)]
    congr 1
    rw [slack, two_mul_stdCDF_centralQuantile hu]
    ring
  have hint := lintegral_congr (μ := M) hpt
  rw [lintegral_add_left (hslack.add_const _), lintegral_add_left hslack,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one,
    lintegral_add_left hr2, lintegral_const, measure_univ, mul_one] at hint
  have hfin : ENNReal.ofReal (b * centralQuantile u / stdPDF (centralQuantile u))
      * ENNReal.ofReal u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ENNReal.le_of_add_le_add_right hfin (le_trans ?_ hint.le)
  gcongr

 
theorem lintegral_lintegral_slack_mixedLaw_le [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ ω u, 0 ≤ r ω u)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    (hwidth : ∀ h, ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u ^ 2)) ∂(shiftLaw R₀ T h) ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (slack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u)))
          ∂(mixedLaw R₀ T (shrink v))
      ≤ ENNReal.ofReal (1 - shrink v) := by
  have hb := shrink_ne_zero hv
  have hbpos := shrink_pos hv
  have : IsProbabilityMeasure (mixedLaw R₀ T (shrink v)) :=
    isProbabilityMeasure_mixedLaw hT hlaw hv
  have hslack : Measurable fun p : Ω × ℝ => ENNReal.ofReal
      (slack (shrink v) (shrink v * T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) :=
    (measurable_slack hT hC hr hr0 hb).ennreal_ofReal
  have hr2 : Measurable fun p : Ω × ℝ => ENNReal.ofReal (r p.1 p.2 ^ 2) :=
    (hr.pow_const 2).ennreal_ofReal
  have hq2 : Measurable fun u => ENNReal.ofReal (shrink v * centralQuantile u ^ 2) :=
    ((measurable_centralQuantile.pow_const 2).const_mul _).ennreal_ofReal
  have hlevel : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∫⁻ ω, ENNReal.ofReal
          (slack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u))
            ∂(mixedLaw R₀ T (shrink v))
          + ENNReal.ofReal (shrink v * centralQuantile u ^ 2)
        ≤ ∫⁻ ω, ENNReal.ofReal (r ω u ^ 2) ∂(mixedLaw R₀ T (shrink v)) := by
    filter_upwards [ae_le_lintegral_mass hT hC hr hcov hv, ae_restrict_mem measurableSet_Ioo]
      with u hu1 hu2
    exact lintegral_slack_add_le hT hC hr hr0 hb hu2 hu1
  have hwidthM : ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u ^ 2))
      ∂(mixedLaw R₀ T (shrink v)) ≤ 1 := by
    have hmix := lintegral_mixture R₀ hT hv
      (F := fun ω _ => ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u ^ 2))
      (hr2.lintegral_prod_right'.comp measurable_fst)
    simp only [lintegral_const, measure_univ, mul_one] at hmix
    rw [← hmix]
    calc _ ≤ ∫⁻ _, 1 ∂(gaussianReal 0 v) := lintegral_mono fun h => hwidth h
      _ = 1 := by simp
  have hquant : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (shrink v * centralQuantile u ^ 2)
      = ENNReal.ofReal (shrink v) := by
    simp_rw [ENNReal.ofReal_mul hbpos.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_centralQuantile, mul_one]
  have hsum : ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (slack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u)))
          ∂(mixedLaw R₀ T (shrink v)) + ENNReal.ofReal (shrink v) ≤ 1 := by
    rw [lintegral_lintegral_swap hslack.aemeasurable, ← hquant, ← lintegral_add_right _ hq2]
    refine (lintegral_mono_ae hlevel).trans ?_
    rw [← lintegral_lintegral_swap hr2.aemeasurable]
    exact hwidthM
  rw [ENNReal.ofReal_sub _ hbpos.le, ENNReal.ofReal_one]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum

 
theorem lintegral_lintegral_slack_le [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ ω u, 0 ≤ r ω u)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    (hwidth : ∀ h, ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u ^ 2)) ∂(shiftLaw R₀ T h) ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (slack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u))) ∂R₀
      ≤ ENNReal.ofReal √(1 - shrink v) := by
  have h1b : 0 < 1 - ((shrink v : ℝ≥0) : ℝ) := by linarith [shrink_lt_one v]
  have hslack : Measurable fun p : Ω × ℝ => ENNReal.ofReal
      (slack (shrink v) (shrink v * T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) :=
    (measurable_slack hT hC hr hr0 (shrink_ne_zero hv)).ennreal_ofReal
  have h1 := (lintegral_le_mixedLaw R₀ hT (shrink v) hslack.lintegral_prod_right').trans
    (lintegral_lintegral_slack_mixedLaw_le hT hlaw hC hr hr0 hcov hwidth hv)
  have h2 : ENNReal.ofReal (1 - shrink v)
      = ENNReal.ofReal √(1 - shrink v) * ENNReal.ofReal √(1 - shrink v) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt h1b.le]
  rw [h2] at h1
  have h3 : ENNReal.ofReal √(1 - shrink v) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 h1b
  exact (ENNReal.mul_le_mul_iff_right h3 ENNReal.ofReal_ne_top).1 h1

end FixedMixture

 
theorem tendsto_slack {ι : Type*} {l : Filter ι} {b : ι → ℝ≥0} (hb0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n => ((b n : ℝ≥0) : ℝ)) l (𝓝 1)) (t c q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => slack (b n) (b n * t) c r q) l (𝓝 (slack 1 t c r q)) := by
  have hlim : slack 1 t c r q = r ^ 2 - 1 * q ^ 2 - 1 * q / stdPDF q
      * (stdCDF ((c + r - 1 * t) / √1) - stdCDF ((c - r - 1 * t) / √1)
        - (2 * stdCDF q - 1)) := by
    rw [slack_eq_stdCDF one_ne_zero t c q hr]
    simp
  rw [hlim]
  simp_rw [slack_eq_stdCDF (hb0 _) _ c q hr]
  have hs : Tendsto (fun n => √((b n : ℝ≥0) : ℝ)) l (𝓝 √1) := hb.sqrt
  have hs1 : √(1 : ℝ) ≠ 0 := by simp
  have h1 : Tendsto (fun n => stdCDF ((c + r - b n * t) / √(b n))) l
      (𝓝 (stdCDF ((c + r - 1 * t) / √1))) :=
    (continuous_stdCDF.tendsto _).comp
      ((tendsto_const_nhds.sub (hb.mul_const t)).div hs hs1)
  have h2 : Tendsto (fun n => stdCDF ((c - r - b n * t) / √(b n))) l
      (𝓝 (stdCDF ((c - r - 1 * t) / √1))) :=
    (continuous_stdCDF.tendsto _).comp
      ((tendsto_const_nhds.sub (hb.mul_const t)).div hs hs1)
  exact (tendsto_const_nhds.sub (hb.mul_const _)).sub
    (((hb.mul_const _).div_const _).mul ((h1.sub h2).sub tendsto_const_nhds))

private theorem tendsto_shrink : Tendsto (fun n : ℕ => ((shrink (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := by
  have h1 : ∀ n : ℕ, ((shrink (n + 1) : ℝ≥0) : ℝ) = 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := fun n => by
    have h := one_sub_shrink ((n : ℝ≥0) + 1)
    push_cast at h ⊢
    rw [add_comm (1 : ℝ) ((n : ℝ) + 1)] at h
    linarith
  simp_rw [h1]
  have h2 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) 1).2
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2

 
theorem lintegral_slack_one_eq_zero {R₀ : Measure Ω} [IsProbabilityMeasure R₀] {T : Ω → ℝ}
    {C r : Ω → ℝ → ℝ} (hT : Measurable T) (hlaw : R₀.map T = gaussianReal 0 1)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ ω u, 0 ≤ r ω u)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    (hwidth : ∀ h,
      ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u ^ 2)) ∂(shiftLaw R₀ T h) ≤ 1) :
    ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (slack 1 (T ω) (C ω u) (r ω u) (centralQuantile u))) ∂R₀ = 0 := by
  have hb0 : ∀ n : ℕ, shrink ((n : ℝ≥0) + 1) ≠ 0 := fun n => shrink_ne_zero (by positivity)
  have hmeas : ∀ n : ℕ, Measurable fun p : Ω × ℝ => ENNReal.ofReal
      (slack (shrink (n + 1)) (shrink (n + 1) * T p.1) (C p.1 p.2) (r p.1 p.2)
        (centralQuantile p.2)) := fun n =>
    (measurable_slack hT hC hr hr0 (hb0 n)).ennreal_ofReal
  have hmeas1 : Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (slack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) := by
    have h := (measurable_slack hT hC hr hr0 one_ne_zero).ennreal_ofReal
    simpa using h
  have hfatou := lintegral_liminf_le (μ := R₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
    (u := atTop) hmeas
  have hlimpt : ∀ p : Ω × ℝ, liminf (fun n : ℕ => ENNReal.ofReal
      (slack (shrink (n + 1)) (shrink (n + 1) * T p.1) (C p.1 p.2) (r p.1 p.2)
        (centralQuantile p.2))) atTop
      = ENNReal.ofReal (slack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) :=
    fun p => (ENNReal.tendsto_ofReal
      (tendsto_slack hb0 tendsto_shrink _ _ _ (hr0 p.1 p.2))).liminf_eq
  have hbound : ∀ n : ℕ, ∫⁻ p, ENNReal.ofReal
      (slack (shrink (n + 1)) (shrink (n + 1) * T p.1) (C p.1 p.2) (r p.1 p.2)
        (centralQuantile p.2)) ∂(R₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
      ≤ ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1)) := fun n => by
    rw [lintegral_prod _ (hmeas n).aemeasurable]
    exact lintegral_lintegral_slack_le hT hlaw hC hr hr0 hcov hwidth (by positivity)
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1))) atTop
      (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_shrink).sqrt
    simpa using h
  simp_rw [hlimpt] at hfatou
  rw [lintegral_prod _ hmeas1.aemeasurable] at hfatou
  refine le_antisymm (hfatou.trans ?_) zero_le
  calc _ ≤ liminf (fun n : ℕ => ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1))) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = 0 := hzero.liminf_eq

 
theorem interval_uniqueness {R₀ : Measure Ω} [IsProbabilityMeasure R₀] {T : Ω → ℝ}
    {C r : Ω → ℝ → ℝ} (hT : Measurable T) (hlaw : R₀.map T = gaussianReal 0 1)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ ω u, 0 ≤ r ω u)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    (hwidth : ∀ h,
      ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u ^ 2)) ∂(shiftLaw R₀ T h) ≤ 1) :
    ∀ᵐ ω ∂R₀, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      C ω u = T ω ∧ r ω u = centralQuantile u := by
  have hmeas1 : Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (slack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) := by
    have h := (measurable_slack hT hC hr hr0 one_ne_zero).ennreal_ofReal
    simpa using h
  have hint := lintegral_slack_one_eq_zero hT hlaw hC hr hr0 hcov hwidth
  rw [← lintegral_prod (f := fun p : Ω × ℝ =>
      ENNReal.ofReal (slack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)))
      hmeas1.aemeasurable, lintegral_eq_zero_iff hmeas1] at hint
  filter_upwards [Measure.ae_ae_of_ae_prod hint] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
  have hq := centralQuantile_pos hu2
  have h0 : slack 1 (T ω) (C ω u) (r ω u) (centralQuantile u) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 hu1)
      (slack_nonneg (T ω) (C ω u) one_ne_zero (hr0 ω u) hq)
  have h1 := (slack_eq_zero_iff (T ω) (C ω u) one_ne_zero (hr0 ω u) hq).1 h0
  simpa using h1




theorem gaussian_interval_uniqueness {𝒰 : Type*} [MeasurableSpace 𝒰] {R : ℝ → Measure Ω}
    {T : Ω → ℝ} {U : Ω → 𝒰} (hT : Measurable T) (hU : Measurable U)
    (hlaw : (R 0).map T = gaussianReal 0 1)
    (hdens : ∀ h, R h
      = (R 0).withDensity fun ω => ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)))
    {C r : ℝ × 𝒰 → ℝ → ℝ} (hC : Measurable (Function.uncurry C))
    (hr : Measurable (Function.uncurry r)) (hr0 : ∀ x, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ r x u)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      u ≤ (R h).real {ω | |C (T ω, U ω) u - h| ≤ r (T ω, U ω) u})
    (hwidth : ∀ h, ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r (T ω, U ω) u ^ 2)) ∂(R h) ≤ 1) :
    ∀ h, ∀ᵐ ω ∂(R h), ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      C (T ω, U ω) u = T ω ∧ r (T ω, U ω) u = normalQuantile ((1 + u) / 2) := by
  have hR : ∀ h, R h = shiftLaw (R 0) T h := hdens
  have hprob : IsProbabilityMeasure (R 0) := by
    constructor
    have h1 : (R 0).map T univ = 1 := by
      rw [hlaw]
      exact measure_univ
    rwa [Measure.map_apply hT MeasurableSet.univ, preimage_univ] at h1
  have hTU : Measurable fun p : Ω × ℝ => ((T p.1, U p.1), p.2) :=
    ((hT.comp measurable_fst).prodMk (hU.comp measurable_fst)).prodMk measurable_snd
  have hmain := interval_uniqueness (R₀ := R 0) (T := T)
    (C := fun ω u => C (T ω, U ω) u) (r := fun ω u => |r (T ω, U ω) u|) hT hlaw
    (hC.comp hTU) (continuous_abs.measurable.comp (hr.comp hTU)) (fun _ _ => abs_nonneg _)
    (fun h => by
      have hp : IsProbabilityMeasure (shiftLaw (R 0) T h) :=
        isProbabilityMeasure_shiftLaw hT hlaw h
      filter_upwards [hcov h, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
      rw [hR h] at hu1
      have h2 : ∀ ω, |r (T ω, U ω) u| = r (T ω, U ω) u := fun ω => abs_of_nonneg (hr0 _ u hu2)
      simp_rw [h2]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hu1)
    (fun h => by
      rw [← hR h]
      simpa only [sq_abs] using hwidth h)
  intro h
  rw [hR h]
  refine (withDensity_absolutelyContinuous (R 0) _).ae_le ?_
  filter_upwards [hmain] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
  rw [abs_of_nonneg (hr0 _ u hu2)] at hu1
  exact hu1

end CovarianceLoss.GaussianInterval
