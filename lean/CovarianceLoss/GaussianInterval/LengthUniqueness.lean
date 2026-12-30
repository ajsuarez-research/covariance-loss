import CovarianceLoss.GaussianInterval.Uniqueness











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

section Tangent

 
theorem strictConcaveOn_stdCDF : StrictConcaveOn ℝ (Ici 0) stdCDF := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) continuous_stdCDF.continuousOn ?_
  rw [interior_Ici]
  intro s hs t _ hst
  rw [(hasDerivAt_stdCDF s).deriv, (hasDerivAt_stdCDF t).deriv]
  exact stdPDF_lt_of_sq_lt (pow_lt_pow_left₀ hst (mem_Ioi.1 hs).le two_ne_zero)

theorem stdCDF_lt_tangent {q ρ : ℝ} (hq : 0 < q) (hρ : 0 ≤ ρ) (hne : ρ ≠ q) :
    stdCDF ρ < stdCDF q + stdPDF q * (ρ - q) := by
  have hd := hasDerivAt_stdCDF q
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := strictConcaveOn_stdCDF.lt_slope_of_hasDerivAt (mem_Ici.2 hρ) (mem_Ici.2 hq.le) h hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at h1
    linarith
  · have h1 := strictConcaveOn_stdCDF.slope_lt_of_hasDerivAt (mem_Ici.2 hq.le) (mem_Ici.2 hρ) h hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at h1
    linarith

theorem stdCDF_le_tangent {q ρ : ℝ} (hq : 0 < q) (hρ : 0 ≤ ρ) :
    stdCDF ρ ≤ stdCDF q + stdPDF q * (ρ - q) := by
  by_cases h : ρ = q
  · simp [h]
  · exact (stdCDF_lt_tangent hq hρ h).le



noncomputable def lengthSlack (b : ℝ≥0) (m c r q : ℝ) : ℝ :=
  r - √b * q
    - √b / (2 * stdPDF q) * ((gaussianReal m b).real (Icc (c - r) (c + r)) - (2 * stdCDF q - 1))

private theorem lengthSlack_eq (b : ℝ≥0) (hb : b ≠ 0) (m c r q : ℝ) :
    lengthSlack b m c r q = √b / (2 * stdPDF q) *
      (2 * (stdCDF q + stdPDF q * (r / √b - q)) - 1
        - (gaussianReal m b).real (Icc (c - r) (c + r))) := by
  have hb' : √(b : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hb)).ne'
  have hφ := (stdPDF_pos q).ne'
  rw [lengthSlack]
  field_simp
  ring

theorem lengthSlack_nonneg (m c : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    0 ≤ lengthSlack b m c r q := by
  have hb' : 0 < √(b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hb)
  have hφ := stdPDF_pos q
  rw [lengthSlack_eq b hb]
  refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
  linarith [gaussianReal_real_Icc_le m c hb hr, stdCDF_le_tangent hq (div_nonneg hr hb'.le)]

 
theorem lengthSlack_eq_zero_iff (m c : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {r q : ℝ} (hr : 0 ≤ r)
    (hq : 0 < q) : lengthSlack b m c r q = 0 ↔ c = m ∧ r = √b * q := by
  have hb' : 0 < √(b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hb)
  have hφ := stdPDF_pos q
  have hk : √(b : ℝ) / (2 * stdPDF q) ≠ 0 := by positivity
  have hρ : 0 ≤ r / √(b : ℝ) := div_nonneg hr hb'.le
  have h1 := gaussianReal_real_Icc_le m c hb hr
  have h2 := stdCDF_le_tangent hq hρ
  rw [lengthSlack_eq b hb, mul_eq_zero, or_iff_right hk, sub_eq_zero]
  constructor
  · intro h
    have h3 : r / √(b : ℝ) = q := by
      by_contra hne
      linarith [stdCDF_lt_tangent hq hρ hne]
    have h4 : r = √b * q := by rw [← h3, mul_div_cancel₀ _ hb'.ne']
    refine ⟨?_, h4⟩
    rcases (gaussianReal_real_Icc_eq_iff m c hb hr).1 (le_antisymm h1 (by linarith)) with h5 | h5
    · exact h5
    · exact absurd (h4.symm.trans h5) (by positivity)
  · rintro ⟨rfl, h⟩
    have h3 : r / √(b : ℝ) = q := by rw [h, mul_div_cancel_left₀ _ hb'.ne']
    rw [gaussianReal_real_Icc_centered c hb hr, h3]
    ring

theorem lengthSlack_eq_stdCDF {b : ℝ≥0} (hb : b ≠ 0) (m c q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lengthSlack b m c r q = r - √b * q - √b / (2 * stdPDF q)
      * (stdCDF ((c + r - m) / √b) - stdCDF ((c - r - m) / √b) - (2 * stdCDF q - 1)) := by
  rw [lengthSlack, gaussianReal_real_Icc m hb (by linarith)]

end Tangent

variable {Ω : Type*} [MeasurableSpace Ω] {R₀ : Measure Ω} {T : Ω → ℝ} {C r : Ω → ℝ → ℝ}

theorem measurable_lengthSlack (hT : Measurable T) (hC : Measurable (Function.uncurry C))
    (hr : Measurable (Function.uncurry r)) (hr0 : ∀ ω u, 0 ≤ r ω u) {b : ℝ≥0} (hb : b ≠ 0) :
    Measurable fun p : Ω × ℝ =>
      lengthSlack b (b * T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2) := by
  have hC' : Measurable fun p : Ω × ℝ => C p.1 p.2 := hC
  have hr' : Measurable fun p : Ω × ℝ => r p.1 p.2 := hr
  have hq : Measurable fun p : Ω × ℝ => centralQuantile p.2 :=
    measurable_centralQuantile.comp measurable_snd
  have hT' : Measurable fun p : Ω × ℝ => T p.1 := hT.comp measurable_fst
  have hΦ : Measurable stdCDF := continuous_stdCDF.measurable
  have hφ : Measurable stdPDF := continuous_stdPDF.measurable
  simp_rw [lengthSlack_eq_stdCDF hb _ _ _ (hr0 _ _)]
  fun_prop

 
theorem lintegral_lengthSlack_add_le {M : Measure Ω} [IsProbabilityMeasure M] (hT : Measurable T)
    (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
    (hr0 : ∀ ω u, 0 ≤ r ω u) {b : ℝ≥0} (hb : b ≠ 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcov : ENNReal.ofReal u
      ≤ ∫⁻ ω, gaussianReal (b * T ω) b (Icc (C ω u - r ω u) (C ω u + r ω u)) ∂M) :
    ∫⁻ ω, ENNReal.ofReal (lengthSlack b (b * T ω) (C ω u) (r ω u) (centralQuantile u)) ∂M
        + ENNReal.ofReal (√b * centralQuantile u)
      ≤ ∫⁻ ω, ENNReal.ofReal (r ω u) ∂M := by
  have hq := centralQuantile_pos hu
  have hφ := stdPDF_pos (centralQuantile u)
  have hk : 0 ≤ √(b : ℝ) / (2 * stdPDF (centralQuantile u)) := by positivity
  have hslack : Measurable fun ω => ENNReal.ofReal
      (lengthSlack b (b * T ω) (C ω u) (r ω u) (centralQuantile u)) :=
    ((measurable_lengthSlack hT hC hr hr0 hb).comp measurable_prodMk_right).ennreal_ofReal
  have hr2 : Measurable fun ω => ENNReal.ofReal (r ω u) :=
    (hr.comp measurable_prodMk_right).ennreal_ofReal
  have hpt : ∀ ω, ENNReal.ofReal (lengthSlack b (b * T ω) (C ω u) (r ω u) (centralQuantile u))
        + ENNReal.ofReal (√b * centralQuantile u)
        + ENNReal.ofReal (√b / (2 * stdPDF (centralQuantile u)))
          * gaussianReal (b * T ω) b (Icc (C ω u - r ω u) (C ω u + r ω u))
      = ENNReal.ofReal (r ω u)
        + ENNReal.ofReal (√b / (2 * stdPDF (centralQuantile u))) * ENNReal.ofReal u := fun ω => by
    have hs := lengthSlack_nonneg (b * T ω) (C ω u) hb (hr0 ω u) hq
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hk,
      ← ENNReal.ofReal_add hs (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hk measureReal_nonneg),
      ← ENNReal.ofReal_add (hr0 ω u) (mul_nonneg hk hu.1.le)]
    congr 1
    rw [lengthSlack, two_mul_stdCDF_centralQuantile hu]
    ring
  have hint := lintegral_congr (μ := M) hpt
  rw [lintegral_add_left (hslack.add_const _), lintegral_add_left hslack,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one,
    lintegral_add_left hr2, lintegral_const, measure_univ, mul_one] at hint
  have hfin : ENNReal.ofReal (√b / (2 * stdPDF (centralQuantile u)))
      * ENNReal.ofReal u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ENNReal.le_of_add_le_add_right hfin (le_trans ?_ hint.le)
  gcongr

 
theorem lintegral_centralQuantile_ne_top :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u) ≠ ∞ := by
  have h1 : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u) ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, (1 + ENNReal.ofReal (centralQuantile u ^ 2)) := by
    refine lintegral_mono fun u => ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (centralQuantile u - 1)])
  refine (h1.trans_lt ?_).ne
  rw [lintegral_add_left measurable_const, lintegral_sq_centralQuantile, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  simp

section Width

variable [IsProbabilityMeasure R₀] (hT : Measurable T) (hlaw : R₀.map T = gaussianReal 0 1)
  (hC : Measurable (Function.uncurry C)) (hr : Measurable (Function.uncurry r))
  (hr0 : ∀ ω u, 0 ≤ r ω u)
  (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
    ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
  (hwidth : ∀ᵐ ω ∂R₀, ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u) ≤
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u))

include hT hlaw hC hr hr0 hcov hwidth

theorem lintegral_lintegral_lengthSlack_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (lengthSlack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u))) ∂R₀
      ≤ ENNReal.ofReal √(1 - shrink v) *
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u) := by
  set Q := ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u) with hQ
  have hQt : Q ≠ ∞ := lintegral_centralQuantile_ne_top
  have hb := shrink_ne_zero hv
  have hbpos := shrink_pos hv
  have hb1 : 0 < 1 - ((shrink v : ℝ≥0) : ℝ) := by linarith [shrink_lt_one v]
  have hprob : IsProbabilityMeasure (mixedLaw R₀ T (shrink v)) :=
    isProbabilityMeasure_mixedLaw hT hlaw hv
  have hslack : Measurable fun p : Ω × ℝ => ENNReal.ofReal
      (lengthSlack (shrink v) (shrink v * T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) :=
    (measurable_lengthSlack hT hC hr hr0 hb).ennreal_ofReal
  have hr1 : Measurable fun p : Ω × ℝ => ENNReal.ofReal (r p.1 p.2) := hr.ennreal_ofReal
  have hq1 : Measurable fun u => ENNReal.ofReal (√(shrink v) * centralQuantile u) :=
    (measurable_centralQuantile.const_mul _).ennreal_ofReal
  have hlevel : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∫⁻ ω, ENNReal.ofReal
          (lengthSlack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u))
            ∂(mixedLaw R₀ T (shrink v))
          + ENNReal.ofReal (√(shrink v) * centralQuantile u)
        ≤ ∫⁻ ω, ENNReal.ofReal (r ω u) ∂(mixedLaw R₀ T (shrink v)) := by
    filter_upwards [ae_le_lintegral_mass hT hC hr hcov hv, ae_restrict_mem measurableSet_Ioo]
      with u hu1 hu2
    exact lintegral_lengthSlack_add_le hT hC hr hr0 hb hu2 hu1
  have hwidthM : ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u))
      ∂(mixedLaw R₀ T (shrink v)) ≤ Q := by
    have hac : mixedLaw R₀ T (shrink v) ≪ R₀ := withDensity_absolutelyContinuous _ _
    calc _ ≤ ∫⁻ _, Q ∂(mixedLaw R₀ T (shrink v)) := lintegral_mono_ae (hac.ae_le hwidth)
      _ = Q := by simp
  have hquant : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (√(shrink v) * centralQuantile u)
      = ENNReal.ofReal √(shrink v) * Q := by
    simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum : ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (lengthSlack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u)))
          ∂(mixedLaw R₀ T (shrink v)) + ENNReal.ofReal √(shrink v) * Q ≤ Q := by
    rw [lintegral_lintegral_swap hslack.aemeasurable, ← hquant, ← lintegral_add_right _ hq1]
    refine (lintegral_mono_ae hlevel).trans ?_
    rw [← lintegral_lintegral_swap hr1.aemeasurable]
    exact hwidthM
  have hle : ENNReal.ofReal (1 - shrink v) * Q + ENNReal.ofReal √(shrink v) * Q ≥ Q := by
    rw [← add_mul, ← ENNReal.ofReal_add hb1.le (Real.sqrt_nonneg _)]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((shrink v : ℝ≥0) : ℝ) ≤ √(shrink v) :=
      Real.le_sqrt_of_sq_le (by nlinarith [shrink_lt_one v])
    linarith
  have hM : ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
      (lengthSlack (shrink v) (shrink v * T ω) (C ω u) (r ω u) (centralQuantile u)))
        ∂(mixedLaw R₀ T (shrink v)) ≤ ENNReal.ofReal (1 - shrink v) * Q :=
    ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQt)
      (hsum.trans hle)
  have h1 := (lintegral_le_mixedLaw R₀ hT (shrink v) hslack.lintegral_prod_right').trans hM
  have h2 : ENNReal.ofReal (1 - shrink v)
      = ENNReal.ofReal √(1 - shrink v) * ENNReal.ofReal √(1 - shrink v) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hb1.le]
  rw [h2, mul_assoc] at h1
  have h3 : ENNReal.ofReal √(1 - shrink v) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 hb1
  exact (ENNReal.mul_le_mul_iff_right h3 ENNReal.ofReal_ne_top).1 h1

end Width

theorem tendsto_lengthSlack {ι : Type*} {l : Filter ι} {b : ι → ℝ≥0} (hb0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n => ((b n : ℝ≥0) : ℝ)) l (𝓝 1)) (t c q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => lengthSlack (b n) (b n * t) c r q) l (𝓝 (lengthSlack 1 t c r q)) := by
  have hlim : lengthSlack 1 t c r q = r - √1 * q - √1 / (2 * stdPDF q)
      * (stdCDF ((c + r - 1 * t) / √1) - stdCDF ((c - r - 1 * t) / √1)
        - (2 * stdCDF q - 1)) := by
    rw [lengthSlack_eq_stdCDF one_ne_zero t c q hr]
    simp
  rw [hlim]
  simp_rw [lengthSlack_eq_stdCDF (hb0 _) _ c q hr]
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
  exact (tendsto_const_nhds.sub (hs.mul_const _)).sub
    ((hs.div_const _).mul ((h1.sub h2).sub tendsto_const_nhds))

private theorem tendsto_shrink_succ :
    Tendsto (fun n : ℕ => ((shrink (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := by
  have h1 : ∀ n : ℕ, ((shrink (n + 1) : ℝ≥0) : ℝ) = 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := fun n => by
    have h := one_sub_shrink ((n : ℝ≥0) + 1)
    push_cast at h ⊢
    rw [add_comm (1 : ℝ) ((n : ℝ) + 1)] at h
    linarith
  simp_rw [h1]
  have h2 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) 1).2
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2




theorem interval_uniqueness_of_length [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) (hC : Measurable (Function.uncurry C))
    (hr : Measurable (Function.uncurry r)) (hr0 : ∀ ω u, 0 ≤ r ω u)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    (hwidth : ∀ᵐ ω ∂R₀, ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ω u) ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u)) :
    ∀ᵐ ω ∂R₀, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      C ω u = T ω ∧ r ω u = centralQuantile u := by
  have hb0 : ∀ n : ℕ, shrink ((n : ℝ≥0) + 1) ≠ 0 := fun n => shrink_ne_zero (by positivity)
  have hmeas : ∀ n : ℕ, Measurable fun p : Ω × ℝ => ENNReal.ofReal
      (lengthSlack (shrink (n + 1)) (shrink (n + 1) * T p.1) (C p.1 p.2) (r p.1 p.2)
        (centralQuantile p.2)) := fun n =>
    (measurable_lengthSlack hT hC hr hr0 (hb0 n)).ennreal_ofReal
  have hmeas1 : Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (lengthSlack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) := by
    have h := (measurable_lengthSlack hT hC hr hr0 one_ne_zero).ennreal_ofReal
    simpa using h
  have hfatou := lintegral_liminf_le (μ := R₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
    (u := atTop) hmeas
  have hlimpt : ∀ p : Ω × ℝ, liminf (fun n : ℕ => ENNReal.ofReal
      (lengthSlack (shrink (n + 1)) (shrink (n + 1) * T p.1) (C p.1 p.2) (r p.1 p.2)
        (centralQuantile p.2))) atTop
      = ENNReal.ofReal (lengthSlack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2)) :=
    fun p => (ENNReal.tendsto_ofReal
      (tendsto_lengthSlack hb0 tendsto_shrink_succ _ _ _ (hr0 p.1 p.2))).liminf_eq
  have hbound : ∀ n : ℕ, ∫⁻ p, ENNReal.ofReal
      (lengthSlack (shrink (n + 1)) (shrink (n + 1) * T p.1) (C p.1 p.2) (r p.1 p.2)
        (centralQuantile p.2)) ∂(R₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
      ≤ ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1)) *
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u) := fun n => by
    rw [lintegral_prod _ (hmeas n).aemeasurable]
    exact lintegral_lintegral_lengthSlack_le hT hlaw hC hr hr0 hcov hwidth (by positivity)
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal √(1 - shrink ((n : ℝ≥0) + 1)) *
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (centralQuantile u)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_shrink_succ).sqrt
    rw [sub_self, Real.sqrt_zero, ENNReal.ofReal_zero] at h
    have h2 := ENNReal.Tendsto.mul_const h (Or.inr lintegral_centralQuantile_ne_top)
    rwa [zero_mul] at h2
  simp_rw [hlimpt] at hfatou
  have hint : ∫⁻ p, ENNReal.ofReal
      (lengthSlack 1 (T p.1) (C p.1 p.2) (r p.1 p.2) (centralQuantile p.2))
        ∂(R₀.prod (volume.restrict (Ioo (0 : ℝ) 1))) = 0 :=
    le_antisymm (hfatou.trans ((liminf_le_liminf (Eventually.of_forall hbound)).trans
      hzero.liminf_eq.le)) zero_le
  rw [lintegral_eq_zero_iff hmeas1] at hint
  filter_upwards [Measure.ae_ae_of_ae_prod hint] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
  have hq := centralQuantile_pos hu2
  have h0 : lengthSlack 1 (T ω) (C ω u) (r ω u) (centralQuantile u) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 hu1)
      (lengthSlack_nonneg (T ω) (C ω u) one_ne_zero (hr0 ω u) hq)
  have h1 := (lengthSlack_eq_zero_iff (T ω) (C ω u) one_ne_zero (hr0 ω u) hq).1 h0
  simpa using h1

 
theorem shiftLaw_central_interval (hT : Measurable T) (hlaw : R₀.map T = gaussianReal 0 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (h : ℝ) :
    shiftLaw R₀ T h {ω | |T ω - h| ≤ centralQuantile u} = ENNReal.ofReal u := by
  have h1 : {ω | |T ω - h| ≤ centralQuantile u} =
      T ⁻¹' Icc (h - centralQuantile u) (h + centralQuantile u) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  rw [h1, ← Measure.map_apply hT measurableSet_Icc, map_shiftLaw hT hlaw, ← ofReal_measureReal,
    gaussianReal_real_Icc_centered h one_ne_zero (centralQuantile_pos hu).le]
  congr 1
  simpa using two_mul_stdCDF_centralQuantile hu



theorem interval_uniqueness_of_high_levels [IsProbabilityMeasure R₀] (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) (hC : Measurable (Function.uncurry C))
    (hr : Measurable (Function.uncurry r)) (hr0 : ∀ ω u, 0 ≤ r ω u) {u₀ : ℝ} (hu₀ : 0 ≤ u₀)
    (hu₁ : u₀ < 1)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)),
      ENNReal.ofReal u ≤ shiftLaw R₀ T h {ω | |C ω u - h| ≤ r ω u})
    (hwidth : ∀ᵐ ω ∂R₀, ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (r ω u) ≤
      ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u)) :
    ∀ᵐ ω ∂R₀, ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)),
      C ω u = T ω ∧ r ω u = centralQuantile u := by
  have hsplit (f : ℝ → ℝ≥0∞) : ∫⁻ u in Ioo (0 : ℝ) 1, f u =
      (∫⁻ u in Ioc 0 u₀, f u) + ∫⁻ u in Ioo u₀ 1, f u := by
    rw [← Ioc_union_Ioo_eq_Ioo hu₀ hu₁]
    exact lintegral_union measurableSet_Ioo (disjoint_left.2 fun u (h1 : u ∈ Ioc 0 u₀)
      (h2 : u ∈ Ioo u₀ 1) => absurd h1.2 (not_le.2 h2.1))
  have hset : MeasurableSet {p : Ω × ℝ | u₀ < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  obtain ⟨C', hC', hCh, hCl⟩ : ∃ C' : Ω → ℝ → ℝ, Measurable (Function.uncurry C') ∧
      (∀ ω u, u₀ < u → C' ω u = C ω u) ∧ ∀ ω u, u ≤ u₀ → C' ω u = T ω :=
    ⟨fun ω u => if u₀ < u then C ω u else T ω,
      Measurable.ite hset hC (hT.comp measurable_fst), fun ω u h => ite_eq_left h,
        fun ω u h => ite_eq_right (not_lt.2 h)⟩
  obtain ⟨r', hr', hrh, hrl⟩ : ∃ r' : Ω → ℝ → ℝ, Measurable (Function.uncurry r') ∧
      (∀ ω u, u₀ < u → r' ω u = r ω u) ∧ ∀ ω u, u ≤ u₀ → r' ω u = |centralQuantile u| :=
    ⟨fun ω u => if u₀ < u then r ω u else |centralQuantile u|,
      Measurable.ite hset hr (continuous_abs.measurable.comp
        (measurable_centralQuantile.comp measurable_snd)), fun ω u h => ite_eq_left h,
          fun ω u h => ite_eq_right (not_lt.2 h)⟩
  have hmain := interval_uniqueness_of_length (R₀ := R₀) hT hlaw hC' hr'
    (fun ω u => by
      rcases lt_or_ge u₀ u with h | h
      · rw [hrh ω u h]
        exact hr0 ω u
      · rw [hrl ω u h]
        exact abs_nonneg _)
    (fun h => by
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (hcov h)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioo] with u h2 hu
      rcases lt_or_ge u₀ u with h3 | h3
      · simp_rw [hCh _ u h3, hrh _ u h3]
        exact h2 ⟨h3, hu.2⟩
      · simp_rw [hCl _ u h3, hrl _ u h3, abs_of_pos (centralQuantile_pos hu)]
        exact (shiftLaw_central_interval hT hlaw hu h).ge)
    (by
      filter_upwards [hwidth] with ω hω
      have h1 : ∫⁻ u in Ioc 0 u₀, ENNReal.ofReal (r' ω u) =
          ∫⁻ u in Ioc 0 u₀, ENNReal.ofReal (centralQuantile u) :=
        setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
          simp only [hrl ω u hu.2, abs_of_pos (centralQuantile_pos ⟨hu.1, hu.2.trans_lt hu₁⟩)]
      have h2 : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (r' ω u) =
          ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (r ω u) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u hu => by simp only [hrh ω u hu.1]
      rw [hsplit, hsplit, h1, h2]
      exact add_le_add le_rfl hω)
  filter_upwards [hmain] with ω hω
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hu₀) hω,
    ae_restrict_mem measurableSet_Ioo] with u h1 hu
  rwa [hCh ω u hu.1, hrh ω u hu.1] at h1

end CovarianceLoss.GaussianInterval
