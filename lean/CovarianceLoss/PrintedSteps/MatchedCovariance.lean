import CovarianceLoss.GaussianInterval.FiniteCoverage
import CovarianceLoss.HorizonFactors
import CovarianceLoss.HorizonIdentityUpdates
import CovarianceLoss.PrintedSteps.MidpointTransport
import Mathlib.MeasureTheory.Function.EssSup























namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

universe u

section Draw

variable {E : Type*} [MeasurableSpace E] {s : ℝ} (hs : 0 < s) (q : Measure E)
  [IsProbabilityMeasure q] {f : E → ℝ} {B c : ℝ}



theorem stickLaw_real_gt_pos {A : Set E} (hA : MeasurableSet A) (h0 : q A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : 0 < stickLaw s hs q {p | 1 - ε < (p : Measure E).real A} := by
  have hm : Measurable fun p : ProbabilityMeasure E => (evaluation E p).real A :=
    ((evaluation E).measurable_coe hA).ennreal_toReal
  have h1 : stickLaw s hs q {p | 1 - ε < (p : Measure E).real A} =
      (stickLaw s hs q).map (fun p => (evaluation E p).real A) (Ioi (1 - ε)) := by
    rw [Measure.map_apply hm measurableSet_Ioi]
    rfl
  have h2 : q.real A ≠ 0 := fun h => h0 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
  rw [h1, stickLaw_beta hs q A hA, ite_eq_right h2]
  split_ifs with h3
  · rw [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_mem (by simpa using hε)]
    exact one_pos
  · have h4 : 0 < q.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h2)
    have h5 : q.real A < 1 := lt_of_le_of_ne measureReal_le_one h3
    have h6 : 0 < min ε 1 := lt_min hε one_pos
    have h7 : min ε 1 ≤ 1 := min_le_right _ _
    have h8 : min ε 1 ≤ ε := min_le_left _ _
    exact (betaMeasure_Ioc_pos (mul_pos hs h4) (mul_pos hs (sub_pos.2 h5))
      (u := 1 - min ε 1 / 2) (y := 1 - ε) ⟨by linarith, by linarith⟩ (by linarith)).trans_le
        (measure_mono fun z hz => hz.1)



theorem stickLaw_integral_gt_pos (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hc : c < essSup f q) : 0 < stickLaw s hs q {p | c < ∫ y, f y ∂(p : Measure E)} := by
  obtain ⟨δ, hδ, hM⟩ : ∃ δ, 0 < δ ∧ essSup f q = c + 2 * δ :=
    ⟨(essSup f q - c) / 2, by linarith, by ring⟩
  have hA : MeasurableSet {y | c + δ ≤ f y} := measurableSet_le measurable_const hf
  have h0 : q {y | c + δ ≤ f y} ≠ 0 := by
    have h1 : ∃ᶠ y in ae q, c + δ < f y := by
      refine frequently_lt_of_lt_limsup
        (isBoundedUnder_of ⟨-B, fun y => (abs_le.1 (hB y)).1⟩).isCoboundedUnder_le ?_
      change c + δ < essSup f q
      linarith
    exact fun h2 => (frequently_ae_iff.1 h1)
      (measure_mono_null (fun y (hy : c + δ < f y) => show c + δ ≤ f y from hy.le) h2)
  obtain ⟨L, hL⟩ : ∃ L, L = c + δ + B := ⟨_, rfl⟩
  have hε : 0 < δ / (|L| + 1) := by positivity
  refine (stickLaw_real_gt_pos hs q hA h0 hε).trans_le (measure_mono fun p hp => ?_)
  obtain ⟨W, hW⟩ : ∃ W, W = (p : Measure E).real {y | c + δ ≤ f y} := ⟨_, rfl⟩
  have hp' : 1 - δ / (|L| + 1) < W := hW ▸ hp
  have hW1 : W ≤ 1 := hW ▸ measureReal_le_one
  have h3 : -B + L * W ≤ ∫ y, f y ∂(p : Measure E) := by
    have hi : Integrable (fun y => L * {y | c + δ ≤ f y}.indicator (1 : E → ℝ) y)
        (p : Measure E) := ((integrable_const (1 : ℝ)).indicator hA).const_mul L
    have h4 : ∫ y, (-B + L * {y | c + δ ≤ f y}.indicator (1 : E → ℝ) y) ∂(p : Measure E) =
        -B + L * W := by
      rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_indicator_one hA, hW]
    rw [← h4]
    refine integral_mono ((integrable_const _).add hi)
      (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)) fun y => ?_
    by_cases h5 : c + δ ≤ f y
    · have h6 : {y | c + δ ≤ f y}.indicator (1 : E → ℝ) y = 1 := indicator_of_mem h5 _
      simp only [h6]
      linarith
    · have h6 : {y | c + δ ≤ f y}.indicator (1 : E → ℝ) y = 0 := indicator_of_notMem h5 _
      simp only [h6]
      linarith [(abs_le.1 (hB y)).1]
  have h7 : L * (1 - W) < δ := by
    have h8 : δ / (|L| + 1) * (|L| + 1) = δ := div_mul_cancel₀ _ (by positivity)
    have h9 : 0 < δ / (|L| + 1) := hε
    nlinarith [le_abs_self L, abs_nonneg L, sub_nonneg.2 hW1,
      mul_le_mul_of_nonneg_right (le_abs_self L) (sub_nonneg.2 hW1)]
  change c < ∫ y, f y ∂(p : Measure E)
  nlinarith



theorem integral_lt_essSup (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hne : ¬ ∃ d : ℝ, f =ᵐ[q] fun _ => d) : ∫ y, f y ∂q < essSup f q := by
  have hi : Integrable f q := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : f ≤ᵐ[q] fun _ => essSup f q :=
    ae_le_essSup (isBoundedUnder_of ⟨B, fun y => (abs_le.1 (hB y)).2⟩)
  have h2 : ∫ _, essSup f q ∂q = essSup f q := by
    rw [integral_const, probReal_univ, one_smul]
  refine lt_of_le_of_ne (h2 ▸ integral_mono_ae hi (integrable_const _) h1) fun h3 =>
    hne ⟨essSup f q, ?_⟩
  exact (integral_eq_iff_of_ae_le hi (integrable_const _) h1).1 (h3.trans h2.symm)

end Draw

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]



theorem lintegral_sq_excess_le_transport {μ ν : Measure H} {u : H} (hu : ‖u‖ ≤ 1) {c : ℝ}
    (hμ : ∀ᵐ z ∂μ, ⟪u, z⟫ ≤ c) :
    ∫⁻ z, ENNReal.ofReal (max (⟪u, z⟫ - c) 0 ^ 2) ∂ν ≤ quadraticTransportSq μ ν := by
  refine le_iInf fun π => le_iInf fun _ => le_iInf fun h1 => le_iInf fun h2 => ?_
  have hg : Measurable fun z : H => ENNReal.ofReal (max (⟪u, z⟫ - c) 0 ^ 2) := by fun_prop
  rw [← h2, lintegral_map hg measurable_snd]
  have h3 : ∀ᵐ z ∂π, ⟪u, z.1⟫ ≤ c := ae_of_ae_map measurable_fst.aemeasurable (h1.symm ▸ hμ)
  refine lintegral_mono_ae (h3.mono fun z hz => ?_)
  rw [Agreement.Probability.edist_sq_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2)
  have h4 : ⟪u, z.2 - z.1⟫ ≤ ‖z.2 - z.1‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  rw [inner_sub_right] at h4
  rw [norm_sub_rev]
  linarith

omit [MeasurableSpace H] [BorelSpace H] in
 
theorem exists_unit_not_ae_const [CompleteSpace H] {E : Type*} [MeasurableSpace E] {q : Measure E}
    [IsProbabilityMeasure q] {Φ : E → H} (hi : Integrable Φ q)
    (hne : ¬ ∃ d : H, Φ =ᵐ[q] fun _ => d) :
    ∃ u : H, ‖u‖ = 1 ∧ ¬ ∃ d : ℝ, (fun y => ⟪u, Φ y⟫) =ᵐ[q] fun _ => d := by
  by_contra h
  push Not at h
  refine hne ⟨∫ y, Φ y ∂q, ?_⟩
  have h1 : (fun y => Φ y - ∫ z, Φ z ∂q) =ᵐ[q] 0 := by
    refine ae_eq_zero_of_forall_inner (𝕜 := ℝ) fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · exact ae_of_all _ fun y => inner_zero_left _
    obtain ⟨d, hd⟩ := h (‖w‖⁻¹ • w) (norm_smul_inv_norm hw)
    have h2 : d = ⟪‖w‖⁻¹ • w, ∫ z, Φ z ∂q⟫ := by
      rw [← integral_inner hi, integral_congr_ae hd, integral_const, probReal_univ, one_smul]
    filter_upwards [hd] with y hy
    have h3 : ⟪‖w‖⁻¹ • w, Φ y - ∫ z, Φ z ∂q⟫ = 0 := by
      rw [inner_sub_right, hy, h2, sub_self]
    rw [real_inner_smul_left] at h3
    exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hw))
  filter_upwards [h1] with y hy
  exact sub_eq_zero.1 hy

end Hilbert

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {B : ℝ}

include ha in
 
theorem ae_rowTotal_eq_zero (n k : ℕ) (x : Fin n → E) {A : Set E} (hA : MeasurableSet A)
    (h0 : R.opinion n x A = 0) :
    ∀ᵐ y ∂continuation (R.future n) x, R.rowTotal n k x y A = 0 := by
  have h1 : ∫⁻ z, R.future n k z A ∂(continuation (R.future n) x).map (withStart x k) = 0 := by
    rw [← Measure.bind_apply hA (R.future n k).measurable.aemeasurable,
      R.continuation_forecast_mixture ha n x k, h0]
  have h2 := (lintegral_eq_zero_iff ((R.future n k).measurable_coe hA)).1 h1
  filter_upwards [ae_of_ae_map (measurable_withStart x k).aemeasurable h2] with y hy
  have h3 := congrArg (fun μ : Measure E => μ A) (R.finite_update_sum ha n k x y)
  simp only [add_apply, smul_apply, smul_eq_mul, h0, mul_zero, zero_add] at h3
  have h4 : R.future n k (withStart x k y) A = 0 := hy
  rw [← h3, h4, mul_zero]

include ha in
 
theorem ae_integral_future_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n k : ℕ)
    (x : Fin n → E) {M : ℝ} (hM : ∀ᵐ y ∂R.opinion n x, f y ≤ M) :
    ∀ᵐ y ∂continuation (R.future n) x, ∫ z, f z ∂R.future n k (withStart x k y) ≤
      ∫ z, f z ∂R.opinion n x + k / (a + n + k) * (M - ∫ z, f z ∂R.opinion n x) := by
  have hA : MeasurableSet {z | M < f z} := measurableSet_lt measurable_const hf
  have h0 : R.opinion n x {z | M < f z} = 0 := by
    have h1 := ae_iff.1 hM
    simpa only [not_le] using h1
  filter_upwards [ae_rowTotal_eq_zero R ha n k x hA h0] with y hy
  have hfin : IsFiniteMeasure (R.rowTotal n k x y) :=
    ⟨by rw [R.rowTotal_univ]; exact ENNReal.natCast_lt_top k⟩
  have hi {μ : Measure E} [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 : ∫ z, f z ∂R.rowTotal n k x y ≤ k * M := by
    have h3 : ∀ᵐ z ∂R.rowTotal n k x y, f z ≤ M := by
      rw [ae_iff]
      simpa only [not_le] using hy
    refine (integral_mono_ae hi (integrable_const M) h3).trans (le_of_eq ?_)
    rw [integral_const, measureReal_def, R.rowTotal_univ, ENNReal.toReal_natCast, smul_eq_mul]
  have h4 := congrArg (fun μ : Measure E => ∫ z, f z ∂μ) (R.finite_update_sum ha n k x y)
  have hsn : 0 ≤ a + n := by positivity
  have hb : 0 < a + n + k := by positivity
  simp only [integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top) hi,
    integral_smul_measure, ENNReal.toReal_ofReal hsn, ENNReal.toReal_ofReal hb.le,
    smul_eq_mul] at h4
  rw [← mul_le_mul_iff_right₀ hb, h4, mul_add, ← mul_assoc, mul_div_cancel₀ _ hb.ne']
  linarith

include ha in


theorem ae_integral_horizonMeasure_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n k : ℕ)
    (x : Fin n → E) {t : ℝ} (ht : 0 ≤ t) (hk : t * k ≤ a + n + k) {M : ℝ}
    (hM : ∀ᵐ y ∂R.opinion n x, f y ≤ M) {r : ℝ} (hr : t * (k / (a + n + k)) ≤ r) :
    ∀ᵐ y ∂continuation (R.future n) x, ∫ z, f z ∂R.horizonMeasure n k t x y ≤
      ∫ z, f z ∂R.opinion n x + r * (M - ∫ z, f z ∂R.opinion n x) := by
  have hi {μ : Measure E} [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : ∫ z, f z ∂R.opinion n x ≤ M := by
    have h2 := integral_mono_ae hi (integrable_const M) hM
    rwa [integral_const, probReal_univ, one_smul] at h2
  filter_upwards [ae_integral_future_le R ha hf hB n k x hM] with y hy
  rw [(R.horizonMeasure_integral ha n k ht hk x y hi hi).2, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hy) ht
  have h4 := mul_le_mul_of_nonneg_right hr (sub_nonneg.2 h1)
  linarith

end Rule

section Law

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}



noncomputable def rescaledLaw (Φ : E → H) (n k : ℕ) (t : ℝ) (x : Fin n → E) : Measure H :=
  (continuation (R.future n) x).map fun y => ∫ z, Φ z ∂R.horizonMeasure n k t x y

 
noncomputable def dirichletLaw (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (Φ : E → H) : Measure H :=
  (stickLaw s hs q).map fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [SecondCountableTopology H] in
include ha in
theorem measurable_rescaledFeature (hΦ : StronglyMeasurable Φ) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hk : t * k ≤ a + n + k) (x : Fin n → E) :
    Measurable fun y : ℕ → E => ∫ z, Φ z ∂R.horizonMeasure n k t x y := by
  let κ : Kernel (ℕ → E) E := ⟨fun y => R.horizonMeasure n k t x y,
    (R.measurable_horizonMeasure n k t).comp measurable_prodMk_left⟩
  have : IsMarkovKernel κ := ⟨fun y => R.horizonMeasure_probability ha n k ht hk x y⟩
  exact (hΦ.integral_kernel (κ := κ)).measurable

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [SecondCountableTopology H] in
theorem measurable_dirichletFeature (hΦ : StronglyMeasurable Φ) :
    Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
  (hΦ.integral_kernel (κ := evaluation E)).measurable

include ha in




theorem lintegral_sq_excess_le_rescaled (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n k : ℕ) (x : Fin n → E) {t : ℝ} (ht : 0 ≤ t) (hk : t * k ≤ a + n + k) {u : H}
    (hu : ‖u‖ ≤ 1) {r : ℝ} (hr : t * (k / (a + n + k)) ≤ r) {m M c : ℝ}
    (hm : m = ∫ y, ⟪u, Φ y⟫ ∂R.opinion n x)
    (hM : M = essSup (fun y => ⟪u, Φ y⟫) (R.opinion n x)) (hc : c = m + r * (M - m)) :
    ∫⁻ p : ProbabilityMeasure E, ENNReal.ofReal (max (∫ y, ⟪u, Φ y⟫ ∂(p : Measure E) - c) 0 ^ 2)
        ∂stickLaw (a + n) (by positivity) (R.opinion n x) ≤
      quadraticTransportSq (rescaledLaw R Φ n k t x)
        (dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ) := by
  have hi {μ : Measure E} [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hf : Measurable fun y => ⟪u, Φ y⟫ := (stronglyMeasurable_const.inner (𝕜 := ℝ) hΦ).measurable
  have hfB (y : E) : |⟪u, Φ y⟫| ≤ B :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hb y))
  have h1 : ∀ᵐ z ∂rescaledLaw R Φ n k t x, ⟪u, z⟫ ≤ c := by
    refine (ae_map_iff (measurable_rescaledFeature R ha hΦ n k ht hk x).aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)).2 ?_
    have hMe : ∀ᵐ y ∂R.opinion n x, ⟪u, Φ y⟫ ≤ M := hM ▸ ae_le_essSup
      (isBoundedUnder_of ⟨B, fun y => (abs_le.1 (hfB y)).2⟩)
    filter_upwards [ae_integral_horizonMeasure_le R ha hf hfB n k x ht hk hMe hr] with y hy
    have := R.horizonMeasure_probability ha n k ht hk x y
    rwa [← integral_inner hi, hc, hm]
  refine le_trans (le_of_eq ?_) (lintegral_sq_excess_le_transport hu h1)
  rw [dirichletLaw, lintegral_map (by fun_prop) (measurable_dirichletFeature hΦ)]
  refine lintegral_congr fun p => ?_
  rw [← integral_inner hi]

omit [StandardBorelSpace E] [Nonempty E] in
include ha in


theorem factor_bounds (n : ℕ) {k : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ ({√((a + n + k) / k), √((1 - (n : ℝ) / (n + k))⁻¹)} : Set ℝ)) :
    0 ≤ t ∧ t * k ≤ a + n + k ∧ t * (k / (a + n + k)) ≤ √(k / (a + n + k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2, h3⟩ := horizon_factors ha n k hk
  have h4 := (horizon_exact_weight ha n k hk).1
  rcases ht with rfl | ht
  · exact ⟨Real.sqrt_nonneg _, h3, h4.le⟩
  · rw [mem_singleton_iff, h1] at ht
    subst ht
    refine ⟨Real.sqrt_nonneg _, h2, le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (by linarith) hk'.le)) (by positivity)) h4.le⟩

include ha in





theorem exists_sq_excess_le_transport (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin n → E)
    (hne : ¬ ∃ d : H, Φ =ᵐ[R.opinion n x] fun _ => d) :
    ∃ u : H, ‖u‖ = 1 ∧ ∃ m M c : ℝ, m = ∫ y, ⟪u, Φ y⟫ ∂R.opinion n x ∧
      M = essSup (fun y => ⟪u, Φ y⟫) (R.opinion n x) ∧ c = m + √(k / (a + n + k)) * (M - m) ∧
      m < M ∧ c < M ∧
      0 < ∫⁻ p : ProbabilityMeasure E,
        ENNReal.ofReal (max (∫ y, ⟪u, Φ y⟫ ∂(p : Measure E) - c) 0 ^ 2)
          ∂stickLaw (a + n) (by positivity) (R.opinion n x) ∧
      ∀ t ∈ ({√((a + n + k) / k), √((1 - (n : ℝ) / (n + k))⁻¹)} : Set ℝ),
        ∫⁻ p : ProbabilityMeasure E,
          ENNReal.ofReal (max (∫ y, ⟪u, Φ y⟫ ∂(p : Measure E) - c) 0 ^ 2)
            ∂stickLaw (a + n) (by positivity) (R.opinion n x) ≤
          quadraticTransportSq (rescaledLaw R Φ n k t x)
            (dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ) := by
  have hi : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  obtain ⟨u, hu, hu'⟩ := exists_unit_not_ae_const hi hne
  have hf : Measurable fun y => ⟪u, Φ y⟫ := (stronglyMeasurable_const.inner (𝕜 := ℝ) hΦ).measurable
  have hfB (y : E) : |⟪u, Φ y⟫| ≤ B := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu.le).trans (hb y))
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, ⟪u, Φ y⟫ ∂R.opinion n x := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = essSup (fun y => ⟪u, Φ y⟫) (R.opinion n x) := ⟨_, rfl⟩
  have h1 : m < M := by
    rw [hm, hM]
    exact integral_lt_essSup _ hf hfB hu'
  have h2 := (horizon_exact_weight ha n k hk).2.2
  have h3 : m + √(k / (a + n + k)) * (M - m) < M := by nlinarith
  refine ⟨u, hu, m, M, _, hm, hM, rfl, h1, h3, ?_, fun t ht => ?_⟩
  · have h4 := stickLaw_integral_gt_pos (s := a + n) (by positivity) (R.opinion n x) hf hfB
      (hM ▸ h3)
    rw [← hM] at h4
    have h5 : Measurable fun p : ProbabilityMeasure E => ∫ y, ⟪u, Φ y⟫ ∂(p : Measure E) :=
      measurable_dirichletFeature hf.stronglyMeasurable
    rw [lintegral_pos_iff_support (by fun_prop)]
    refine h4.trans_le (measure_mono fun p hp => ?_)
    exact (ENNReal.ofReal_pos.2 (pow_pos (lt_max_of_lt_left (sub_pos.2 hp)) 2)).ne'
  · obtain ⟨h4, h5, h6⟩ := factor_bounds ha n hk ht
    exact lintegral_sq_excess_le_rescaled R ha hΦ hb n k x h4 h5 hu.le h6 hm hM rfl

include ha in



theorem rescaledLaw_ne_dirichlet (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin n → E)
    (hne : ¬ ∃ d : H, Φ =ᵐ[R.opinion n x] fun _ => d) {t : ℝ}
    (ht : t ∈ ({√((a + n + k) / k), √((1 - (n : ℝ) / (n + k))⁻¹)} : Set ℝ)) :
    0 < wassersteinTwo (rescaledLaw R Φ n k t x)
        (dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ) ∧
      rescaledLaw R Φ n k t x ≠ dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ := by
  obtain ⟨u, _, m, M, c, _, _, _, _, _, h1, h2⟩ :=
    exists_sq_excess_le_transport R ha hΦ hb n hk x hne
  have h3 := h1.trans_le (h2 t ht)
  refine ⟨ENNReal.rpow_pos_of_nonneg h3 (by norm_num), fun h4 => ?_⟩
  have : IsProbabilityMeasure (dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_dirichletFeature hΦ).aemeasurable).2
      inferInstance
  rw [h4, quadraticTransportSq_self] at h3
  exact lt_irrefl _ h3

include ha in



theorem matched_covariance_ne_dirichlet (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin n → E)
    (hD : ∀ i < k, ∀ᵐ z ∂(continuation (R.future n) x).map (withStart x i),
      kernelDeficit (R.future n i z) ((R.futureSmoothing n i).sectR z) Φ = 0)
    (hne : ¬ ∃ d : H, Φ =ᵐ[R.opinion n x] fun _ => d) :
    featureCovariance (continuation (R.future n) x)
        (fun y => ∫ z, Φ z ∂R.horizonMeasure n k √((a + n + k) / k) x y) =
      featureCovariance (stickLaw (a + n) (by positivity) (R.opinion n x))
        (fun p => ∫ y, Φ y ∂(p : Measure E)) ∧
    0 < wassersteinTwo (rescaledLaw R Φ n k √((a + n + k) / k) x)
        (dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  obtain ⟨A, _, hA⟩ := R.horizon_dirichlet_comparison ha n x hΦ hi
  obtain ⟨_, _, h1, h2⟩ := hA k hk
  exact ⟨h1.2 (h2 hD), (rescaledLaw_ne_dirichlet R ha hΦ hb n hk x hne (Or.inl rfl)).1⟩

include ha in
 
theorem identity_updates_ne_dirichlet (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (x : Fin n → E)
    (h : ∀ i < k, ∀ (z : Fin (n + i) → E) y, R.smoothing (n + i) (z, y) = Measure.dirac y)
    (hne : ¬ ∃ d : H, Φ =ᵐ[R.opinion n x] fun _ => d) :
    featureCovariance (continuation (R.future n) x)
        (fun y => ∫ z, Φ z ∂R.horizonMeasure n k √((a + n + k) / k) x y) =
      featureCovariance (stickLaw (a + n) (by positivity) (R.opinion n x))
        (fun p => ∫ y, Φ y ∂(p : Measure E)) ∧
    0 < wassersteinTwo (rescaledLaw R Φ n k √((a + n + k) / k) x)
        (dirichletLaw (a + n) (by positivity) (R.opinion n x) Φ) :=
  matched_covariance_ne_dirichlet R ha hΦ hb n hk x
    (fun i hi => ae_of_all _ fun z => R.horizon_identity_deficit n i Φ hΦ (h i hi) z) hne

end Law

end CovarianceLoss.PrintedSteps
