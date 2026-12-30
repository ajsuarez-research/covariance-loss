import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {E : Type*} [MeasurableSpace E]

 
structure IsBoundedScore (P : Measure E) (g : E → ℝ) (B : ℝ) : Prop where
  measurable : Measurable g
  bound : ∀ x, |g x| ≤ B
  mean : ∫ x, g x ∂P = 0
  second : ∫ x, g x ^ 2 ∂P = 1

 
noncomputable def scoreTilt (P : Measure E) (g : E → ℝ) (c : ℝ) : Measure E :=
  P.withDensity fun x => ENNReal.ofReal (1 + c * g x)

 
noncomputable def localTilt (P : Measure E) (g : E → ℝ) (n : ℕ) (h : ℝ) : Measure E :=
  scoreTilt P g (h * (√n)⁻¹)

variable {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ} {B c : ℝ}

theorem IsBoundedScore.nonneg (hg : IsBoundedScore P g B) : 0 ≤ B := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
  exact (abs_nonneg _).trans (hg.bound x)

theorem IsBoundedScore.integrable_pow (hg : IsBoundedScore P g B) (k : ℕ) :
    Integrable (fun x => g x ^ k) P := by
  refine Integrable.of_bound (C := B ^ k) (hg.measurable.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hg.bound x) k

theorem IsBoundedScore.integrable (hg : IsBoundedScore P g B) : Integrable g P := by
  simpa using hg.integrable_pow 1

omit [IsProbabilityMeasure P] in
theorem IsBoundedScore.one_add_nonneg (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1) (x : E) :
    0 ≤ 1 + c * g x := by
  have h1 : |c * g x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hg.bound x) (abs_nonneg c)).trans hc
  linarith [(abs_le.mp h1).1]

 
theorem IsBoundedScore.isProbabilityMeasure_scoreTilt (hg : IsBoundedScore P g B)
    (hc : |c| * B ≤ 1) : IsProbabilityMeasure (scoreTilt P g c) := by
  constructor
  have hi : Integrable (fun x => 1 + c * g x) P :=
    (integrable_const _).add (hg.integrable.const_mul c)
  rw [scoreTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hg.one_add_nonneg hc)),
    integral_add (integrable_const _) (hg.integrable.const_mul c), integral_const_mul, hg.mean]
  simp

omit [IsProbabilityMeasure P] in
 
theorem IsBoundedScore.integral_scoreTilt (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1)
    (φ : E → ℝ) : ∫ x, φ x ∂(scoreTilt P g c) = ∫ x, (1 + c * g x) * φ x ∂P := by
  rw [scoreTilt, integral_withDensity_eq_integral_toReal_smul
    (((hg.measurable.const_mul c).const_add 1).ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hg.one_add_nonneg hc x)]

 
theorem IsBoundedScore.integral_score (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1) :
    ∫ x, g x ∂(scoreTilt P g c) = c := by
  rw [hg.integral_scoreTilt hc]
  have he : (fun x => (1 + c * g x) * g x) = fun x => g x + c * g x ^ 2 := by
    funext x
    ring
  rw [he, integral_add hg.integrable ((hg.integrable_pow 2).const_mul c), integral_const_mul,
    hg.mean, hg.second]
  ring

 
theorem IsBoundedScore.integral_sq_sub (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1) :
    ∫ x, (g x - c) ^ 2 ∂(scoreTilt P g c) = 1 + c * ∫ x, g x ^ 3 ∂P - c ^ 2 := by
  rw [hg.integral_scoreTilt hc]
  have he : (fun x => (1 + c * g x) * (g x - c) ^ 2) = fun x =>
      (g x ^ 2 + c * g x ^ 3) + (-(2 * c ^ 2) * g x ^ 2 + ((c ^ 3 - 2 * c) * g x + c ^ 2)) := by
    funext x
    ring
  have i1 := hg.integrable
  have i2 := hg.integrable_pow 2
  have i3 := hg.integrable_pow 3
  have j1 : Integrable (fun x => g x ^ 2 + c * g x ^ 3) P := i2.add (i3.const_mul c)
  have j2 : Integrable (fun x => (c ^ 3 - 2 * c) * g x + c ^ 2) P :=
    (i1.const_mul _).add (integrable_const _)
  have j3 : Integrable (fun x => -(2 * c ^ 2) * g x ^ 2 + ((c ^ 3 - 2 * c) * g x + c ^ 2)) P :=
    (i2.const_mul _).add j2
  rw [he, integral_add j1 j3, integral_add i2 (i3.const_mul c), integral_add (i2.const_mul _) j2,
    integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const_mul, hg.mean, hg.second]
  simp
  ring

 
noncomputable def likelihood (g : E → ℝ) (c : ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  ∏ i, (1 + c * g (x i))

theorem measurable_likelihood (hg : Measurable g) (c : ℝ) (n : ℕ) :
    Measurable (likelihood g c n) :=
  Finset.measurable_fun_prod _ fun i _ =>
    ((hg.comp (measurable_pi_apply i)).const_mul c).const_add 1

omit [IsProbabilityMeasure P] in
theorem IsBoundedScore.likelihood_nonneg (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1) (n : ℕ)
    (x : Fin n → E) : 0 ≤ likelihood g c n x :=
  Finset.prod_nonneg fun _ _ => hg.one_add_nonneg hc _

 
theorem IsBoundedScore.pi_scoreTilt (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1) (n : ℕ) :
    (Measure.pi fun _ : Fin n => scoreTilt P g c) =
      (Measure.pi fun _ : Fin n => P).withDensity fun x => ENNReal.ofReal (likelihood g c n x) := by
  have _ : IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (1 + c * g x)) :=
    hg.isProbabilityMeasure_scoreTilt hc
  have h := Measure.pi_withDensity (ν := fun _ : Fin n => P)
    (f := fun _ x => ENNReal.ofReal (1 + c * g x))
    (fun _ => (((hg.measurable.const_mul c).const_add 1).ennreal_ofReal).aemeasurable)
  simp only [scoreTilt]
  rw [h]
  congr 1
  funext x
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hg.one_add_nonneg hc (x i)).symm

 
theorem IsBoundedScore.lintegral_likelihood (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1)
    (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (likelihood g c n x) ∂(Measure.pi fun _ : Fin n => P) = 1 := by
  have _ := hg.isProbabilityMeasure_scoreTilt hc
  have h : (Measure.pi fun _ : Fin n => scoreTilt P g c) Set.univ = 1 := measure_univ
  rwa [hg.pi_scoreTilt hc, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

 
theorem IsBoundedScore.lintegral_likelihood_sq (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1)
    (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (likelihood g c n x) ^ (2 : ℝ) ∂(Measure.pi fun _ : Fin n => P) =
      ENNReal.ofReal ((1 + c ^ 2) ^ n) := by
  have hone : ∫ x, (1 + c * g x) ^ 2 ∂P = 1 + c ^ 2 := by
    have he : (fun x => (1 + c * g x) ^ 2) =
        fun x => (1 + 2 * c * g x) + c ^ 2 * g x ^ 2 := by
      funext x
      ring
    have j : Integrable (fun x => 1 + 2 * c * g x) P :=
      (integrable_const _).add (hg.integrable.const_mul _)
    rw [he, integral_add j ((hg.integrable_pow 2).const_mul _),
      integral_add (integrable_const _) (hg.integrable.const_mul _), integral_const_mul,
      integral_const_mul, hg.mean, hg.second]
    simp
  have hsq : ∀ x : Fin n → E, ENNReal.ofReal (likelihood g c n x) ^ (2 : ℝ) =
      ENNReal.ofReal (∏ i, (1 + c * g (x i)) ^ 2) := by
    intro x
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hg.likelihood_nonneg hc n x), likelihood,
      Finset.prod_pow]
  have hbd : ∀ x : E, |(1 + c * g x) ^ 2| ≤ 4 := by
    intro x
    have h1 : |c * g x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hg.bound x) (abs_nonneg c)).trans hc
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_le.mp h1]
  have hint : Integrable (fun x : Fin n → E => ∏ i, (1 + c * g (x i)) ^ 2)
      (Measure.pi fun _ : Fin n => P) := by
    refine Integrable.of_bound (C := 4 ^ n) ?_ (ae_of_all _ fun x => ?_)
    · exact (Finset.measurable_fun_prod _ fun i _ =>
        (((hg.measurable.comp (measurable_pi_apply i)).const_mul c).const_add 1).pow_const
          2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ i, |(1 + c * g (x i)) ^ 2| ≤ ∏ _i : Fin n, (4 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hbd (x i)
        _ = 4 ^ n := by simp
  simp only [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Finset.prod_nonneg fun _ _ => sq_nonneg _),
    integral_fintype_prod_eq_prod (f := fun (_ : Fin n) x => (1 + c * g x) ^ 2)]
  simp [hone]

 
theorem IsBoundedScore.measure_pi_scoreTilt_le (hg : IsBoundedScore P g B) (hc : |c| * B ≤ 1)
    (n : ℕ) (A : Set (Fin n → E)) :
    (Measure.pi fun _ : Fin n => scoreTilt P g c) A ≤
      ENNReal.ofReal ((1 + c ^ 2) ^ n) ^ (1 / 2 : ℝ) *
        (Measure.pi fun _ : Fin n => P) A ^ (1 / 2 : ℝ) := by
  set S := toMeasurable (Measure.pi fun _ : Fin n => P) A with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hL : Measurable fun x => ENNReal.ofReal (likelihood g c n x) :=
    (measurable_likelihood hg.measurable c n).ennreal_ofReal
  calc (Measure.pi fun _ : Fin n => scoreTilt P g c) A
      ≤ (Measure.pi fun _ : Fin n => scoreTilt P g c) S := measure_mono (subset_toMeasurable _ _)
    _ = ∫⁻ x, ((fun x => ENNReal.ofReal (likelihood g c n x)) *
          S.indicator (1 : (Fin n → E) → ℝ≥0∞) : (Fin n → E) → ℝ≥0∞) x
          ∂(Measure.pi fun _ : Fin n => P) := by
        rw [hg.pi_scoreTilt hc, withDensity_apply _ hSm, ← lintegral_indicator hSm]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ S <;> simp [hx]
    _ ≤ (∫⁻ x, ENNReal.ofReal (likelihood g c n x) ^ (2 : ℝ)
          ∂(Measure.pi fun _ : Fin n => P)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, S.indicator (1 : (Fin n → E) → ℝ≥0∞) x ^ (2 : ℝ)
          ∂(Measure.pi fun _ : Fin n => P)) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hL.aemeasurable
          (measurable_one.indicator hSm).aemeasurable
    _ = ENNReal.ofReal ((1 + c ^ 2) ^ n) ^ (1 / 2 : ℝ) *
        (Measure.pi fun _ : Fin n => P) A ^ (1 / 2 : ℝ) := by
        rw [hg.lintegral_likelihood_sq hc]
        congr 2
        have hi : ∀ x, S.indicator (1 : (Fin n → E) → ℝ≥0∞) x ^ (2 : ℝ) =
            S.indicator 1 x := by
          intro x
          by_cases hx : x ∈ S <;> simp [hx]
        simp only [hi]
        rw [lintegral_indicator_one hSm, hS, measure_toMeasurable]

 
theorem local_scale_le {n : ℕ} {h : ℝ} (hn : h ^ 2 * B ^ 2 ≤ n) : |h * (√n)⁻¹| * B ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  rw [abs_mul, abs_inv, abs_of_pos hs]
  have h1 : |h| * B ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    rwa [mul_pow, sq_abs]
  calc |h| * (√n)⁻¹ * B = (|h| * B) * (√n)⁻¹ := by ring
    _ ≤ √n * (√n)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hs.le)
    _ = 1 := mul_inv_cancel₀ hs.ne'

 
theorem one_add_sq_pow_le_exp (h : ℝ) (n : ℕ) :
    (1 + (h * (√n)⁻¹) ^ 2) ^ n ≤ Real.exp (h ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.one_le_exp (sq_nonneg h)
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  have h1 : (h * (√n)⁻¹) ^ 2 = h ^ 2 / n := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hn.le, div_eq_mul_inv]
  rw [h1]
  calc (1 + h ^ 2 / n) ^ n ≤ Real.exp (h ^ 2 / n) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        linarith [Real.add_one_le_exp (h ^ 2 / n)]
    _ = Real.exp (h ^ 2) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp

 
theorem IsBoundedScore.isProbabilityMeasure_localTilt (hg : IsBoundedScore P g B) {n : ℕ} {h : ℝ}
    (hn : h ^ 2 * B ^ 2 ≤ n) : IsProbabilityMeasure (localTilt P g n h) :=
  hg.isProbabilityMeasure_scoreTilt (local_scale_le hn)



theorem IsBoundedScore.tendsto_measure_localTilt_zero (hg : IsBoundedScore P g B) {h : ℕ → ℝ}
    {M : ℝ} (hM : ∀ n, |h n| ≤ M) {A : ∀ n, Set (Fin n → E)}
    (hA : Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P g n (h n)) (A n)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n => ENNReal.ofReal (Real.exp (M ^ 2)) ^ (1 / 2 : ℝ) *
      (Measure.pi fun _ : Fin n => P) (A n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (A n) ^ (1 / 2 : ℝ)) atTop
        (𝓝 0) := by
      have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hA
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (M ^ 2)) ^ (1 / 2 : ℝ)) h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlarge : ∀ᶠ n : ℕ in atTop, M ^ 2 * B ^ 2 ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlarge] with n hn
  have hle : h n ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (h n)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2
  have hhn : h n ^ 2 * B ^ 2 ≤ n := (mul_le_mul_of_nonneg_right hle (sq_nonneg B)).trans hn
  refine (hg.measure_pi_scoreTilt_le (local_scale_le hhn) n (A n)).trans ?_
  refine mul_le_mul_left ?_ _
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  exact (one_add_sq_pow_le_exp (h n) n).trans (Real.exp_le_exp.mpr hle)

 
noncomputable def scoreSum (g : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  (√n)⁻¹ * ∑ i, g (x i)

 
noncomputable def empMean (φ : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, φ (x i)

theorem measurable_scoreSum (hg : Measurable g) (n : ℕ) : Measurable (scoreSum g n) :=
  (Finset.measurable_fun_sum _ fun i _ => hg.comp (measurable_pi_apply i)).const_mul _

theorem measurable_empMean {φ : E → ℝ} (hφ : Measurable φ) (n : ℕ) : Measurable (empMean φ n) :=
  (Finset.measurable_fun_sum _ fun i _ => hφ.comp (measurable_pi_apply i)).const_mul _

end CovarianceLoss.GaussianInterval
