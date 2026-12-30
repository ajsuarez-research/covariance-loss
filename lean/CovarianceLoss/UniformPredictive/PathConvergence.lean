import CovarianceLoss.GeneralGains.ForecastLimit
import CovarianceLoss.UniformLoss.PointwiseLoss
import CovarianceLoss.UniformPredictive.ContinuousGaussian
import CovarianceLoss.UniformPredictive.PathLimit
import CovarianceLoss.UniformPredictive.ScaledOscillation
import CovarianceLoss.UniformPredictive.UniformConvergence


















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.GeneralGains
open CovarianceLoss.StationaryPrediction CovarianceLoss.Intervention
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology unitInterval

section Preparation

 
theorem exists_rational_net {E : Type*} [MeasurableSpace E] {f : E → ℝ} (hf : Measurable f)
    (p : Measure E) [IsProbabilityMeasure p] {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (τ : Fin k → ℚ), ∀ t, ∃ i,
      |(featureLevel p f t : ℝ) - featureLevel p f (τ i)| ≤ η := by
  obtain ⟨T, hT, h⟩ := exists_finite_thresholds hf p (S := Set.range ((↑) : ℚ → ℝ))
    Rat.denseRange_cast hη
  choose q hq using fun u : T => hT u u.2
  refine ⟨T.card, fun i => q (T.equivFin.symm i), fun t => ?_⟩
  obtain ⟨u, hu, h2⟩ := h t
  refine ⟨T.equivFin ⟨u, hu⟩, ?_⟩
  simp only [Equiv.symm_apply_apply, hq]
  exact h2

variable {γ b : ℕ → ℝ} {c : ℝ}

 
theorem exists_tail_bounds (hb : IsScale γ b c) : ∃ (r : ℕ → ℝ) (S : ℝ), 1 ≤ S ∧ (∀ n, 0 < r n) ∧
    (∀ n k, ∑ j ∈ range k, γ (n + j) ^ 2 ≤ r n) ∧ (∀ n, b n ^ 2 * r n ≤ S) ∧
      Tendsto r atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := hb.variance.bddAbove_range
  have hS' (n : ℕ) : b n ^ 2 * ∑' k, γ (n + k) ^ 2 ≤ S := hS ⟨n, rfl⟩
  have hS0 : 0 ≤ S := (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).trans (hS' 0)
  have hpos (n : ℕ) : 0 < (1 + b n ^ 2) * ((n : ℝ) + 1) := by positivity
  refine ⟨fun n => ∑' k, γ (n + k) ^ 2 + 1 / ((1 + b n ^ 2) * ((n : ℝ) + 1)), S + 1, by linarith,
    fun n => add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => sq_nonneg _) (by positivity),
    fun n k => (sum_le_tailSum hb.summable n k).trans (le_add_of_nonneg_right (by positivity)),
    fun n => ?_, ?_⟩
  · rw [mul_add]
    refine add_le_add (hS' n) ?_
    rw [mul_one_div, div_le_one (hpos n)]
    nlinarith [sq_nonneg (b n), mul_nonneg (sq_nonneg (b n)) (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  · have h1 : Tendsto (fun n : ℕ => 1 / ((1 + b n ^ 2) * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) ?_)
      exact le_add_of_nonneg_right (sq_nonneg _)
    simpa using (tendsto_tailSum γ).add h1

 
theorem eventually_scaled_gain_le (hb : IsScale γ b c) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1)
    {k₀ : ℕ} (hk : 0 < k₀) : ∀ᶠ n in atTop, ∀ k, (b n * γ (n + k)) ^ 2 * k₀ ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk
  filter_upwards [hb.negligible.eventually_le_const (by positivity : (0 : ℝ) < 1 / k₀)] with n hn k
  have h2 : |b n * γ (n + k)| ≤ 1 / k₀ := by
    rw [abs_mul, abs_of_nonneg (h0 _)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hn
    exact le_ciSup (f := fun k => γ (n + k)) ⟨1, by rintro _ ⟨j, rfl⟩; exact h1 _⟩ k
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs, div_pow, one_pow] at h3
  calc (b n * γ (n + k)) ^ 2 * k₀ ≤ 1 / (k₀ : ℝ) ^ 2 * k₀ :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 1 / k₀ := by field_simp
    _ ≤ 1 := div_le_one_of_le₀ hk' (by positivity)

end Preparation

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {Q : ∀ n, Kernel (Fin n → E) E} {K : ∀ n, Kernel ((Fin n → E) × E) E} {M : Kernel (ℕ → E) E}
  {γ b : ℕ → ℝ} {c : ℝ} [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] [IsMarkovKernel M]
  {f : E → ℝ} {κ : ∀ n, Kernel (Fin n → E) (ℕ → E)} [∀ n, IsMarkovKernel (κ n)]



noncomputable def errorPath (Q : ∀ n, Kernel (Fin n → E) E) (M : Kernel (ℕ → E) E) (b : ℕ → ℝ)
    (f : E → ℝ) (n : ℕ) (x : Fin n → E) (y : ℕ → E) (t : ℝ) : ℝ :=
  thresholdValue (b n) (M y) (Q n x) f t

omit [StandardBorelSpace E] [Nonempty E] [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel M] in
theorem measurable_errorPath (hf : Measurable f) (n : ℕ) (x : Fin n → E) (t : ℝ) :
    Measurable fun y => errorPath Q M b f n x y t :=
  (((M.measurable_coe (measurableSet_le hf measurable_const)).ennreal_toReal).sub_const
    _).const_mul _

 
theorem ae_oscillation (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, κ n (samplePrefix n ω)
      {y | ∃ s t, |(featureLevel (M ω) f s : ℝ) - featureLevel (M ω) f t| ≤ η ∧
        ε < |errorPath Q M b f n (samplePrefix n ω) y s -
          errorPath Q M b f n (samplePrefix n ω) y t|} ≤ ENNReal.ofReal ε := by
  obtain ⟨r, S, hS, hr0, hr, hbS, hr1⟩ := exists_tail_bounds hb
  have h1 : ∀ᵐ ω ∂P, ∀ n, GainTail (κ n (samplePrefix n ω)) Q K M γ n (Q n (samplePrefix n ω)) :=
    ae_all_iff.2 fun n =>
      ae_of_ae_map (measurable_samplePrefix n).aemeasurable (ae_gainTail h hM n (hκ n))
  filter_upwards [h1, ae_tendsto_predictiveDist h hM hf hb.summable] with ω h2 h3 ε hε
  obtain ⟨k₀, hk₀, r₀, hr₀, H⟩ := exists_oscillation_bound (Q := Q) (K := K) (M := M)
    h.nonneg h.le_one hf hS hε
  have hk : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  refine ⟨1 / (4 * k₀), by positivity, ?_⟩
  filter_upwards [hr1.eventually_le_const hr₀, eventually_scaled_gain_le hb h.nonneg h.le_one hk₀,
    h3.eventually_le_const (by positivity : 0 < 1 / (8 * (k₀ : ℝ)))] with n h4 h5 h6
  refine (measure_mono ?_).trans (H n _ _ (b n) (r n) (h2 n) (hr0 n) h4 (hr n) (hbS n) h5)
  rintro y ⟨s, t, h7, h8⟩
  refine ⟨s, t, ?_, h8⟩
  have h9 := (le_thresholdDist f (M ω) (Q n (samplePrefix n ω)) s).trans h6
  have h10 := (le_thresholdDist f (M ω) (Q n (samplePrefix n ω)) t).trans h6
  have h11 : |(M ω).real {z | f z ≤ s} - (M ω).real {z | f z ≤ t}| ≤ 1 / (4 * k₀) := h7
  have h12 : 1 / (2 * (k₀ : ℝ)) = 1 / (4 * k₀) + 2 * (1 / (8 * k₀)) := by
    field_simp
    norm_num
  rw [abs_le] at h9 h10 h11
  rw [h12, abs_le]
  constructor <;> linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]

 
theorem ae_tendsto_errorPath_vector (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) {S : (ℕ → E) → ℝ → ℝ → ℝ}
    (hS : ∀ s t : ℚ, ∀ᵐ ω ∂P, Tendsto (fun n =>
      rowCovariance Q K (thresholdFeature f s) (thresholdFeature f t) n ω) atTop (𝓝 (S ω s t)))
    (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) (τ : Fin k → ℚ), Tendsto (fun n => ((κ n (samplePrefix n ω)).map
      fun y => WithLp.toLp 2 fun i =>
        errorPath Q M b f n (samplePrefix n ω) y (τ i)).toProbabilityMeasure) atTop
          (𝓝 (multivariateGaussian 0
            (c • Matrix.of fun i j => S ω (τ i) (τ j))).toProbabilityMeasure) := by
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun τ => ?_
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin k → E → ℝ, φ = fun i => thresholdFeature f (τ i) := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Fin k → (ℕ → E) → ℝ, Θ = fun i ω => ∫ y, φ i y ∂M ω := ⟨_, rfl⟩
  have hφm (i : Fin k) : Measurable (φ i) := by
    rw [hφ]
    exact (stronglyMeasurable_thresholdFeature hf _).measurable
  have hφC (i : Fin k) (y : E) : |φ i y| ≤ 1 := by
    rw [hφ]
    exact norm_thresholdFeature_le f _ y
  have hΘm (i : Fin k) : Measurable (Θ i) := by
    rw [hΘ]
    exact (GeneralGains.stronglyMeasurable_integral_directing (hφm i)).measurable
  have hg (n : ℕ) : Measurable (scaledErrors Q b φ Θ n) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
      ((hΘm i).sub ((stronglyMeasurable_forecast (hφm i) n).mono
        ((prefixFiltration E).le n)).measurable).const_mul (b n))
  have : ∀ n, IsMarkovKernel ((κ n).map (scaledErrors Q b φ Θ n)) :=
    fun n => Kernel.IsMarkovKernel.map _ (hg n)
  have h1 := h.ae_tendsto_condLaw hb hφm hφC hΘm
    (fun i => by
      rw [hΘ]
      exact GeneralGains.ae_tendsto_forecast hM (hφm i) (hφC i))
    (S := fun ω => Matrix.of fun i j => S ω (τ i) (τ j))
    (fun i j => by
      rw [hφ]
      exact hS (τ i) (τ j))
    (κ := fun n => (κ n).map (scaledErrors Q b φ Θ n)) fun n => (hκ n).comp_left (hg n)
  have h2 : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ y ∂κ n (samplePrefix n ω), samplePrefix n y = samplePrefix n ω :=
    ae_all_iff.2 fun n => ae_of_ae_map (measurable_samplePrefix n).aemeasurable
      (ae_eq_restart (measurable_samplePrefix n) (hκ n))
  filter_upwards [h1, h2] with ω h3 h4
  refine h3.2.congr fun n => Subtype.ext ?_
  change ((κ n).map (scaledErrors Q b φ Θ n)) (samplePrefix n ω) = (κ n (samplePrefix n ω)).map _
  rw [Kernel.map_apply _ (hg n)]
  refine Measure.map_congr ((h4 n).mono fun y hy => ?_)
  rw [scaledErrors]
  congr 1
  funext i
  rw [errorPath, thresholdValue, hΘ, forecast, hy, hφ]
  simp only [thresholdFeature]
  rw [integral_indicator_eq_real (measurableSet_le hf measurable_const),
    integral_indicator_eq_real (measurableSet_le hf measurable_const)]

 
theorem ae_eventually_pathsWithin (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) {S : (ℕ → E) → ℝ → ℝ → ℝ}
    (hS : ∀ s t : ℚ, ∀ᵐ ω ∂P, Tendsto (fun n =>
      rowCovariance Q K (thresholdFeature f s) (thresholdFeature f t) n ω) atTop (𝓝 (S ω s t)))
    (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, ∀ (Ω : Type v) [MeasurableSpace Ω] (P' : Measure Ω) (V : I → I → ℝ) (Y : I → Ω → ℝ),
      IsContinuousGaussian V Y P' →
      (∀ s t : ℚ, V (featureLevel (M ω) f s) (featureLevel (M ω) f t) = c * S ω s t) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PathsWithin P' (fun z t => Y (featureLevel (M ω) f t) z)
          (κ n (samplePrefix n ω)) (errorPath Q M b f n (samplePrefix n ω)) ε := by
  filter_upwards [ae_oscillation h hb hM hf hκ, ae_tendsto_errorPath_vector h hb hM hf hS hκ]
    with ω h1 h2 Ω _ P' V Y hY hV ε hε
  have := hY.isProbabilityMeasure
  refine eventually_pathsWithin (X := fun n t y => errorPath Q M b f n (samplePrefix n ω) y t)
    (F := featureLevel (M ω) f) (r := ((↑) : ℚ → ℝ)) hY.measurable hY.continuous
      (fun n t => measurable_errorPath hf n _ t) (fun η hη => exists_rational_net hf (M ω) hη) h1
        (fun k τ => ?_) hε
  have h3 : (P'.map fun z => WithLp.toLp 2 fun i =>
      Y (featureLevel (M ω) f (τ i)) z).toProbabilityMeasure =
        (multivariateGaussian 0
          (c • Matrix.of fun i j => S ω (τ i) (τ j))).toProbabilityMeasure := by
    refine Subtype.ext ((hY.map_vector fun i => featureLevel (M ω) f (τ i)).trans ?_)
    congr 1
    ext i j
    rw [Matrix.of_apply, hV, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [h3]
  exact h2 k τ

end CovarianceLoss.UniformPredictive
