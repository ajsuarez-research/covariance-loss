import CovarianceLoss.GaussianInterval.QuantileConvergence
import CovarianceLoss.GaussianInterval.VarianceCeiling
import CovarianceLoss.SpectralCollapse.PowerSteps
import CovarianceLoss.SpectralCollapse.StepLimit
import CovarianceLoss.SpectralCollapse.StepSampling












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

 
theorem vanishesInProbability_of_integral {E : Type*} [MeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {X : ∀ n, (Fin n → E) → ℝ} {Y : ℕ → (ℕ → E) → ℝ}
    (hXY : ∀ n ω, |X n (samplePrefix n ω)| ≤ Y n ω)
    (hY : ∀ n, Integrable (Y n) (Measure.infinitePi fun _ : ℕ => P))
    (h : Tendsto (fun n => ∫ ω, Y n ω ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0)) :
    VanishesInProbability P fun n x => ENNReal.ofReal |X n x| := by
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε'
  · simp
  · have h1 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
    have h2 : Tendsto (fun n => ENNReal.ofReal
        (ε.toReal⁻¹ * ∫ ω, Y n ω ∂(Measure.infinitePi fun _ : ℕ => P))) atTop (𝓝 0) := by
      have h3 := ENNReal.tendsto_ofReal (h.const_mul ε.toReal⁻¹)
      rwa [mul_zero, ENNReal.ofReal_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    have h4 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => (abs_nonneg _).trans (hXY n ω)) (hY n) ε.toReal
    have h5 : {ω | ε ≤ ENNReal.ofReal |X n (samplePrefix n ω)|} ⊆ {ω | ε.toReal ≤ Y n ω} :=
      fun ω hω => (ENNReal.le_ofReal_iff_toReal_le hε' (abs_nonneg _)).1 hω |>.trans (hXY n ω)
    refine (measure_mono h5).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_inv_mul, le_div_iff₀ h1, mul_comm]
    exact h4

namespace StepWeights



structure IsRegular (w : StepWeights) : Prop where
  summable : Summable fun i => w i ^ 2
  pos : ∀ n, 0 < w.tailSum n
  small : ∃ m : ℕ → ℝ, (∀ n k, w (n + k) ≤ m n) ∧
    Tendsto (fun n => (√(w.tailSum n))⁻¹ * m n) atTop (𝓝 0)

theorem IsRegular.summable_tail {w : StepWeights} (h : w.IsRegular) (n : ℕ) :
    Summable fun k => w (n + k) ^ 2 := by
  have h1 := (summable_nat_add_iff (f := fun i => w i ^ 2) n).2 h.summable
  exact h1.congr fun k => by rw [add_comm]

theorem tendsto_tailSum (w : StepWeights) : Tendsto w.tailSum atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add fun i => w i ^ 2).congr fun n => ?_
  rw [tailSum]
  exact tsum_congr fun k => by rw [add_comm]

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {f : E → ℝ} {B : ℝ}

 
noncomputable def terminalLaw (f : E → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (w.continuationLaw Q₀ n x).map (pathTerminal (w.future Q₀ n) f x)

instance (f : E → ℝ) (n : ℕ) (x : Fin n → E) : IsProbabilityMeasure (w.terminalLaw Q₀ f n x) := by
  unfold terminalLaw
  infer_instance

 
theorem ae_tendsto_pathTerminal (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (n : ℕ)
    (x : Fin n → E) : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ f n x k y) atTop
        (𝓝 (pathTerminal (w.future Q₀ n) f x y)) := by
  obtain ⟨Θ, -, -, h, -⟩ := w.exists_terminal Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB)
  filter_upwards [h] with y hy
  have h1 : pathTerminal (w.future Q₀ n) f x y = Θ y := hy.limsup_eq
  rwa [h1]

 
noncomputable def scaledLaw (f : E → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (w.terminalLaw Q₀ f n x).map fun z => (√(w.tailSum n))⁻¹ * (z - ∫ z, f z ∂(w.opinion Q₀ n x))

instance (f : E → ℝ) (n : ℕ) (x : Fin n → E) : IsProbabilityMeasure (w.scaledLaw Q₀ f n x) := by
  unfold scaledLaw
  infer_instance

theorem charFun_scaledLaw (hf : Measurable f) (n : ℕ) (x : Fin n → E) (t : ℝ) :
    charFun (w.scaledLaw Q₀ f n x) t =
      ∫ y, Complex.exp ((t * ((√(w.tailSum n))⁻¹ * (pathTerminal (w.future Q₀ n) f x y -
        ∫ z, f z ∂(w.opinion Q₀ n x))) : ℝ) * Complex.I) ∂(w.continuationLaw Q₀ n x) := by
  rw [scaledLaw, terminalLaw, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pathTerminal_right _ hf x).aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_mul]

 
theorem tendsto_scaledLaw (h : w.IsRegular) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (x : ∀ i, Fin (N i) → E) {v : ℝ≥0}
    (hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v)) :
    Tendsto (fun i => (w.scaledLaw Q₀ f (N i) (x i)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  obtain ⟨m, hm, hm0⟩ := h.small
  have hvB : (v : ℝ) ≤ B ^ 2 :=
    le_of_tendsto' hv fun i => (featureVariance_mem_of_bound hf hB).2
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  have hg : charFun (gaussianReal 0 v) t = (Real.exp (-(t ^ 2 / 2 * v)) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hg, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun i => (√(w.tailSum (N i)))⁻¹ * (m (N i) * (2 * B))) atTop (𝓝 0) := by
    have h1 := (hm0.comp hN).mul_const (2 * B)
    rw [zero_mul] at h1
    exact h1.congr fun i => by simp only [Function.comp_apply]; ring
  have hT : Tendsto (fun i => √(w.tailSum (N i))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (w.tendsto_tailSum.comp hN)
    rwa [Real.sqrt_zero] at h1
  have hd : Tendsto (fun i => |featureVariance (w.opinion Q₀ (N i) (x i)) f - v|) atTop (𝓝 0) := by
    have h1 := (hv.sub_const (v : ℝ)).abs
    rwa [sub_self, abs_zero] at h1
  have hr : Tendsto (fun i => stepError t B (w.tailSum (N i))
      ((√(w.tailSum (N i)))⁻¹ * (m (N i) * (2 * B)))
      |featureVariance (w.opinion Q₀ (N i) (x i)) f - v|) atTop (𝓝 0) := by
    have h1 := ((((hb.const_mul (4 * |t| ^ 3)).add
      (((hb.pow 2).const_mul (t ^ 4)).div_const 4)).mul_const (B ^ 2)).add
        (((hT.const_mul (3 * B ^ 2)).add hd).const_mul (t ^ 2 / 2))).const_mul
          (Real.exp (t ^ 2 / 2 * B ^ 2))
    simpa [stepError] using h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hr
  rw [w.charFun_scaledLaw Q₀ hf]
  exact w.norm_integral_cexp_terminal_sub_le Q₀ (N i) (x i) (h.summable_tail _) hf hB (hm _)
    (h.pos _) (w.ae_tendsto_pathTerminal Q₀ hf hB _ _) v.coe_nonneg hvB t



theorem eventually_scaledLaw_mem (h : w.IsRegular) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    {v : ℝ≥0} {U : Set (ProbabilityMeasure ℝ)}
    (hU : U ∈ 𝓝 (gaussianReal 0 v).toProbabilityMeasure) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E,
      |featureVariance (w.opinion Q₀ n x) f - v| < δ →
        (w.scaledLaw Q₀ f n x).toProbabilityMeasure ∈ U := by
  by_contra hc
  push Not at hc
  choose N hN x hx hxU using fun i : ℕ => hc (1 / ((i : ℝ) + 1)) (by positivity) i
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    exact (hx i).le
  have h1 := w.tendsto_scaledLaw Q₀ h hf hB hNt x hv
  obtain ⟨i, hi⟩ := (h1.eventually hU).exists
  exact hxU i hi

 
theorem lawQuantile_gaussianReal_var {v : ℝ≥0} (hv : v ≠ 0) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    lawQuantile (gaussianReal 0 v) p = √v * normalQuantile p := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h : gaussianReal 0 v = (gaussianReal 0 1).map fun z => √v * z := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · rw [mul_zero]
    · refine NNReal.coe_injective ?_
      simp [Real.sq_sqrt hv'.le]
  rw [h, lawQuantile_map_const_mul _ (Real.sqrt_pos.2 hv') hp, lawQuantile_gaussianReal]

theorem lt_gaussianReal_real_Iio {v : ℝ≥0} (hv : v ≠ 0) {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hx : √v * normalQuantile p < x) : p < (gaussianReal 0 v).real (Set.Iio x) := by
  obtain ⟨y, hy1, hy2⟩ := exists_between hx
  refine lt_of_lt_of_le ?_ (measureReal_mono (Set.Iic_subset_Iio.2 hy2))
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hr : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  have h : gaussianReal 0 v = (gaussianReal 0 1).map fun z => √v * z := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · rw [mul_zero]
    · refine NNReal.coe_injective ?_
      simp [Real.sq_sqrt hv'.le]
  have h1 : (gaussianReal 0 v).real (Set.Iic y) = stdCDF (y / √v) := by
    rw [h, map_measureReal_apply (by fun_prop) measurableSet_Iic, stdCDF, cdf_eq_real]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hr, mul_comm]
  rw [h1]
  conv_lhs => rw [← stdCDF_normalQuantile hp.1 hp.2]
  refine strictMono_stdCDF ?_
  rw [lt_div_iff₀ hr, mul_comm]
  exact hy1

section Sampling

variable (P : Measure E) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in



theorem tendsto_measure_scaledLaw_notMem (h : w.IsRegular) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0}
    (hv : ConvergesInProbability P (fun n x => featureVariance (w.opinion Q₀ n x) f) v)
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 (gaussianReal 0 v).toProbabilityMeasure) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | (w.scaledLaw Q₀ f n (samplePrefix n ω)).toProbabilityMeasure ∉ U}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, N, hN⟩ := w.eventually_scaledLaw_mem Q₀ h hf hB hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hv (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  exact hω (hN n hn _ (by rwa [not_le, ENNReal.ofReal_lt_ofReal_iff hδ] at hc))

variable {P}

 
theorem integral_abs_sampleMean_sub_le (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (n : ℕ) :
    Integrable (fun ω => |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P|) (Measure.infinitePi fun _ : ℕ => P) ∧
      ∫ ω, |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P| ∂(Measure.infinitePi fun _ : ℕ => P) ≤
        √(w.biasFactor n ^ 2 * ‖∫ z, f z ∂Q₀ - ∫ y, f y ∂P‖ ^ 2 +
          w.sampleFactor n * featureVariance P f) := by
  have hi : MemLp f 2 P := memLp_of_bound hf hB
  have h0 : Integrable f Q₀ := (memLp_of_bound hf hB).integrable one_le_two
  have h1 : MemLp (fun ω => w.sampleMean Q₀ f n ω - ∫ y, f y ∂P) 2
      (Measure.infinitePi fun _ : ℕ => P) :=
    (w.memLp_sampleMean Q₀ P hf.stronglyMeasurable h0 hi n).sub (memLp_const _)
  refine ⟨(h1.integrable one_le_two).abs, integral_abs_le_sqrt h1 (le_of_eq ?_)⟩
  rw [← w.integral_sampleMean_sub_sq Q₀ P hf.stronglyMeasurable h0 hi n]
  simp only [Real.norm_eq_abs, sq_abs]



theorem converges_featureVariance (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hβ : Tendsto w.biasFactor atTop (𝓝 0)) (hs : Tendsto w.sampleFactor atTop (𝓝 0)) :
    ConvergesInProbability P (fun n x => featureVariance (w.opinion Q₀ n x) f)
      (featureVariance P f) := by
  have hB2 (z : E) : |f z ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have h1 (n : ℕ) := w.integral_abs_sampleMean_sub_le Q₀ (P := P) hf hB n
  have h2 (n : ℕ) := w.integral_abs_sampleMean_sub_le Q₀ (P := P) (hf.pow_const 2) hB2 n
  have hlim (D V : ℝ) : Tendsto (fun n => √(w.biasFactor n ^ 2 * D + w.sampleFactor n * V)) atTop
      (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto _).comp
      (((hβ.pow 2).mul_const D).add (hs.mul_const V))
    simpa [Function.comp_def] using h3
  refine vanishesInProbability_of_integral
    (Y := fun n ω => |w.sampleMean Q₀ (fun z => f z ^ 2) n ω - ∫ y, f y ^ 2 ∂P| +
      2 * B * |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P|) (fun n ω => ?_)
    (fun n => (h2 n).1.add ((h1 n).1.const_mul _)) ?_
  · have h4 : featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f - featureVariance P f =
        (w.sampleMean Q₀ (fun z => f z ^ 2) n ω - ∫ y, f y ^ 2 ∂P) -
          (w.sampleMean Q₀ f n ω + ∫ y, f y ∂P) * (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P) := by
      rw [featureVariance_real_eq, featureVariance_real_eq, sampleMean, sampleMean]
      ring
    have h5 : |w.sampleMean Q₀ f n ω + ∫ y, f y ∂P| ≤ 2 * B := by
      have h6 : |w.sampleMean Q₀ f n ω| ≤ B := abs_integral_le_of_bound hB
      have h7 : |∫ y, f y ∂P| ≤ B := abs_integral_le_of_bound hB
      linarith [abs_add_le (w.sampleMean Q₀ f n ω) (∫ y, f y ∂P)]
    rw [h4]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  · have h3 := (hlim (‖∫ z, f z ^ 2 ∂Q₀ - ∫ y, f y ^ 2 ∂P‖ ^ 2)
      (featureVariance P fun z => f z ^ 2)).add
        ((hlim (‖∫ z, f z ∂Q₀ - ∫ y, f y ∂P‖ ^ 2) (featureVariance P f)).const_mul (2 * B))
    rw [mul_zero, add_zero] at h3
    refine squeeze_zero (fun n => integral_nonneg fun ω => ?_) (fun n => ?_) h3
    · exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))
    · rw [integral_add (h2 n).1 ((h1 n).1.const_mul _), integral_const_mul]
      exact add_le_add (h2 n).2 (mul_le_mul_of_nonneg_left (h1 n).2 (by positivity))

 
theorem vanishes_scaled_error (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hβ : Tendsto (fun n => w.biasFactor n ^ 2 / w.tailSum n) atTop (𝓝 0))
    (hs : Tendsto (fun n => w.sampleFactor n / w.tailSum n) atTop (𝓝 0)) :
    VanishesInProbability P fun n x => ENNReal.ofReal
      |(√(w.tailSum n))⁻¹ * (∫ z, f z ∂(w.opinion Q₀ n x) - ∫ y, f y ∂P)| := by
  have h1 (n : ℕ) := w.integral_abs_sampleMean_sub_le Q₀ (P := P) hf hB n
  refine vanishesInProbability_of_integral
    (Y := fun n ω => (√(w.tailSum n))⁻¹ * |w.sampleMean Q₀ f n ω - ∫ y, f y ∂P|)
    (fun n ω => ?_) (fun n => (h1 n).1.const_mul _) ?_
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact le_rfl
  · have h2 : Tendsto (fun n => √(w.biasFactor n ^ 2 / w.tailSum n *
        ‖∫ z, f z ∂Q₀ - ∫ y, f y ∂P‖ ^ 2 + w.sampleFactor n / w.tailSum n * featureVariance P f))
        atTop (𝓝 0) := by
      have h3 := (Real.continuous_sqrt.tendsto _).comp
        ((hβ.mul_const (‖∫ z, f z ∂Q₀ - ∫ y, f y ∂P‖ ^ 2)).add
          (hs.mul_const (featureVariance P f)))
      simpa [Function.comp_def] using h3
    refine squeeze_zero (fun n => integral_nonneg fun ω => mul_nonneg
      (inv_nonneg.2 (Real.sqrt_nonneg _)) (abs_nonneg _)) (fun n => ?_) h2
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h1 n).2 (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
      (le_of_eq ?_)
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (w.tailSum_nonneg n))]
    congr 1
    ring



theorem tendsto_coverage_one (h : w.IsRegular) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hσ : 0 < featureVariance P f)
    (hβ : Tendsto (fun n => w.biasFactor n ^ 2 / w.tailSum n) atTop (𝓝 0))
    (hs : Tendsto (fun n => w.sampleFactor n / w.tailSum n) atTop (𝓝 0)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, f y ∂P ∈ equalTailed (w.terminalLaw Q₀ f n (samplePrefix n ω)) α}) atTop (𝓝 1) := by
  have hT := w.tendsto_tailSum
  have hs0 : Tendsto w.sampleFactor atTop (𝓝 0) := by
    have h1 := hs.mul hT
    rw [mul_zero] at h1
    exact h1.congr fun n => div_mul_cancel₀ _ (h.pos n).ne'
  have hβ0 : Tendsto w.biasFactor atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp (hβ.mul hT)
    rw [mul_zero, Real.sqrt_zero] at h1
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, div_mul_cancel₀ _ (h.pos n).ne', Real.sqrt_sq (w.biasFactor_mem n).1]
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = featureVariance P f := ⟨⟨_, hσ.le⟩, rfl⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [← hv] at hσ
    simp at hσ
  have hcons := w.converges_featureVariance Q₀ (P := P) hf hB hβ0 hs0
  rw [← hv] at hcons
  have hp1 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hp2 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hz : 0 < normalQuantile (1 - α / 2) := by
    have h1 := centralQuantile_pos (u := 1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
    rwa [centralQuantile, show (1 + (1 - α)) / 2 = 1 - α / 2 by ring] at h1
  have hz' : normalQuantile (α / 2) = -normalQuantile (1 - α / 2) := by
    rw [normalQuantile_one_sub hp1.1 hp1.2, neg_neg]
  have hσ' : 0 < √(v : ℝ) := Real.sqrt_pos.2 (hv ▸ hσ)
  set η := √(v : ℝ) * normalQuantile (1 - α / 2) / 2 with hη
  have hη0 : 0 < η := by positivity
  set U : Set (ProbabilityMeasure ℝ) := {ν | lawQuantile (ν : Measure ℝ) (α / 2) < -η ∧
    η < lawQuantile (ν : Measure ℝ) (1 - α / 2)} with hUdef
  have hU : U ∈ 𝓝 (gaussianReal 0 v).toProbabilityMeasure := by
    have h1 := eventually_lawQuantile_le (νs := id)
      (ν := (gaussianReal 0 v).toProbabilityMeasure) tendsto_id hp1.1 hp1.2 (x := -(3 / 2 * η))
      (by
        rw [Measure.coe_toProbabilityMeasure]
        refine lt_gaussianReal_real_Iio hv0 hp1 ?_
        rw [hz']
        linarith)
    have h2 := eventually_lt_lawQuantile (νs := id)
      (ν := (gaussianReal 0 v).toProbabilityMeasure) tendsto_id hp2.1 hp2.2 (x := η) (by
        rw [Measure.coe_toProbabilityMeasure, lawQuantile_gaussianReal_var hv0 hp2]
        linarith)
    filter_upwards [h1, h2] with ν h3 h4
    exact ⟨lt_of_le_of_lt h3 (by linarith), h4⟩
  have hbad1 := w.tendsto_measure_scaledLaw_notMem Q₀ P h hf hB hcons hU
  have hbad2 := w.vanishes_scaled_error Q₀ (P := P) hf hB hβ hs (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη0)
  have hbad := hbad1.add hbad2
  rw [add_zero] at hbad
  have hlow := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop)) hbad
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    fun n => prob_le_one
  rw [tsub_le_iff_right, ← measure_univ (μ := Measure.infinitePi fun _ : ℕ => P)]
  refine (measure_mono fun ω _ => ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  by_cases h1 : (w.scaledLaw Q₀ f n (samplePrefix n ω)).toProbabilityMeasure ∈ U
  · by_cases h2 : ENNReal.ofReal η ≤ ENNReal.ofReal |(√(w.tailSum n))⁻¹ *
        (∫ z, f z ∂(w.opinion Q₀ n (samplePrefix n ω)) - ∫ y, f y ∂P)|
    · exact Or.inr (Or.inr h2)
    · left
      rw [not_le, ENNReal.ofReal_lt_ofReal_iff hη0] at h2
      have hr : 0 < (√(w.tailSum n))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (h.pos n))
      obtain ⟨h3, h4⟩ := h1
      rw [Measure.coe_toProbabilityMeasure, scaledLaw, lawQuantile_rescale _ hr _ hp1] at h3
      rw [Measure.coe_toProbabilityMeasure, scaledLaw, lawQuantile_rescale _ hr _ hp2] at h4
      obtain ⟨h5, h6⟩ := abs_lt.1 h2
      rw [Set.mem_ofPred_eq, equalTailed, Set.mem_Icc]
      constructor
      · by_contra hc
        rw [not_le] at hc
        nlinarith [mul_lt_mul_of_pos_left hc hr]
      · by_contra hc
        rw [not_le] at hc
        nlinarith [mul_lt_mul_of_pos_left hc hr]
  · exact Or.inr (Or.inl h1)

end Sampling

section Power

variable {w} {a ζ : ℝ} (ha : 0 ≤ a) (h1 : 1 / 2 < ζ) (h2 : ζ < 1)
  (hw : ∀ i, w i = (a + i + 1) ^ (-ζ))
include ha h1 hw

 
theorem isRegular_power : w.IsRegular where
  summable := by
    refine (summable_nat_add_iff 1).1 ((power_tailSum_bounds ha h1 hw one_pos).1.congr fun k => ?_)
    rw [add_comm]
  pos n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h3 : Summable fun k => w (0 + k) ^ 2 := by
        simp only [zero_add]
        refine (summable_nat_add_iff 1).1
          ((power_tailSum_bounds ha h1 hw one_pos).1.congr fun k => ?_)
        rw [add_comm]
      refine h3.tsum_pos (fun _ => sq_nonneg _) 0 ?_
      rw [hw]
      positivity
    · exact power_tailSum_pos ha h1 hw hn
  small := by
    refine ⟨w, fun n k => ?_, ?_⟩
    · rw [hw, hw]
      push_cast
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    · have h3 : Tendsto (fun n : ℕ => √((2 * ζ - 1) / (a + n + 1))) atTop (𝓝 0) := by
        have h4 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_add_atTop a (2 * ζ - 1))
        rwa [Real.sqrt_zero] at h4
      refine squeeze_zero' (Eventually.of_forall fun n =>
        mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (w.nonneg n)) ?_ h3
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (w.tailSum_nonneg n), ← div_eq_inv_mul]
      exact power_sq_div_tailSum_le ha h1 hw hn

include h2




theorem power_coverage_tendsto_one {P : Measure E} [IsProbabilityMeasure P] (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, f y ∂P ∈ equalTailed (w.terminalLaw Q₀ f n (samplePrefix n ω)) α}) atTop (𝓝 1) :=
  w.tendsto_coverage_one Q₀ (isRegular_power ha h1 hw) hf hB hσ
    (tendsto_power_bias_zero ha h1 h2 hw) (tendsto_power_ratio_zero ha h1 h2 hw) hα

end Power

end StepWeights

end CovarianceLoss.SpectralCollapse
