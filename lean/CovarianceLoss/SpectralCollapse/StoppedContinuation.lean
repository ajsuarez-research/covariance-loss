import CovarianceLoss.SpectralCollapse.MaximalNorm
import CovarianceLoss.SpectralCollapse.StepCoverage















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

namespace StepWeights

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {f : E → ℝ} {B : ℝ}

theorem prod_ge_one_sub_tailFactor (n K : ℕ) :
    1 - w.tailFactor n ≤ ∏ j ∈ range K, (1 - w (n + j) ^ 2) := by
  have hanti : Antitone fun K => ∏ j ∈ range K, (1 - w (n + j) ^ 2) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [prod_range_succ]
    exact mul_le_of_le_one_right (w.prod_mem n k).1 (w.sq_mem _).2
  exact hanti.le_of_tendsto (w.tendsto_prod n) K

 
theorem one_sub_tailFactor_eq (n K : ℕ) :
    1 - w.tailFactor n =
      (∏ j ∈ range K, (1 - w (n + j) ^ 2)) * (1 - w.tailFactor (n + K)) := by
  have h1 := (w.tendsto_prod n).comp (tendsto_add_atTop_nat K)
  have h2 := (w.tendsto_prod (n + K)).const_mul (∏ j ∈ range K, (1 - w (n + j) ^ 2))
  refine tendsto_nhds_unique h1 (h2.congr fun L => ?_)
  rw [Function.comp_apply, add_comm L K, prod_range_add]
  simp only [add_assoc]

section Maximal

variable (n : ℕ) (x : Fin n → E) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {M : ℝ}

 
theorem boundedMartingale_meanPath (hΦ : StronglyMeasurable Φ) (hM : ∀ z, ‖Φ z‖ ≤ M) :
    BoundedMartingale (w.continuationLaw Q₀ n x) (futureFiltration E x)
      (fun k y => w.meanPath Q₀ Φ n x k y - ∫ z, Φ z ∂(w.opinion Q₀ n x))
      (fun k => w (n + k) * (2 * M)) := by
  have hi : MemLp Φ 2 (w.opinion Q₀ n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable M (ae_of_all _ hM)
  have hmart := w.martingale_meanPath Q₀ n x hΦ hi
  have hmean (k : ℕ) (y : ℕ → E) : ‖w.meanPath Q₀ Φ n x k y‖ ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := w.forecast Q₀ n x k y) (ae_of_all _ hM)
    rwa [probReal_univ, mul_one] at h
  refine ⟨ae_of_all _ fun y => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [meanPath_zero, sub_self]
  · exact (hmart.stronglyMeasurable k).sub stronglyMeasurable_const
  · filter_upwards [w.meanPath_succ Q₀ n x hΦ hi k] with y hy
    rw [hy, sub_sub_sub_cancel_right, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (w.nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (w.nonneg _)
    linarith [hM (y k), hmean k y]
  · have h1 : (fun y => w.meanPath Q₀ Φ n x (k + 1) y - ∫ z, Φ z ∂(w.opinion Q₀ n x) -
        (w.meanPath Q₀ Φ n x k y - ∫ z, Φ z ∂(w.opinion Q₀ n x))) =
          w.meanPath Q₀ Φ n x (k + 1) - w.meanPath Q₀ Φ n x k := by
      funext y
      rw [Pi.sub_apply, sub_sub_sub_cancel_right]
    rw [h1]
    have h3 := condExp_sub (hmart.integrable (k + 1)) (hmart.integrable k) (futureFiltration E x k)
    have h4 := hmart.condExp_ae_eq k.le_succ
    have h5 := condExp_of_stronglyMeasurable ((futureFiltration E x).le k)
      (hmart.stronglyMeasurable k) (hmart.integrable k)
    filter_upwards [h3, h4] with y h7 h8
    rw [h7, Pi.sub_apply, h8, h5, sub_self]
    rfl



theorem lintegral_iSup_meanPath_sub_sq_le (hΦ : StronglyMeasurable Φ) (hM : ∀ z, ‖Φ z‖ ≤ M) :
    ∫⁻ y, ⨆ k, ENNReal.ofReal (‖w.meanPath Q₀ Φ n x k y - ∫ z, Φ z ∂(w.opinion Q₀ n x)‖ ^ 2)
      ∂(w.continuationLaw Q₀ n x) ≤
        ENNReal.ofReal (4 * w.tailFactor n * featureVariance (w.opinion Q₀ n x) Φ) := by
  have hi : MemLp Φ 2 (w.opinion Q₀ n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable M (ae_of_all _ hM)
  have hV : 0 ≤ featureVariance (w.opinion Q₀ n x) Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [mul_assoc]
  refine (w.boundedMartingale_meanPath Q₀ n x hΦ hM).lintegral_iSup_norm_sq_le_of_moment_le ?_
  intro K
  rw [w.integral_meanPath_sub_sq Q₀ n x hΦ hi K]
  exact mul_le_mul_of_nonneg_right (by linarith [w.prod_ge_one_sub_tailFactor n K]) hV



theorem lintegral_iSup_mean_and_square_le (hs : Summable fun k => w (n + k) ^ 2)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ∫⁻ y, ⨆ k, ENNReal.ofReal
      ((w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) ^ 2 +
        (w.meanPath Q₀ (fun z => f z ^ 2) n x k y - ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x)) ^ 2)
      ∂(w.continuationLaw Q₀ n x) ≤ ENNReal.ofReal (4 * (B ^ 2 + B ^ 4) * w.tailSum n) := by
  have hB2 (z : E) : |f z ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  have hv := (w.tailFactor_bounds hs).2
  have hv0 : 0 ≤ w.tailFactor n := by
    linarith [w.prod_ge_one_sub_tailFactor n 0, prod_range_zero fun j => 1 - w (n + j) ^ 2]
  have hT := w.tailSum_nonneg n
  have h1 := w.lintegral_iSup_meanPath_sub_sq_le Q₀ n x hf.stronglyMeasurable (M := B) hB
  have h2 := w.lintegral_iSup_meanPath_sub_sq_le Q₀ n x (hf.pow_const 2).stronglyMeasurable
    (M := B ^ 2) hB2
  have hV1 := featureVariance_mem_of_bound (q := w.opinion Q₀ n x) hf hB
  have hV2 := featureVariance_mem_of_bound (q := w.opinion Q₀ n x) (hf.pow_const 2) hB2
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  have hmeas : Measurable fun y => ⨆ k, ENNReal.ofReal
      ((w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) ^ 2) := by
    refine Measurable.iSup fun k => ?_
    have h3 := (w.boundedMartingale_meanPath Q₀ n x hf.stronglyMeasurable (M := B) hB).adapted k
    exact ((h3.mono ((futureFiltration E x).le k)).measurable.pow_const 2).ennreal_ofReal
  calc ∫⁻ y, ⨆ k, ENNReal.ofReal
        ((w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) ^ 2 +
          (w.meanPath Q₀ (fun z => f z ^ 2) n x k y - ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x)) ^ 2)
        ∂(w.continuationLaw Q₀ n x)
      ≤ ∫⁻ y, ((⨆ k, ENNReal.ofReal
            ((w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) ^ 2)) +
          ⨆ k, ENNReal.ofReal ((w.meanPath Q₀ (fun z => f z ^ 2) n x k y -
            ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x)) ^ 2)) ∂(w.continuationLaw Q₀ n x) := by
        refine lintegral_mono fun y => iSup_le fun k => ?_
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        exact add_le_add (le_iSup (fun k => ENNReal.ofReal
          ((w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) ^ 2)) k)
          (le_iSup (fun k => ENNReal.ofReal ((w.meanPath Q₀ (fun z => f z ^ 2) n x k y -
            ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x)) ^ 2)) k)
    _ ≤ ENNReal.ofReal (4 * w.tailFactor n * featureVariance (w.opinion Q₀ n x) f) +
          ENNReal.ofReal (4 * w.tailFactor n *
            featureVariance (w.opinion Q₀ n x) fun z => f z ^ 2) := by
        rw [lintegral_add_left hmeas]
        exact add_le_add h1 h2
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hV1.1)
          (mul_nonneg (by positivity) hV2.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : featureVariance (w.opinion Q₀ n x) f +
            featureVariance (w.opinion Q₀ n x) (fun z => f z ^ 2) ≤ B ^ 2 + B ^ 4 := by
          have h4 : (B ^ 2) ^ 2 = B ^ 4 := by ring
          linarith [hV1.2, hV2.2]
        calc 4 * w.tailFactor n * featureVariance (w.opinion Q₀ n x) f +
              4 * w.tailFactor n * featureVariance (w.opinion Q₀ n x) (fun z => f z ^ 2)
            = 4 * w.tailFactor n * (featureVariance (w.opinion Q₀ n x) f +
              featureVariance (w.opinion Q₀ n x) (fun z => f z ^ 2)) := by ring
          _ ≤ 4 * w.tailSum n * (B ^ 2 + B ^ 4) :=
              mul_le_mul (by linarith) h3 (add_nonneg hV1.1 hV2.1) (by positivity)
          _ = 4 * (B ^ 2 + B ^ 4) * w.tailSum n := by ring



theorem lintegral_iSup_varPath_sub_sq_le (hs : Summable fun k => w (n + k) ^ 2)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ∫⁻ y, ⨆ k, ENNReal.ofReal
      ((w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f) ^ 2)
      ∂(w.continuationLaw Q₀ n x) ≤
        ENNReal.ofReal ((1 + 4 * B ^ 2) * (4 * (B ^ 2 + B ^ 4) * w.tailSum n)) := by
  have hc : 0 ≤ 1 + 4 * B ^ 2 := by positivity
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right (w.lintegral_iSup_mean_and_square_le Q₀ n x hs hf hB)
    (ENNReal.ofReal (1 + 4 * B ^ 2)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => iSup_le fun k => ?_
  refine le_trans ?_ (mul_le_mul_right (le_iSup (fun k => ENNReal.ofReal
      ((w.meanPath Q₀ f n x k y - ∫ z, f z ∂(w.opinion Q₀ n x)) ^ 2 +
        (w.meanPath Q₀ (fun z => f z ^ 2) n x k y - ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x)) ^ 2)) k)
    (ENNReal.ofReal (1 + 4 * B ^ 2)))
  rw [← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := ∫ z, f z ∂(w.opinion Q₀ n x) with hcdef
  set d := ∫ z, f z ^ 2 ∂(w.opinion Q₀ n x) with hddef
  have h1 : w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f =
      (w.meanPath Q₀ (fun z => f z ^ 2) n x k y - d) -
        (w.meanPath Q₀ f n x k y + c) * (w.meanPath Q₀ f n x k y - c) := by
    rw [varPath, featureVariance_real_eq, featureVariance_real_eq, meanPath, meanPath]
    ring
  have h2 : |w.meanPath Q₀ f n x k y + c| ≤ 2 * B := by
    have h3 := w.abs_meanPath_le Q₀ n x hB k y
    have h4 : |c| ≤ B := abs_integral_le_of_bound hB
    linarith [abs_add_le (w.meanPath Q₀ f n x k y) c]
  have h5 : (w.meanPath Q₀ f n x k y + c) ^ 2 ≤ 4 * B ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (w.meanPath Q₀ f n x k y + c)]
  rw [h1]
  set p := w.meanPath Q₀ (fun z => f z ^ 2) n x k y - d
  set r := w.meanPath Q₀ f n x k y - c
  set s := w.meanPath Q₀ f n x k y + c
  nlinarith [sq_nonneg (s * p + r), mul_le_mul_of_nonneg_right h5
    (add_nonneg (sq_nonneg r) (sq_nonneg p))]



theorem measure_exists_varPath_ge_le (hs : Summable fun k => w (n + k) ^ 2)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    (w.continuationLaw Q₀ n x)
      {y | ∃ k, ε ≤ |w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f|} ≤
        ENNReal.ofReal ((1 + 4 * B ^ 2) * (4 * (B ^ 2 + B ^ 4) * w.tailSum n) / ε ^ 2) := by
  have h1 : {y | ∃ k, ε ≤ |w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f|} ⊆
      {y | ENNReal.ofReal (ε ^ 2) ≤ ⨆ k, ENNReal.ofReal
        ((w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f) ^ 2)} := by
    rintro y ⟨k, hk⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup (fun k => ENNReal.ofReal
      ((w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f) ^ 2)) k)
    rw [← sq_abs (w.varPath Q₀ f n x k y - _)]
    exact pow_le_pow_left₀ hε.le hk 2
  have hmeas : Measurable fun y => ⨆ k, ENNReal.ofReal
      ((w.varPath Q₀ f n x k y - featureVariance (w.opinion Q₀ n x) f) ^ 2) := by
    refine Measurable.iSup fun k => ?_
    exact ((((w.stronglyMeasurable_varPath Q₀ n x hf k).mono
      ((futureFiltration E x).le k)).measurable.sub_const _).pow_const 2).ennreal_ofReal
  have hε2 : 0 < ε ^ 2 := by positivity
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div hmeas.aemeasurable
    (ENNReal.ofReal_pos.2 hε2).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos hε2]
  exact ENNReal.div_le_div_right (w.lintegral_iSup_varPath_sub_sq_le Q₀ n x hs hf hB) _

end Maximal

section Tail

variable (n : ℕ) (x : Fin n → E) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] {Φ : E → H}



theorem integral_terminal_sub_meanPath_sq (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (w.opinion Q₀ n x)) {Θ : (ℕ → E) → H}
    (hΘ : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ Φ n x k y) atTop (𝓝 (Θ y))) (K : ℕ) :
    ∫ y, ‖Θ y - w.meanPath Q₀ Φ n x K y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
      (∏ j ∈ range K, (1 - w (n + j) ^ 2)) * w.tailFactor (n + K) *
        featureVariance (w.opinion Q₀ n x) Φ := by
  obtain ⟨T, hT2, hTc, hTa, -⟩ := w.exists_terminal Q₀ n x hΦ hi
  have he : Θ =ᵐ[w.continuationLaw Q₀ n x] T := by
    filter_upwards [hΘ, hTa] with y h1 h2
    exact tendsto_nhds_unique h1 h2
  obtain ⟨-, hmean, hvar⟩ := w.featureVariance_terminal Q₀ n x hΦ hi hTa
  have h1 : ∫ y, ‖Θ y - w.meanPath Q₀ Φ n x K y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
      ∫ y, ‖T y - w.meanPath Q₀ Φ n x K y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) :=
    integral_congr_ae (he.mono fun y hy => by simp only [hy])
  have h2 : ∫ y, ‖T y - w.meanPath Q₀ Φ n x K y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
      featureVariance (w.continuationLaw Q₀ n x) T -
        (1 - ∏ j ∈ range K, (1 - w (n + j) ^ 2)) * featureVariance (w.opinion Q₀ n x) Φ := by
    rw [featureVariance_eq hT2, hmean, ← w.integral_meanPath_sub_sq Q₀ n x hΦ hi K,
      ← orthogonality_cost ((futureFiltration E x).le K) hT2 (hTc K)]
  have h3 := w.one_sub_tailFactor_eq n K
  rw [h1, h2, hvar]
  linear_combination (-(featureVariance (w.opinion Q₀ n x) Φ)) * h3

 
theorem integral_terminal_sub_meanPath_sq_le (hs : Summable fun k => w (n + k) ^ 2)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (K : ℕ) :
    MemLp (fun y => pathTerminal (w.future Q₀ n) f x y - w.meanPath Q₀ f n x K y) 2
        (w.continuationLaw Q₀ n x) ∧
      ∫ y, (pathTerminal (w.future Q₀ n) f x y - w.meanPath Q₀ f n x K y) ^ 2
        ∂(w.continuationLaw Q₀ n x) ≤ B ^ 2 * w.tailSum (n + K) := by
  have hi : MemLp f 2 (w.opinion Q₀ n x) := memLp_of_bound hf hB
  have hΘ := w.ae_tendsto_pathTerminal Q₀ hf hB n x
  have h1 := w.integral_terminal_sub_meanPath_sq Q₀ n x hf.stronglyMeasurable hi hΘ K
  simp only [Real.norm_eq_abs, sq_abs] at h1
  refine ⟨(w.featureVariance_terminal Q₀ n x hf.stronglyMeasurable hi hΘ).1.sub
    (w.memLp_meanPath Q₀ n x hi K), ?_⟩
  have hs' : Summable fun k => w (n + K + k) ^ 2 := by
    refine ((summable_nat_add_iff K).2 hs).congr fun k => ?_
    rw [add_comm k K, add_assoc]
  have h2 := w.tailFactor_bounds hs'
  have h3 := featureVariance_mem_of_bound (q := w.opinion Q₀ n x) hf hB
  have h4 := w.prod_mem n K
  have h5 : 0 ≤ w.tailFactor (n + K) := by
    linarith [w.prod_ge_one_sub_tailFactor (n + K) 0,
      prod_range_zero fun j => 1 - w (n + K + j) ^ 2]
  rw [h1]
  calc (∏ j ∈ range K, (1 - w (n + j) ^ 2)) * w.tailFactor (n + K) *
        featureVariance (w.opinion Q₀ n x) f
      ≤ 1 * w.tailSum (n + K) * B ^ 2 :=
        mul_le_mul (mul_le_mul h4.2 h2.2 h5 zero_le_one) h3.2 h3.1
          (mul_nonneg zero_le_one (w.tailSum_nonneg _))
    _ = B ^ 2 * w.tailSum (n + K) := by ring

theorem sum_add_tailSum {n : ℕ} (hs : Summable fun k => w (n + k) ^ 2) (K : ℕ) :
    ∑ j ∈ range K, w (n + j) ^ 2 + w.tailSum (n + K) = w.tailSum n := by
  rw [tailSum, tailSum, ← hs.sum_add_tsum_nat_add K]
  congr 1
  exact tsum_congr fun k => by rw [add_comm k K, add_assoc]



noncomputable def stoppedLaw (f : E → ℝ) (n : ℕ) (x : Fin n → E) (K : ℕ) : Measure ℝ :=
  (w.continuationLaw Q₀ n x).map fun y =>
    (√(w.tailSum n))⁻¹ * (w.meanPath Q₀ f n x K y - ∫ z, f z ∂(w.opinion Q₀ n x))

instance (f : E → ℝ) (n : ℕ) (x : Fin n → E) (K : ℕ) :
    IsProbabilityMeasure (w.stoppedLaw Q₀ f n x K) := by
  unfold stoppedLaw
  infer_instance

end Tail

section Stopped

variable {N K : ℕ → ℕ}




theorem tendsto_integral_abs_variation_sub (h : w.IsRegular) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hN : Tendsto N atTop atTop) (x : ∀ i, Fin (N i) → E) {v : ℝ≥0}
    (hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v))
    (hK : Tendsto (fun i => w.tailSum (N i + K i) / w.tailSum (N i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y, |(w.tailSum (N i))⁻¹ * ∑ j ∈ range (K i),
        w (N i + j) ^ 2 * w.varPath Q₀ f (N i) (x i) j y - v|
          ∂(w.continuationLaw Q₀ (N i) (x i))) atTop (𝓝 0) := by
  have hvB : (v : ℝ) ≤ B ^ 2 :=
    le_of_tendsto' hv fun i => (featureVariance_mem_of_bound hf hB).2
  have h1 : Tendsto (fun i => √(w.tailSum (N i))) atTop (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp (w.tendsto_tailSum.comp hN)
    rwa [Real.sqrt_zero] at h2
  have h2 : Tendsto (fun i => |featureVariance (w.opinion Q₀ (N i) (x i)) f - v|) atTop (𝓝 0) := by
    have h3 := (hv.sub_const (v : ℝ)).abs
    rwa [sub_self, abs_zero] at h3
  have h3 := ((h1.const_mul (3 * B ^ 2)).add h2).add (hK.const_mul (B ^ 2))
  simp only [mul_zero, add_zero] at h3
  refine squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) h3
  have h4 := w.integral_abs_sum_varPath_sub_le Q₀ (N i) (x i) (h.summable_tail _) hf hB (h.pos _)
    v.coe_nonneg hvB (K i)
  have h5 : 1 - (∑ j ∈ range (K i), w (N i + j) ^ 2) / w.tailSum (N i) =
      w.tailSum (N i + K i) / w.tailSum (N i) := by
    have h6 := w.sum_add_tailSum (h.summable_tail (N i)) (K i)
    rw [eq_div_iff (h.pos _).ne', sub_mul, one_mul, div_mul_cancel₀ _ (h.pos _).ne']
    linarith
  rw [h5] at h4
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) h4
  simp only [mul_sum]
  congr 2
  exact sum_congr rfl fun j _ => by ring



theorem tendsto_stoppedLaw (h : w.IsRegular) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hN : Tendsto N atTop atTop) (x : ∀ i, Fin (N i) → E) {v : ℝ≥0}
    (hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v))
    (hK : Tendsto (fun i => w.tailSum (N i + K i) / w.tailSum (N i)) atTop (𝓝 0)) :
    Tendsto (fun i => (w.stoppedLaw Q₀ f (N i) (x i) (K i)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have hmeas (n : ℕ) (x : Fin n → E) (K : ℕ) : Measurable (w.meanPath Q₀ f n x K) :=
    (((w.martingale_meanPath Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB)).stronglyMeasurable
      K).mono ((futureFiltration E x).le K)).measurable
  have h1 := w.tendsto_scaledLaw Q₀ h hf hB hN x hv
  have h2 : Tendsto (fun i => (((w.continuationLaw Q₀ (N i) (x i)).map fun y =>
      (√(w.tailSum (N i)))⁻¹ * (pathTerminal (w.future Q₀ (N i)) f (x i) y -
        ∫ z, f z ∂(w.opinion Q₀ (N i) (x i)))).toProbabilityMeasure)) atTop
        (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
    refine h1.congr fun i => Subtype.ext ?_
    change w.scaledLaw Q₀ f (N i) (x i) = _
    rw [scaledLaw, terminalLaw, Measure.map_map (by fun_prop) (measurable_pathTerminal_right _ hf _)]
    rfl
  refine tendsto_map_of_lintegral_abs_sub (P := fun i => w.continuationLaw Q₀ (N i) (x i))
    (fun i => ((hmeas _ _ _).sub_const _).const_mul _)
    (fun i => ((measurable_pathTerminal_right _ hf _).sub_const _).const_mul _) h2 ?_
  have h3 : Tendsto (fun i => ENNReal.ofReal
      (B * √(w.tailSum (N i + K i) / w.tailSum (N i)))) atTop (𝓝 0) := by
    have h4 := ((Real.continuous_sqrt.tendsto 0).comp hK).const_mul B
    rw [Real.sqrt_zero, mul_zero] at h4
    have h5 := ENNReal.tendsto_ofReal h4
    rwa [ENNReal.ofReal_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun i => ?_
  obtain ⟨h4, h5⟩ := w.integral_terminal_sub_meanPath_sq_le Q₀ (N i) (x i) (h.summable_tail _) hf hB
    (K i)
  have hr : 0 < √(w.tailSum (N i)) := Real.sqrt_pos.2 (h.pos _)
  have h6 : ∫ y, |pathTerminal (w.future Q₀ (N i)) f (x i) y - w.meanPath Q₀ f (N i) (x i) (K i) y|
      ∂(w.continuationLaw Q₀ (N i) (x i)) ≤ √(B ^ 2 * w.tailSum (N i + K i)) :=
    integral_abs_le_sqrt h4 h5
  have h7 (y : ℕ → E) : |(√(w.tailSum (N i)))⁻¹ * (w.meanPath Q₀ f (N i) (x i) (K i) y -
        ∫ z, f z ∂(w.opinion Q₀ (N i) (x i))) -
      (√(w.tailSum (N i)))⁻¹ * (pathTerminal (w.future Q₀ (N i)) f (x i) y -
        ∫ z, f z ∂(w.opinion Q₀ (N i) (x i)))| =
      (√(w.tailSum (N i)))⁻¹ * |pathTerminal (w.future Q₀ (N i)) f (x i) y -
        w.meanPath Q₀ f (N i) (x i) (K i) y| := by
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.2 hr), abs_sub_comm]
  simp only [h7]
  rw [← ofReal_integral_eq_lintegral_ofReal ((h4.integrable one_le_two).abs.const_mul _)
    (ae_of_all _ fun _ => mul_nonneg (inv_pos.2 hr).le (abs_nonneg _)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h6 (inv_pos.2 hr).le).trans
    (le_of_eq ?_))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0, Real.sqrt_div (w.tailSum_nonneg _)]
  ring

end Stopped

section Quantiles

variable {P : Measure E} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in


theorem converges_scaled_quantile (h : w.IsRegular) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    {v : ℝ≥0} (hv0 : v ≠ 0)
    (hv : ConvergesInProbability P (fun n x => featureVariance (w.opinion Q₀ n x) f) v)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability P (fun n x => (√(w.tailSum n))⁻¹ *
      (lawQuantile (w.terminalLaw Q₀ f n x) p - ∫ z, f z ∂(w.opinion Q₀ n x)))
        (√v * normalQuantile p) := by
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε'
  · simp
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  set U : Set (ProbabilityMeasure ℝ) := {ν |
    |lawQuantile (ν : Measure ℝ) p - √v * normalQuantile p| < ε.toReal} with hUdef
  have hU : U ∈ 𝓝 (gaussianReal 0 v).toProbabilityMeasure := by
    have h1 := eventually_lawQuantile_le (νs := id)
      (ν := (gaussianReal 0 v).toProbabilityMeasure) tendsto_id hp.1 hp.2
      (x := √v * normalQuantile p + ε.toReal / 2) (by
        rw [Measure.coe_toProbabilityMeasure]
        exact lt_gaussianReal_real_Iio hv0 hp (by linarith))
    have h2 := eventually_lt_lawQuantile (νs := id)
      (ν := (gaussianReal 0 v).toProbabilityMeasure) tendsto_id hp.1 hp.2
      (x := √v * normalQuantile p - ε.toReal / 2) (by
        rw [Measure.coe_toProbabilityMeasure, lawQuantile_gaussianReal_var hv0 hp]
        linarith)
    filter_upwards [h1, h2] with ν h3 h4
    have h5 : |lawQuantile (ν : Measure ℝ) p - √v * normalQuantile p| < ε.toReal := by
      simp only [id] at h3 h4
      rw [abs_lt]
      constructor <;> linarith
    exact h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (w.tendsto_measure_scaledLaw_notMem Q₀ P h hf hB hv hU) (fun _ => zero_le) fun n => ?_
  refine measure_mono fun ω hω hmem => ?_
  have hr : 0 < (√(w.tailSum n))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (h.pos n))
  rw [hUdef, Set.mem_ofPred_eq, Measure.coe_toProbabilityMeasure, scaledLaw,
    lawQuantile_rescale _ hr _ hp] at hmem
  exact absurd ((ENNReal.le_ofReal_iff_toReal_le hε' (abs_nonneg _)).1 hω) (not_le.2 hmem)



theorem converges_scaled_terminal_variance (h : w.IsRegular) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hβ : Tendsto w.biasFactor atTop (𝓝 0))
    (hs : Tendsto w.sampleFactor atTop (𝓝 0)) :
    ConvergesInProbability P (fun n x => featureVariance (w.continuationLaw Q₀ n x)
      (pathTerminal (w.future Q₀ n) f x) / w.tailSum n) (featureVariance P f) := by
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have h1 := w.converges_featureVariance Q₀ (P := P) hf hB hβ hs
  have hid (n : ℕ) (x : Fin n → E) : featureVariance (w.continuationLaw Q₀ n x)
      (pathTerminal (w.future Q₀ n) f x) =
        w.tailFactor n * featureVariance (w.opinion Q₀ n x) f :=
    (w.featureVariance_terminal Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB)
      (w.ae_tendsto_pathTerminal Q₀ hf hB n x)).2.2
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε'
  · simp
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  have hsmall : ∀ᶠ n in atTop, w.tailSum n * B ^ 2 < ε.toReal / 2 := by
    have h2 := w.tendsto_tailSum.mul_const (B ^ 2)
    rw [zero_mul] at h2
    exact h2.eventually_lt_const (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h1 (ENNReal.ofReal (ε.toReal / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ)))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsmall] with n hn
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h3 := (ENNReal.le_ofReal_iff_toReal_le hε' (abs_nonneg _)).1 hω
  refine ENNReal.ofReal_le_ofReal ?_
  set V := featureVariance (w.opinion Q₀ n (samplePrefix n ω)) f with hV
  have hVm := featureVariance_mem_of_bound (q := w.opinion Q₀ n (samplePrefix n ω)) hf hB
  have hT := h.pos n
  have hb := w.tailFactor_bounds (h.summable_tail n)
  rw [hid] at h3
  have h4 : w.tailFactor n * V / w.tailSum n - featureVariance P f =
      (V - featureVariance P f) - (1 - w.tailFactor n / w.tailSum n) * V := by
    field_simp
    ring
  have h5 : 0 ≤ 1 - w.tailFactor n / w.tailSum n ∧
      1 - w.tailFactor n / w.tailSum n ≤ w.tailSum n := by
    constructor
    · rw [sub_nonneg, div_le_one hT]
      exact hb.2
    · rw [sub_le_comm, le_div_iff₀ hT]
      nlinarith [hb.1]
  have h6 : |(1 - w.tailFactor n / w.tailSum n) * V| ≤ w.tailSum n * B ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg h5.1 hVm.1)]
    exact mul_le_mul h5.2 hVm.2 hVm.1 hT.le
  rw [h4] at h3
  linarith [abs_sub (V - featureVariance P f) ((1 - w.tailFactor n / w.tailSum n) * V)]

end Quantiles

end StepWeights

end CovarianceLoss.SpectralCollapse
