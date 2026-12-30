import CovarianceLoss.GaussianInterval.QuasiMartingale
import CovarianceLoss.GaussianInterval.SquareSumLimits
import CovarianceLoss.GaussianInterval.StrongStable
import CovarianceLoss.SequenceTransfer.StableLimits













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m₀} {X Z L δ : ℕ → Ω → ℝ}

 
theorem sum_error_eq (x z : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (x j - z j + ((j : ℝ) + 1) * (z j - z (j + 1))) =
      ∑ j ∈ range n, x j - n * z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    push_cast
    ring




theorem stableLimit_of_split (hX : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (X n))
    (hXi : ∀ n, Integrable (X n) μ) (hZ : ∀ n, StronglyMeasurable[𝒢 n] (Z n))
    (hZi : ∀ n, Integrable (Z n) μ) (hXZ : ∀ n, μ[X n | 𝒢 n] =ᵐ[μ] Z n) (hL : Martingale L 𝒢 μ)
    (hδ : ∀ n, Measurable (δ n))
    (hstep : ∀ k ω, L k ω - L (k + 1) ω = Z k ω - Z (k + 1) ω + δ k ω)
    (h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ *
      ∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |X j ω - Z j ω| ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ⨆ j ∈ range n,
      ENNReal.ofReal (((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω|) ∂μ) atTop (𝓝 0))
    (h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ∑ j ∈ range n,
      ENNReal.ofReal (((j : ℝ) + 1) * |δ j ω|) ∂μ) atTop (𝓝 0))
    {U : Ω → ℝ} (hU : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω)
    (hb : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n,
      (X j ω - Z j ω + ((j : ℝ) + 1) * (Z j ω - Z (j + 1) ω)) ^ 2) atTop U) :
    StableLimit μ (fun (n : ℕ) ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω - Z n ω))
      (normalKernel hU) := by
  have hXm (n : ℕ) : Measurable (X n) := ((hX n).mono (𝒢.le _)).measurable
  have hZm (n : ℕ) : Measurable (Z n) := ((hZ n).mono (𝒢.le _)).measurable
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ → Ω → ℝ, Y = fun (n : ℕ) j ω => (√(n : ℝ))⁻¹ *
      (X j ω - Z j ω + ((j : ℝ) + 1) * (L j ω - L (j + 1) ω)) := ⟨_, rfl⟩
  have hYs (n j : ℕ) (ω : Ω) : Y n j ω =
      (√(n : ℝ))⁻¹ * (X j ω - Z j ω + ((j : ℝ) + 1) * (Z j ω - Z (j + 1) ω)) +
        (√(n : ℝ))⁻¹ * (((j : ℝ) + 1) * δ j ω) := by
    rw [hY]
    beta_reduce
    rw [hstep j ω]
    ring
  have hYm (n j : ℕ) : StronglyMeasurable[𝒢 (j + 1)] (Y n j) := by
    rw [hY]
    exact (((hX j).sub ((hZ j).mono (𝒢.mono j.le_succ))).add
      ((((hL.stronglyAdapted j).mono (𝒢.mono j.le_succ)).sub
        (hL.stronglyAdapted (j + 1))).const_mul _)).const_mul _
  have hYi (n j : ℕ) : Integrable (Y n j) μ := by
    rw [hY]
    exact (((hXi j).sub (hZi j)).add
      (((hL.integrable j).sub (hL.integrable (j + 1))).const_mul _)).const_mul _
  have hYc (n j : ℕ) : μ[Y n j | 𝒢 j] =ᵐ[μ] 0 := by
    have h4 : Y n j = (√(n : ℝ))⁻¹ • ((X j - Z j) + ((j : ℝ) + 1) • (L j - L (j + 1))) := by
      rw [hY]
      rfl
    have h5 := condExp_smul (μ := μ) (√(n : ℝ))⁻¹
      ((X j - Z j) + ((j : ℝ) + 1) • (L j - L (j + 1))) (𝒢 j)
    have h6 := condExp_add (m := 𝒢 j) ((hXi j).sub (hZi j))
      (((hL.integrable j).sub (hL.integrable (j + 1))).smul ((j : ℝ) + 1))
    have h7 := condExp_smul (μ := μ) ((j : ℝ) + 1) (L j - L (j + 1)) (𝒢 j)
    have h8 := condExp_sub (hXi j) (hZi j) (𝒢 j)
    have h9 := condExp_sub (hL.integrable j) (hL.integrable (j + 1)) (𝒢 j)
    have h10 := condExp_of_stronglyMeasurable (𝒢.le j) (hZ j) (hZi j)
    rw [h4]
    filter_upwards [h5, h6, h7, h8, h9, hXZ j, hL.condExp_ae_eq (le_refl j),
      hL.condExp_ae_eq (Nat.le_succ j)] with ω h5 h6 h7 h8 h9 h11 h12 h13
    rw [h5, Pi.smul_apply, h6, Pi.add_apply, h7, Pi.smul_apply, h8, h9, Pi.sub_apply, Pi.sub_apply,
      h10, h11, h12, h13, sub_self, sub_self, smul_zero, add_zero, smul_zero, Pi.zero_apply]
  have hAm (n : ℕ) : Measurable fun ω => ⨆ j ∈ range n, ENNReal.ofReal |X j ω - Z j ω| :=
    Measurable.iSup fun j => Measurable.iSup fun _ => ((hXm j).sub (hZm j)).norm.ennreal_ofReal
  have hBm (n : ℕ) : Measurable fun ω => ⨆ j ∈ range n,
      ENNReal.ofReal (((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω|) :=
    Measurable.iSup fun j => Measurable.iSup fun _ =>
      (((hZm j).sub (hZm (j + 1))).norm.const_mul _).ennreal_ofReal
  have hABm (n : ℕ) : Measurable fun ω => (⨆ j ∈ range n, ENNReal.ofReal |X j ω - Z j ω|) +
      ⨆ j ∈ range n, ENNReal.ofReal (((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω|) :=
    (hAm n).add (hBm n)
  have hmax : Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |Y n j ω| ∂μ) atTop (𝓝 0) := by
    have h4 := (h1.add h2).add h3
    rw [add_zero, add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => ?_
    have h5 : ENNReal.ofReal (√(n : ℝ))⁻¹ *
        (∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |X j ω - Z j ω| ∂μ) +
        ENNReal.ofReal (√(n : ℝ))⁻¹ * (∫⁻ ω, ⨆ j ∈ range n,
          ENNReal.ofReal (((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω|) ∂μ) +
        ENNReal.ofReal (√(n : ℝ))⁻¹ *
          (∫⁻ ω, ∑ j ∈ range n, ENNReal.ofReal (((j : ℝ) + 1) * |δ j ω|) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (√(n : ℝ))⁻¹ * ((⨆ j ∈ range n, ENNReal.ofReal |X j ω - Z j ω|) +
          (⨆ j ∈ range n, ENNReal.ofReal (((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω|)) +
          ∑ j ∈ range n, ENNReal.ofReal (((j : ℝ) + 1) * |δ j ω|)) ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hABm n),
        lintegral_add_left (hAm n), mul_add, mul_add]
    beta_reduce
    rw [h5]
    refine lintegral_mono fun ω => iSup₂_le fun j hj => ?_
    have h5 : |Y n j ω| ≤ (√(n : ℝ))⁻¹ * (|X j ω - Z j ω| +
        ((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω| + ((j : ℝ) + 1) * |δ j ω|) := by
      have h6 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      have h7 : (0 : ℝ) ≤ (√(n : ℝ))⁻¹ := by positivity
      rw [hYs, ← mul_add, abs_mul, abs_of_nonneg h7]
      refine mul_le_mul_of_nonneg_left ?_ h7
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [abs_mul, abs_of_nonneg h6]
      · rw [abs_mul, abs_of_nonneg h6]
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_right (add_le_add (add_le_add ?_ ?_) ?_) _
    · exact le_iSup₂ (f := fun j (_ : j ∈ range n) => ENNReal.ofReal |X j ω - Z j ω|) j hj
    · exact le_iSup₂ (f := fun j (_ : j ∈ range n) =>
        ENNReal.ofReal (((j : ℝ) + 1) * |Z j ω - Z (j + 1) ω|)) j hj
    · exact single_le_sum (f := fun j : ℕ => ENNReal.ofReal (((j : ℝ) + 1) * |δ j ω|))
        (fun j _ => zero_le) hj
  have hdr : TendstoInMeasure μ (fun (n : ℕ) ω =>
      ∑ j ∈ range n, |(√(n : ℝ))⁻¹ * (((j : ℝ) + 1) * δ j ω)|) atTop fun _ => 0 := by
    refine tendstoInMeasure_zero_of_lintegral (fun n => (Finset.measurable_fun_sum _
      fun (j : ℕ) _ => (((hδ j).const_mul _).const_mul _).norm).aestronglyMeasurable)
      (h3.congr fun n => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [abs_of_nonneg (sum_nonneg fun j _ => abs_nonneg _), mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    refine sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  have hsq : TendstoInMeasure μ (fun n ω => ∑ j ∈ range n, Y n j ω ^ 2) atTop U := by
    have h4 := tendstoInMeasure_sum_sq_add (μ := μ) (k := fun n => n) (U := U)
      (a := fun (n : ℕ) j ω =>
        (√(n : ℝ))⁻¹ * (X j ω - Z j ω + ((j : ℝ) + 1) * (Z j ω - Z (j + 1) ω)))
      (b := fun (n : ℕ) j ω => (√(n : ℝ))⁻¹ * (((j : ℝ) + 1) * δ j ω))
      (fun n j => (((hXm j).sub (hZm j)).add
        (((hZm j).sub (hZm (j + 1))).const_mul _)).const_mul _)
      (fun n j => ((hδ j).const_mul _).const_mul _) ?_ hdr
    · simpa only [← hYs] using h4
    · refine hb.congr_left fun n => ae_of_all _ fun ω => ?_
      beta_reduce
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hmain := stableLimit_nested_finite (𝒢 := 𝒢) (k := fun n => n) hYm hYi hYc hU hU0 hmax hsq
  refine SequenceTransfer.stableLimit_of_tendstoInMeasure_sub (fun n =>
    Finset.measurable_fun_sum _ fun j _ => ((hYm n j).mono (𝒢.le _)).measurable)
    (fun n => (((Finset.measurable_fun_sum _ fun j _ => hXm j).const_mul _).sub
      (hZm n)).const_mul _) hmain ?_
  refine tendstoInMeasure_iff_norm.2 fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ((tendstoInMeasure_iff_norm.1 hdr) ε hε) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  refine le_trans (Set.mem_ofPred_eq ▸ hω) ?_
  have h4 : √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω - Z n ω) - ∑ j ∈ range n, Y n j ω =
      -∑ j ∈ range n, (√(n : ℝ))⁻¹ * (((j : ℝ) + 1) * δ j ω) := by
    rw [sum_congr rfl fun j _ => hYs n j ω, sum_add_distrib, ← mul_sum,
      sum_error_eq (fun j => X j ω) (fun j => Z j ω) n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h5 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
      have h6 : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by rw [inv_mul_eq_div, Real.div_sqrt]
      rw [mul_sub, ← mul_assoc, h5, mul_sub, ← mul_assoc, h6]
      ring
  rw [sub_zero, sub_zero, h4, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_sum_le_sum_abs _ _).trans (le_abs_self _)

omit [IsProbabilityMeasure μ] in
 
theorem tendsto_sqrt_succ_mul {a : ℕ → ℝ≥0∞} (h : Tendsto a atTop (𝓝 0))
    (h' : Tendsto (fun n : ℕ => ENNReal.ofReal √(n : ℝ) * a n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal √((n : ℝ) + 1) * a n) atTop (𝓝 0) := by
  have h1 := h'.add h
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have h2 : √((n : ℝ) + 1) ≤ √(n : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
  calc ENNReal.ofReal √((n : ℝ) + 1) * a n ≤ ENNReal.ofReal (√(n : ℝ) + 1) * a n :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
    _ = ENNReal.ofReal √(n : ℝ) * a n + a n := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]





theorem stronglyStableLimit_of_drift (hZa : StronglyAdapted 𝒢 Z) (hZ : UniformIntegrable Z 1 μ)
    (hδ : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞)
    (hrate : Tendsto (fun n : ℕ => ENNReal.ofReal √(n : ℝ) * ∫⁻ ω, tailDrift μ 𝒢 Z n ω ∂μ) atTop
      (𝓝 0)) {Z' : Ω → ℝ} (hZ' : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω)))
    {V : Ω → ℝ} (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hc : Tendsto (fun n : ℕ => ENNReal.ofReal √((n : ℝ) + 1) *
      ∫⁻ ω, ⨆ j, ENNReal.ofReal |Z (n + j) ω - Z (n + j + 1) ω| ∂μ) atTop (𝓝 0))
    (hd : TendstoInMeasure μ (fun (n : ℕ) ω => ((n : ℝ≥0∞) + 1) *
      ∑' j, ENNReal.ofReal ((Z (n + j) ω - Z (n + j + 1) ω) ^ 2)) atTop
        fun ω => ENNReal.ofReal (V ω)) :
    StronglyStableLimit μ (fun n => 𝒢 n) (fun (n : ℕ) ω => √(n : ℝ) * (Z n ω - Z' ω))
      (normalKernel hV) := by
  have hZi (n : ℕ) : Integrable (Z n) μ := memLp_one_iff_integrable.1 (hZ.memLp one_ne_zero n)
  have hZm (n : ℕ) : Measurable (Z n) := ((hZa n).mono (𝒢.le n)).measurable
  obtain ⟨hZ'i, h1, h2⟩ := tendsto_eLpNorm_of_drift hZ hδ hZ'
  have hrate' := tendsto_sqrt_succ_mul (tendsto_lintegral_tailDrift hδ) hrate
  have hs (n : ℕ) : (0 : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_nonneg _
  have hstep (n j : ℕ) (ω : Ω) : √((n : ℝ) + 1) *
      (martingalePart Z 𝒢 μ (n + j) ω - martingalePart Z 𝒢 μ (n + j + 1) ω) =
      √((n : ℝ) + 1) * (Z (n + j) ω - Z (n + j + 1) ω) +
        √((n : ℝ) + 1) * condDrift μ 𝒢 Z (n + j) ω := by
    rw [martingalePart_sub_succ, mul_add]
  have hIm (n : ℕ) : Measurable fun ω => ⨆ j, ENNReal.ofReal |Z (n + j) ω - Z (n + j + 1) ω| :=
    Measurable.iSup fun j => ((hZm (n + j)).sub (hZm (n + j + 1))).norm.ennreal_ofReal
  have hRm (n : ℕ) : AEMeasurable (fun ω => √((n : ℝ) + 1) *
      (∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω) +
        (√(n : ℝ) - √((n : ℝ) + 1)) * (Z n ω - Z' ω)) μ :=
    (((Finset.measurable_fun_sum _ fun k _ => measurable_condDrift k).aemeasurable.sub
      (aestronglyMeasurable_totalDrift hδ).aemeasurable).const_mul _).add
        (((hZm n).aemeasurable.sub hZ'i.aestronglyMeasurable.aemeasurable).const_mul _)
  have hmain := stronglyStableLimit_martingale_tail (b := fun n : ℕ => √((n : ℝ) + 1))
    (R := fun (n : ℕ) ω => √((n : ℝ) + 1) *
      (∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω) +
        (√(n : ℝ) - √((n : ℝ) + 1)) * (Z n ω - Z' ω))
    (martingale_martingalePart hZa hZi) (hZ'i.sub (integrable_totalDrift hδ)) h2 hV hV0 hRm ?_ ?_ ?_
  · have h3 : (fun (n : ℕ) ω => √(n : ℝ) * (Z n ω - Z' ω)) = fun (n : ℕ) ω => √((n : ℝ) + 1) *
        (martingalePart Z 𝒢 μ n ω - (Z' - totalDrift μ 𝒢 Z) ω) +
        (√((n : ℝ) + 1) * (∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω) +
          (√(n : ℝ) - √((n : ℝ) + 1)) * (Z n ω - Z' ω)) := by
      funext n ω
      rw [martingalePart_apply, Pi.sub_apply]
      ring
    rw [h3]
    exact hmain
  · refine tendstoInMeasure_zero_of_lintegral (fun n => (hRm n).aestronglyMeasurable) ?_
    have h4 := hrate'.add h1
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => ?_
    beta_reduce
    rw [eLpNorm_one_eq_lintegral_eNorm ((hZi n).sub hZ'i).aestronglyMeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((measurable_tailDrift n).const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_tailDrift_ne_top hδ] with ω hω
    have h5 : |√(n : ℝ) - √((n : ℝ) + 1)| ≤ 1 := by
      have h6 : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      have h7 : √((n : ℝ) + 1) ≤ √(n : ℝ) + 1 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine (ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add (abs_mul _ _).le
      ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) h5))))).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_nonneg (hs n), Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    exact add_le_add (mul_le_mul_right (ofReal_abs_sum_sub_totalDrift_le hω n) _) le_rfl
  · have h4 := hc.add hrate'
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => ?_
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left ((hIm n).const_mul _)]
    refine lintegral_mono fun ω => iSup_le fun j => ?_
    rw [hstep]
    refine (ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add
      (abs_mul _ _).le (abs_mul _ _).le))).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hs n)]
    exact add_le_add (mul_le_mul_right (le_iSup (fun j =>
      ENNReal.ofReal |Z (n + j) ω - Z (n + j + 1) ω|) j) _) (mul_le_mul_right
        (le_tsum (fun j => ENNReal.ofReal |condDrift μ 𝒢 Z (n + j) ω|) j) _)
  · simp only [hstep]
    refine tendstoInMeasure_tsum_sq_add
      (a := fun (n : ℕ) j ω => √((n : ℝ) + 1) * (Z (n + j) ω - Z (n + j + 1) ω))
      (b := fun (n : ℕ) j ω => √((n : ℝ) + 1) * condDrift μ 𝒢 Z (n + j) ω)
      (fun n j => ((hZm (n + j)).sub (hZm (n + j + 1))).const_mul _)
      (fun n j => (measurable_condDrift (n + j)).const_mul _) hV ?_ ?_
    · refine hd.congr_left fun n => ae_of_all _ fun ω => ?_
      beta_reduce
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    · refine hrate'.congr fun n => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [tailDrift, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [abs_mul, abs_of_nonneg (hs n), ENNReal.ofReal_mul (hs n)]

end CovarianceLoss.GaussianInterval
