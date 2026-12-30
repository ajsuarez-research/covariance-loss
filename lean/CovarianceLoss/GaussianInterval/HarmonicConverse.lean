import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.GaussianInterval.VarianceCeiling











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology




structure TerminalBounds (ν : Measure ℝ) (s B V L : ℝ) (n : ℕ) : Prop where
  loss_nonneg : 0 ≤ L
  variance_identity : ∫ y, (√n * (y - ∫ z, z ∂ν)) ^ 2 ∂ν = n / (s + 1) * V - L
  fourth_moment : ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂ν)) ^ 4) ∂ν ≤
    ENNReal.ofReal (64 * B ^ 4)
  gaussian : ∀ v : ℝ, 0 ≤ v → v ≤ B ^ 2 → ∀ t : ℝ,
    ‖charFun (ν.map fun y => √n * (y - ∫ z, z ∂ν)) t - (Real.exp (-(t ^ 2 / 2 * v)) : ℂ)‖ ≤
      HarmonicPath.gaussianError t B s L |V - v| n

section Path

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ} {Θ : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem HarmonicPath.pathLoss_nonneg (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (n : ℕ) :
    0 ≤ pathLoss μ D s n := by
  refine mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun k => ?_)
  exact div_nonneg (integral_nonneg_of_ae (h.loss_nonneg k)) (by positivity)

 
theorem HarmonicPath.terminalBounds (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) :
    TerminalBounds (μ.map Θ) s B (w - c ^ 2) (pathLoss μ D s n) n := by
  have hm : AEMeasurable Θ μ := (h.memLp_terminal hΘ 1).aestronglyMeasurable.aemeasurable
  have hc : ∫ z, z ∂(μ.map Θ) = c := by
    rw [integral_map hm (by fun_prop)]
    exact h.integral_terminal hΘ
  refine ⟨h.pathLoss_nonneg hs n, ?_, ?_, fun v hv hvB t => ?_⟩
  · rw [hc, integral_map hm (by fun_prop)]
    exact h.integral_terminal_sq hs hΘ n
  · rw [hc, lintegral_map' (by fun_prop) hm]
    exact h.lintegral_terminal_pow_four_le hs hΘ hn
  · have h1 := h.norm_integral_cexp_terminal_sub_le hs hΘ hn hv hvB t
    rw [hc, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map hm (by fun_prop)]
    simpa only [Complex.ofReal_mul] using h1

end Path

section Family

variable {E : Type*} [MeasurableSpace E] {κ : ∀ n, Kernel (Fin n → E) ℝ} {a B : ℝ}
  {V L : ∀ n, (Fin n → E) → ℝ}

 
theorem fourth_moment_le_of_terminalBounds
    (h : ∀ n x, TerminalBounds (κ n x) (a + n) B (V n x) (L n x) n) (n : ℕ) (x : Fin n → E) :
    ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤
      ((64 * B ^ 4).toNNReal : ℝ≥0) :=
  (h n x).fourth_moment

 
theorem hasCovarianceLoss_of_terminalBounds (ha : 0 ≤ a)
    (h : ∀ n x, TerminalBounds (κ n x) (a + n) B (V n x) (L n x) n) :
    HasCovarianceLoss κ a V L where
  mass_nonneg := ha
  loss_nonneg n x := (h n x).loss_nonneg
  identity n x := (h n x).variance_identity



theorem tendsto_gaussianError (ha : 0 ≤ a) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {l δ : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (t B : ℝ) :
    Tendsto (fun j => HarmonicPath.gaussianError t B (a + m j) (l j) (δ j) (m j)) atTop (𝓝 0) := by
  have hm' : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h1 : Tendsto (fun j => (√(a + m j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ a hm'))
  have h2 : Tendsto (fun j => 1 - (m j : ℝ) * (a + m j + 1)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j => (a + 1) * (a + m j + 1)⁻¹) atTop (𝓝 0) := by
      have h4 := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_atTop_add_const_left _ a hm'))).const_mul (a + 1)
      rwa [mul_zero] at h4
    refine h3.congr fun j => ?_
    have h5 : a + m j + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hc : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (t ^ 2 / 2 * B ^ 2) *
      ((4 * |t| ^ 3 * (2 * B * p.1) + t ^ 4 * (2 * B * p.1) ^ 2 / 4) * B ^ 2 +
        t ^ 2 / 2 * (5 * B ^ 2 * p.1 + 2 * p.2.1 + (B ^ 2 * p.2.2.1 + p.2.2.2))) := by
    fun_prop
  have h3 := (hc.tendsto (0, 0, 0, 0)).comp
    (h1.prodMk_nhds (hl.prodMk_nhds (h2.prodMk_nhds hδ)))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_mul] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, HarmonicPath.gaussianError, div_eq_mul_inv]

variable [∀ n, IsMarkovKernel (κ n)]




theorem exists_wassersteinTwo_lt (ha : 0 ≤ a)
    (h : ∀ n x, TerminalBounds (κ n x) (a + n) B (V n x) (L n x) n) {v : ℝ≥0}
    (hvB : (v : ℝ) ≤ B ^ 2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E, |V n x - v| ≤ δ → L n x ≤ δ →
      wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 v) < ε := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ j : ℕ, ∃ n, j ≤ n ∧ ∃ x : Fin n → E, |V n x - v| ≤ 1 / ((j : ℝ) + 1) ∧
      L n x ≤ 1 / ((j : ℝ) + 1) ∧
        ε ≤ wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 v) := fun j => by
    obtain ⟨n, hn, x, h2, h3, h4⟩ := hcon (1 / ((j : ℝ) + 1)) (by positivity) j
    exact ⟨n, hn, x, h2, h3, h4⟩
  choose m hm x hV hL hW using h1
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hone : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLt : Tendsto (fun j => L (m j) (x j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => (h _ _).loss_nonneg) hL hone
  have hVt : Tendsto (fun j => |V (m j) (x j) - v|) atTop (𝓝 0) :=
    squeeze_zero (fun j => abs_nonneg _) hV hone
  have hweak : Tendsto (fun j => (centredErrorLaw κ (m j) (x j)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simp only [Measure.coe_toProbabilityMeasure]
    have hg : charFun (gaussianReal 0 v) t = (Real.exp (-(t ^ 2 / 2 * v)) : ℂ) := by
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hg, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (h (m j) (x j)).gaussian v v.coe_nonneg hvB t)
      (tendsto_gaussianError ha hmt hLt hVt t B)
  have hsec : Tendsto (fun j => ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(centredErrorLaw κ (m j) (x j))) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 v))) := by
    have h2 : Tendsto (fun j => (m j : ℝ) / (a + m j + 1) * V (m j) (x j) - L (m j) (x j)) atTop
        (𝓝 (v : ℝ)) := by
      have h3 : Tendsto (fun j => (m j : ℝ) / (a + m j + 1)) atTop (𝓝 1) := by
        have h4 : Tendsto (fun j => 1 - (a + 1) * (a + m j + 1)⁻¹) atTop (𝓝 1) := by
          have h5 := ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
            (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hmt)))).const_mul
              (a + 1)).const_sub (1 : ℝ)
          simpa using h5
        refine h4.congr fun j => ?_
        have h5 : a + m j + 1 ≠ 0 := by positivity
        field_simp
        ring
      have h4 : Tendsto (fun j => V (m j) (x j)) atTop (𝓝 (v : ℝ)) :=
        tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using hVt)
      have h5 := (h3.mul h4).sub hLt
      rwa [one_mul, sub_zero] at h5
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
    rw [ENNReal.ofReal_coe_nnreal] at h3
    rw [lintegral_sq_gaussianReal]
    refine h3.congr fun j => ?_
    rw [Function.comp_apply, lintegral_sq_centredErrorLaw (fourth_moment_le_of_terminalBounds h),
      (h (m j) (x j)).variance_identity]
  have hfin : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 v) ≠ ∞ := by
    rw [lintegral_sq_gaussianReal]
    exact ENNReal.coe_ne_top
  have hlim := tendsto_wassersteinTwo_of_second_moment hweak
    (by simpa only [Measure.coe_toProbabilityMeasure] using hsec)
    (by simpa only [Measure.coe_toProbabilityMeasure] using hfin)
  simp only [Measure.coe_toProbabilityMeasure] at hlim
  exact absurd (ge_of_tendsto' hlim hW) (not_le.2 hε)

variable {P : Measure E}



theorem vanishes_centred_of_terminalBounds (ha : 0 ≤ a)
    (h : ∀ n x, TerminalBounds (κ n x) (a + n) B (V n x) (L n x) n) {v : ℝ≥0}
    (hvB : (v : ℝ) ≤ B ^ 2) (hV : ConvergesInProbability P V v)
    (hL : ConvergesInProbability P L 0) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 v) := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_lt ha h hvB hε
  have h1 := (hV (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)).add
    (hL (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [mem_union, not_or] at hcon
  simp only [mem_ofPred_eq, not_le, sub_zero] at hcon hω
  refine absurd hω (not_le.2 (hN n hn _ ?_ ?_))
  · exact ((ENNReal.ofReal_lt_ofReal_iff hδ).1 hcon.1).le
  · exact (le_abs_self _).trans ((ENNReal.ofReal_lt_ofReal_iff hδ).1 hcon.2).le

 
theorem loss_le_wassersteinTwo (ha : 0 ≤ a)
    (h : ∀ n x, TerminalBounds (κ n x) (a + n) B (V n x) (L n x) n) (v : ℝ≥0) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    ENNReal.ofReal |L n x - 0| ≤ ENNReal.ofReal |V n x - v| + ENNReal.ofReal (2 * √v) *
      wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 v) := by
  set T := wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 v) with hT
  set s := ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) with hs
  have hs0 : 0 ≤ s := integral_nonneg fun y => sq_nonneg _
  have hL := (h n x).loss_nonneg
  have h1 : s + L n x ≤ V n x := (hasCovarianceLoss_of_terminalBounds ha h).variance_le hn x
  rw [sub_zero, abs_of_nonneg hL]
  have hroot : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ (1 / 2 : ℝ) = ENNReal.ofReal √r := fun r hr => by
    rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), ← Real.sqrt_eq_rpow]
  rcases eq_or_ne T ∞ with hTt | hTt
  · rcases eq_or_ne (v : ℝ) 0 with hv | hv
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      rw [hv, sub_zero]
      exact (by linarith : L n x ≤ V n x).trans (le_abs_self _)
    · have h2 : 0 < √(v : ℝ) := Real.sqrt_pos.2 (lt_of_le_of_ne v.coe_nonneg (Ne.symm hv))
      rw [hTt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]
      exact le_top
  have h2 := second_moment_rpow_le (gaussianReal 0 v) (centredErrorLaw κ n x)
  rw [lintegral_sq_gaussianReal,
    lintegral_sq_centredErrorLaw (fourth_moment_le_of_terminalBounds h), ← hs, hroot s hs0,
    ← ENNReal.ofReal_coe_nnreal, hroot _ v.coe_nonneg, wassersteinTwo_comm, ← hT,
    ← ENNReal.ofReal_toReal hTt, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [← ENNReal.ofReal_toReal hTt, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have h4 : √s ^ 2 = s := Real.sq_sqrt hs0
  have h5 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have h6 : 0 ≤ √(v : ℝ) := Real.sqrt_nonneg _
  have h7 : 0 ≤ √s := Real.sqrt_nonneg s
  have h8 : V n x - v ≤ |V n x - v| := le_abs_self _
  have h9 : (v : ℝ) - s ≤ 2 * √v * T.toReal := by
    rcases le_total √(v : ℝ) √s with h10 | h10
    · have h11 : (v : ℝ) ≤ s := by
        rw [← h3, ← h4]
        exact pow_le_pow_left₀ h6 h10 2
      have h12 : 0 ≤ 2 * √(v : ℝ) * T.toReal := by positivity
      linarith
    · nlinarith [mul_nonneg h6 h5]
  linarith




theorem converges_loss_iff_vanishes_centred (ha : 0 ≤ a)
    (h : ∀ n x, TerminalBounds (κ n x) (a + n) B (V n x) (L n x) n) {v : ℝ≥0}
    (hvB : (v : ℝ) ≤ B ^ 2) (hV : ConvergesInProbability P V v) :
    ConvergesInProbability P L 0 ↔ VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 v) := by
  refine ⟨vanishes_centred_of_terminalBounds ha h hvB hV, fun hW => ?_⟩
  refine VanishesInProbability.of_le_add hV
    (hW.const_mul (c := ENNReal.ofReal (2 * √v)) ENNReal.ofReal_ne_top) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn x
  exact loss_le_wassersteinTwo ha h v hn x

end Family

end CovarianceLoss.GaussianInterval
