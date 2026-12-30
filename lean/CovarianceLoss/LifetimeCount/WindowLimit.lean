import CovarianceLoss.LifetimeCount.WindowTimes





















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Tools

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem lintegral_Ioi_div_sq {M D : ℝ} (hM : 0 ≤ M) (hD : 0 < D) :
    ∫⁻ t in Set.Ioi D, ENNReal.ofReal (M / t ^ 2) = ENNReal.ofReal (M / D) := by
  have h1 : Set.EqOn (fun t : ℝ => M * t ^ (-2 : ℝ)) (fun t => M / t ^ 2) (Set.Ioi D) := by
    intro t ht
    have ht' : (0 : ℝ) < t := hD.trans ht
    simp only [Real.rpow_neg ht'.le, div_eq_mul_inv, Real.rpow_two]
  have h2 : IntegrableOn (fun t : ℝ => M / t ^ 2) (Set.Ioi D) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hD).const_mul M)
      h1 measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by positivity),
    ← setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hD]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

 
theorem integral_abs_toReal_sub_le {W G : Ω → ℝ≥0∞} {w : Ω → ℝ} {c : ℝ} (hG : Measurable G)
    (hw : ∀ ω, 0 ≤ w ω) (h : ∀ ω, W ω = ENNReal.ofReal (w ω) + G ω) (hc : 0 ≤ c)
    (hE : ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal c) :
    Integrable (fun ω => (W ω).toReal - w ω) μ ∧ ∫ ω, |(W ω).toReal - w ω| ∂μ ≤ c := by
  have h1 : ∫⁻ ω, G ω ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have h2 : ∀ᵐ ω ∂μ, (W ω).toReal - w ω = (G ω).toReal := by
    filter_upwards [ae_lt_top hG h1] with ω hω
    rw [h, ENNReal.toReal_add ENNReal.ofReal_ne_top hω.ne, ENNReal.toReal_ofReal (hw ω),
      add_sub_cancel_left]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hG.aemeasurable h1).congr
    (h2.mono fun ω hω => hω.symm), ?_⟩
  have h3 : ∫ ω, |(W ω).toReal - w ω| ∂μ = ∫ ω, (G ω).toReal ∂μ :=
    integral_congr_ae (h2.mono fun ω hω => by
      simp only [hω, abs_of_nonneg ENNReal.toReal_nonneg])
  rw [h3, integral_toReal hG.aemeasurable (ae_lt_top hG h1)]
  exact ENNReal.toReal_le_of_le_ofReal hc hE

 
theorem integrable_comp_lipschitz [IsFiniteMeasure μ] {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    Integrable (fun ω => g (Y ω)) μ := by
  refine ((integrable_const ‖g 0‖).add (hY.norm.const_mul (K : ℝ))).mono'
    (hg.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have h1 := norm_le_norm_add_norm_sub' (g (Y ω)) (g 0)
  have h2 := hg.norm_sub_le (Y ω) 0
  rw [sub_zero] at h2
  exact h1.trans (add_le_add le_rfl h2)

 
theorem abs_integral_comp_sub_le [IsFiniteMeasure μ] {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {Y U : Ω → ℝ} (hU : Integrable U μ) (hYU : Integrable (fun ω => Y ω - U ω) μ) :
    |(∫ ω, g (Y ω) ∂μ) - ∫ ω, g (U ω) ∂μ| ≤ K * ∫ ω, |Y ω - U ω| ∂μ := by
  have hY : Integrable Y μ := (hYU.add hU).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  rw [← integral_sub (integrable_comp_lipschitz hg hY) (integrable_comp_lipschitz hg hU),
    ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hYU.abs.const_mul _)
    (ae_of_all _ fun ω => hg.norm_sub_le (Y ω) (U ω))

end Tools

section Count

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {e : ℕ → Ω → ℝ} {M d D ε : ℝ}

omit [IsProbabilityMeasure μ] in
theorem nonneg_of_fourth_moment (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂μ ≤ M) :
    0 ≤ M :=
  (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => (by decide : Even 4).pow_nonneg _)).trans
    (h4 1 one_pos)



theorem measureReal_lt_ceil_le (h0 : ∀ n ω, 0 ≤ e n ω)
    (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂μ ≤ M) {t : ℝ} (ht : 0 < t)
    (hε : 0 < ε) :
    μ.real {ω | ε < e ⌈t / ε ^ 2⌉₊ ω} ≤ M / (ε ^ 4 * (⌈t / ε ^ 2⌉₊ : ℝ) ^ 2) ∧
      M / (ε ^ 4 * (⌈t / ε ^ 2⌉₊ : ℝ) ^ 2) ≤ M / t ^ 2 := by
  have hn : 0 < ⌈t / ε ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hn' : (0 : ℝ) < ⌈t / ε ^ 2⌉₊ := by exact_mod_cast hn
  constructor
  · have h1 : ∫ ω, e ⌈t / ε ^ 2⌉₊ ω ^ 4 ∂μ ≤ M / (⌈t / ε ^ 2⌉₊ : ℝ) ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      exact h4 _ hn
    refine ((measureReal_lt_le_min (h0 _) (hi _) h1 hε).trans (min_le_right _ _)).trans_eq ?_
    rw [div_div, mul_comm]
  · refine div_le_div_of_nonneg_left (nonneg_of_fourth_moment h4) (by positivity) ?_
    have h2 : t ≤ ⌈t / ε ^ 2⌉₊ * ε ^ 2 := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)
    refine (pow_le_pow_left₀ ht.le h2 2).trans_eq ?_
    ring

 
theorem lintegral_exceedances_ne_top (he : ∀ n, Measurable (e n)) (h0 : ∀ n ω, 0 ≤ e n ω)
    (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂μ ≤ M) (hε : 0 < ε) :
    ∫⁻ ω, exceedances e ε ω ∂μ ≠ ∞ := by
  have hM := nonneg_of_fourth_moment h4
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_exceedances_le he h0 hi
    (C := max (∫ ω, e 0 ω ^ 4 ∂μ) (4 * M)) ((by positivity : 0 ≤ 4 * M).trans (le_max_right _ _))
    (fun n => ?_) hε)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_add, one_pow, div_one]
    exact le_max_left _ _
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : 0 ≤ ∫ ω, e n ω ^ 4 ∂μ :=
      integral_nonneg fun ω => (by decide : Even 4).pow_nonneg _
    have h6 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    rw [le_div_iff₀' (by positivity)]
    refine le_trans ?_ (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right h6 h5, h4 n hn]




theorem integral_abs_exceedances_sub_windowTime_le (he : ∀ n, Measurable (e n))
    (h0 : ∀ n ω, 0 ≤ e n ω) (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, e n ω ^ 4 ∂μ ≤ M) (hd : 0 < d) (hD : d ≤ D)
    (hε : 0 < ε) :
    Integrable (fun ω => ε ^ 2 * (exceedances e ε ω).toReal - windowTime e d D ε ω) μ ∧
      ∫ ω, |ε ^ 2 * (exceedances e ε ω).toReal - windowTime e d D ε ω| ∂μ ≤
        d + ε ^ 2 + M / D := by
  have hD0 : 0 < D := hd.trans_le hD
  have hM := nonneg_of_fourth_moment h4
  have hS : MeasurableSet {q : ℝ × Ω | ε < e ⌈q.1 / ε ^ 2⌉₊ q.2} :=
    measurableSet_lt measurable_const (measurable_comp_ceil he (ε ^ 2))
  have hvol (J : Set ℝ) (ω : Ω) : ∫⁻ t in J, {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω}.indicator 1 t =
      volume.restrict J {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} :=
    lintegral_indicator_one (measurableSet_ceil_section e ε ω)
  have hm (J : Set ℝ) : Measurable fun ω => volume.restrict J {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} :=
    measurable_measure_prodMk_right hS
  have hm0 : Measurable fun ω => ENNReal.ofReal (ε ^ 2) * {ω | ε < e 0 ω}.indicator 1 ω :=
    (measurable_one.indicator (measurableSet_lt measurable_const (he 0))).const_mul _
  have h1 : ∫⁻ ω, ENNReal.ofReal (ε ^ 2) * {ω | ε < e 0 ω}.indicator 1 ω ∂μ ≤
      ENNReal.ofReal (ε ^ 2) := by
    refine (lintegral_mono fun ω => mul_le_of_le_one_right' (Set.indicator_le_self' (fun _ _ =>
      zero_le) ω)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have h2 : ∫⁻ ω, volume.restrict (Set.Ioo 0 d) {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} ∂μ ≤
      ENNReal.ofReal d := by
    refine (lintegral_mono fun ω => measure_mono (Set.subset_univ _)).trans_eq ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, lintegral_const, measure_univ,
      mul_one]
  have h3 : ∫⁻ ω, volume.restrict (Set.Ioi D) {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} ∂μ ≤
      ENNReal.ofReal (M / D) := by
    refine (lintegral_measure_section (μ := μ) (ρ := volume.restrict (Set.Ioi D)) hS).trans_le ?_
    rw [← lintegral_Ioi_div_sq hM hD0]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have h5 := measureReal_lt_ceil_le h0 hi h4 (hD0.trans ht) hε
    change μ {ω | ε < e ⌈t / ε ^ 2⌉₊ ω} ≤ _
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h5.1.trans h5.2)
  have h5 := integral_abs_toReal_sub_le (μ := μ)
    (W := fun ω => ENNReal.ofReal (ε ^ 2) * exceedances e ε ω)
    (G := fun ω => (volume.restrict (Set.Ioo 0 d) {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω} +
      ENNReal.ofReal (ε ^ 2) * {ω | ε < e 0 ω}.indicator 1 ω) +
        volume.restrict (Set.Ioi D) {t : ℝ | ε < e ⌈t / ε ^ 2⌉₊ ω})
    (w := windowTime e d D ε) (c := d + ε ^ 2 + M / D) (((hm _).add hm0).add (hm _))
    (fun ω => (windowTime_mem e hD ε ω).1) (fun ω => ?_) (by positivity) ?_
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ε)] using h5
  · rw [sq_mul_exceedances_eq e hε, lintegral_Ioi_split hd hD, ofReal_windowTime,
      hvol (Set.Ioo 0 d), hvol (Set.Ioi D)]
    abel
  · rw [lintegral_add_right _ (hm _), lintegral_add_right _ hm0,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hd.le (sq_nonneg ε)]
    exact add_le_add (add_le_add h2 h1) h3

end Count

section Path

variable {Ω' H : Type*} {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H} {d D : ℝ}

theorem IsBrownianPath.integrable_sq_norm (hB : IsBrownianPath ν S B) :
    Integrable (fun ω => ‖B 1 ω‖ ^ 2) ν :=
  hB.memLp_eval_one.integrable_norm_pow two_ne_zero

theorem IsBrownianPath.integrable_max (hB : IsBrownianPath ν S B) (D : ℝ) :
    Integrable (fun ω => max (‖B 1 ω‖ ^ 2 - D) 0) ν :=
  (hB.integrable_sq_norm.sub (integrable_const D)).pos_part



theorem IsBrownianPath.mean_timeOutside (hB : IsBrownianPath ν S B) :
    ∫⁻ ω, ENNReal.ofReal (timeOutside (normSeminorm ℝ H) B 0 ω) ∂ν =
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t < ‖B t.toNNReal ω‖} ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t < ‖B t.toNNReal ω‖} =
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t < ‖B 1 ω‖ ^ 2} ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t < ‖B 1 ω‖ ^ 2} =
        ENNReal.ofReal (∫ ω, ‖B 1 ω‖ ^ 2 ∂ν) := by
  have h1 := lintegral_timeOutside (ν := ν) (p := normSeminorm ℝ H) hB continuous_norm le_rfl
  have h2 := lintegral_measure_lt (ν := ν) (hB.integrable_sq_norm.aemeasurable)
    (ae_of_all _ fun ω => sq_nonneg ‖B 1 ω‖)
  have h3 : ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t < ‖B t.toNNReal ω‖} =
      ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t < ‖B 1 ω‖ ^ 2} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    refine hB.measure_seminorm_rel (p := normSeminorm ℝ H) continuous_norm ht' (r := (· < ·))
      (measurableSet_lt measurable_fst measurable_snd) fun y hy => ?_
    have h6 : √t * √t = t := Real.mul_self_sqrt ht'.le
    rw [← Real.sqrt_lt ht'.le hy]
    exact ⟨fun h => lt_of_mul_lt_mul_left (h6.trans_lt h) (Real.sqrt_nonneg t),
      fun h => h6.symm.trans_lt (mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 ht'))⟩
  refine ⟨?_, h3, ?_⟩
  · rw [h1, h3, h2]
    simp only [sub_zero]
    rfl
  · rw [h2, ofReal_integral_eq_lintegral_ofReal hB.integrable_sq_norm
      (ae_of_all _ fun ω => sq_nonneg _)]

 
theorem IsBrownianPath.lintegral_measure_level (hB : IsBrownianPath ν S B) (hd : 0 < d) (D : ℝ) :
    ∫⁻ t in Set.Icc d D, ν {ω | ‖B t.toNNReal ω‖ = t} =
        ∫⁻ t in Set.Icc d D, ν {ω | ‖B 1 ω‖ ^ 2 = t} ∧
      ∫⁻ t in Set.Icc d D, ν {ω | ‖B 1 ω‖ ^ 2 = t} = 0 := by
  have h1 : ∫⁻ t in Set.Icc d D, ν {ω | ‖B t.toNNReal ω‖ = t} =
      ∫⁻ t in Set.Icc d D, ν {ω | ‖B 1 ω‖ ^ 2 = t} := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have ht' : (0 : ℝ) < t := hd.trans_le ht.1
    refine hB.measure_seminorm_rel (p := normSeminorm ℝ H) continuous_norm ht'
      (r := fun x y => y = x) (measurableSet_eq_fun measurable_snd measurable_fst) fun y hy => ?_
    have h2 : √t * √t = t := Real.mul_self_sqrt ht'.le
    have h3 : √t ≠ 0 := (Real.sqrt_pos.2 ht').ne'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [mul_left_cancel₀ h3 (h.trans h2.symm), sq, h2]
    · rw [← Real.sqrt_sq hy, h, h2]
  refine ⟨h1, h1.symm.trans ((lintegral_congr_ae ?_).trans lintegral_zero)⟩
  exact ae_restrict_of_ae_restrict_of_subset (t := Set.Ioi 0) (fun s hs => hd.trans_le hs.1)
    (hB.ae_measure_level_eq_zero (p := normSeminorm ℝ H) continuous_norm)

 
theorem integral_abs_timeOutside_sub_windowOutside_le (hB : IsBrownianPath ν S B) (hd : 0 < d)
    (hD : d ≤ D) :
    Integrable (fun ω => timeOutside (normSeminorm ℝ H) B 0 ω - windowOutside B d D ω) ν ∧
      ∫ ω, |timeOutside (normSeminorm ℝ H) B 0 ω - windowOutside B d D ω| ∂ν ≤
        d + ∫ ω, max (‖B 1 ω‖ ^ 2 - D) 0 ∂ν := by
  have hp : Continuous (normSeminorm ℝ H) := continuous_norm
  have hS := hB.measurableSet_outside
  have hsec (ω : Ω') : MeasurableSet {t : ℝ | t < ‖B t.toNNReal ω‖} := measurable_prodMk_right hS
  have hvol (J : Set ℝ) (ω : Ω') : ∫⁻ t in J, {t : ℝ | t < ‖B t.toNNReal ω‖}.indicator 1 t =
      volume.restrict J {t : ℝ | t < ‖B t.toNNReal ω‖} := lintegral_indicator_one (hsec ω)
  have hm (J : Set ℝ) : Measurable fun ω => volume.restrict J {t : ℝ | t < ‖B t.toNNReal ω‖} :=
    measurable_measure_prodMk_right hS
  have h2 : ∫⁻ ω, volume.restrict (Set.Ioo 0 d) {t : ℝ | t < ‖B t.toNNReal ω‖} ∂ν ≤
      ENNReal.ofReal d := by
    refine (lintegral_mono fun ω => measure_mono (Set.subset_univ _)).trans_eq ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, lintegral_const, measure_univ,
      mul_one]
  have h3 : ∫⁻ ω, volume.restrict (Set.Ioi D) {t : ℝ | t < ‖B t.toNNReal ω‖} ∂ν =
      ENNReal.ofReal (∫ ω, max (‖B 1 ω‖ ^ 2 - D) 0 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hB.integrable_max D)
      (ae_of_all _ fun ω => le_max_right _ _)]
    refine Eq.trans (lintegral_congr fun ω => ?_) ((hB.lintegral_volume_limit hp
      (hd.le.trans hD)).trans (lintegral_congr fun ω => ?_))
    · rw [Measure.restrict_apply (hsec ω), Set.inter_comm]
      rfl
    · rcases le_total (‖B 1 ω‖ ^ 2 - D) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero]
        exact ENNReal.ofReal_of_nonpos h
      · rw [max_eq_left h]
        rfl
  have hc : 0 ≤ ∫ ω, max (‖B 1 ω‖ ^ 2 - D) 0 ∂ν := integral_nonneg fun ω => le_max_right _ _
  refine integral_abs_toReal_sub_le (μ := ν)
    (W := fun ω => volume (Set.Ioi 0 ∩ {x | x < normSeminorm ℝ H (B x.toNNReal ω)}))
    (G := fun ω => volume.restrict (Set.Ioo 0 d) {t : ℝ | t < ‖B t.toNNReal ω‖} +
      volume.restrict (Set.Ioi D) {t : ℝ | t < ‖B t.toNNReal ω‖}) (w := windowOutside B d D)
    ((hm _).add (hm _)) (fun ω => (windowOutside_mem hB hD ω).1) (fun ω => ?_)
    (add_nonneg hd.le hc) ?_
  · rw [hB.ofReal_windowOutside, ← hvol (Set.Ioo 0 d), ← hvol (Set.Ioi D),
      ← lintegral_Ioi_split hd hD, hvol, Measure.restrict_apply (hsec ω), Set.inter_comm]
    rfl
  · rw [lintegral_add_right _ (hm _), ENNReal.ofReal_add hd.le hc]
    exact add_le_add h2 h3.le

 
theorem integrable_timeOutside (hB : IsBrownianPath ν S B) :
    Integrable (timeOutside (normSeminorm ℝ H) B 0) ν := by
  have h1 := (integral_abs_timeOutside_sub_windowOutside_le hB one_pos le_rfl).1
  have h2 : Integrable (windowOutside B 1 1) ν :=
    .of_bound (measurable_windowOutside hB 1 1).aestronglyMeasurable (1 - 1)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (windowOutside_mem hB le_rfl ω).1]
        exact (windowOutside_mem hB le_rfl ω).2)
  exact (h1.add h2).congr (ae_of_all _ fun ω => sub_add_cancel _ _)

 
theorem IsBrownianPath.tendsto_integral_max (hB : IsBrownianPath ν S B) :
    Tendsto (fun D : ℝ => ∫ ω, max (‖B 1 ω‖ ^ 2 - D) 0 ∂ν) atTop (𝓝 0) := by
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atTop)
    (F := fun (D : ℝ) ω => max (‖B 1 ω‖ ^ 2 - D) 0) (f := fun _ => 0) (fun ω => ‖B 1 ω‖ ^ 2)
    (.of_forall fun D => (hB.integrable_max D).aestronglyMeasurable) ?_ hB.integrable_sq_norm
    (ae_of_all _ fun ω => ?_)
  · rwa [integral_zero] at h1
  · filter_upwards [eventually_ge_atTop 0] with D hD
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hD) (sq_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (‖B 1 ω‖ ^ 2)] with D hD
    exact (max_eq_right (sub_nonpos.2 hD)).symm

end Path

section Limit

variable {Ω Ω' H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H} {err : ℕ → Ω → H} {M d D : ℝ}
  {g : ℝ → ℝ} {K : ℝ≥0}

 
theorem HasPathLimit.tendsto_integral_comp_windowTime (hF : HasPathLimit μ err ν B)
    (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n)) (hd : 0 < d) (hD : d ≤ D)
    (hg : Continuous g) :
    Tendsto (fun ε => ∫ ω, g (windowTime (fun n ω => ‖err n ω‖) d D ε ω) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, g (windowOutside B d D ω) ∂ν)) := by
  have hT : 0 ≤ D - d := sub_nonneg.2 hD
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := D - d)).exists_bound_of_continuousOn
    hg.continuousOn
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => g (max 0 (min x (D - d)))) (by fun_prop) C fun x =>
      hC _ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hf {x : ℝ} (hx : x ∈ Set.Icc 0 (D - d)) : f x = g x := by
    change g (max 0 (min x (D - d))) = g x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have h1 := hF.tendstoInDistribution_windowTime hB herr hd hD
  have h2 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h1.forall_aemeasurable
    h1.aemeasurable_limit).1 h1 f
  simp only [hf (windowTime_mem _ hD _ _), hf (windowOutside_mem hB hD _)] at h2
  exact h2





theorem HasPathLimit.tendsto_integral_comp_exceedances (hF : HasPathLimit μ err ν B)
    (hB : IsBrownianPath ν S B) (herr : ∀ n, Measurable (err n))
    (hi : ∀ n, Integrable (fun ω => ‖err n ω‖ ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, ‖err n ω‖ ^ 4 ∂μ ≤ M) (hg : LipschitzWith K g) :
    Tendsto (fun ε : ℝ => ∫ ω, g (ε ^ 2 * (exceedances (fun n ω => ‖err n ω‖) ε ω).toReal) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ω, g (timeOutside (normSeminorm ℝ H) B 0 ω) ∂ν)) := by
  have hM := nonneg_of_fourth_moment h4
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  set η := δ / (6 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hKη : K * η ≤ δ / 6 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [K.coe_nonneg]
  have h1 : ∀ᶠ D : ℝ in atTop, M / D < η :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hη0)
  obtain ⟨D, hD1, hD2, hD3⟩ := (h1.and ((hB.tendsto_integral_max.eventually
    (gt_mem_nhds hη0)).and (eventually_ge_atTop η))).exists
  have hw := hF.tendsto_integral_comp_windowTime hB herr hη0 hD3 hg.continuous
  have hsq : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 < η :=
    (tendsto_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hη0)
  filter_upwards [hsq, Metric.tendsto_nhds.1 hw (δ / 6) (by positivity), self_mem_nhdsWithin]
    with ε h2 h3 hε
  obtain ⟨a1, a2⟩ := integral_abs_exceedances_sub_windowTime_le (μ := μ)
    (e := fun n ω => ‖err n ω‖) (fun n => (herr n).norm) (fun n ω => norm_nonneg _) hi h4 hη0 hD3 hε
  obtain ⟨b1, b2⟩ := integral_abs_timeOutside_sub_windowOutside_le hB hη0 hD3
  have iU : Integrable (windowTime (fun n ω => ‖err n ω‖) η D ε) μ :=
    .of_bound (measurable_windowTime herr η D ε).aestronglyMeasurable (D - η)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (windowTime_mem _ hD3 ε ω).1]
        exact (windowTime_mem _ hD3 ε ω).2)
  have iV : Integrable (windowOutside B η D) ν :=
    .of_bound (measurable_windowOutside hB η D).aestronglyMeasurable (D - η)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (windowOutside_mem hB hD3 ω).1]
        exact (windowOutside_mem hB hD3 ω).2)
  have c1 := (abs_integral_comp_sub_le hg iU a1).trans
    (mul_le_mul_of_nonneg_left (a2.trans (by linarith : _ ≤ 3 * η)) K.coe_nonneg)
  have c2 := (abs_integral_comp_sub_le hg iV b1).trans
    (mul_le_mul_of_nonneg_left (b2.trans (by linarith : _ ≤ 2 * η)) K.coe_nonneg)
  have h5 := dist_triangle4 (∫ ω, g (ε ^ 2 * (exceedances (fun n ω => ‖err n ω‖) ε ω).toReal) ∂μ)
    (∫ ω, g (windowTime (fun n ω => ‖err n ω‖) η D ε ω) ∂μ) (∫ ω, g (windowOutside B η D ω) ∂ν)
    (∫ ω, g (timeOutside (normSeminorm ℝ H) B 0 ω) ∂ν)
  rw [← Real.dist_eq] at c1 c2
  rw [dist_comm] at c2
  linarith





theorem HasPathLimit.hasCountLimit_of_fourth_moment {E : Type*} [MeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {Φ : E → H} (hF : HasPathLimit μ err ν B)
    (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hΦ : MemLp Φ 2 P)
    (herr : ∀ n, Measurable (err n)) (hi : ∀ n, Integrable (fun ω => ‖err n ω‖ ^ 4) μ)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, ‖err n ω‖ ^ 4 ∂μ ≤ M) :
    HasCountLimit μ err ν B (featureVariance P Φ) := by
  have he (n : ℕ) : Measurable fun ω => ‖err n ω‖ := (herr n).norm
  have hNm (ε : ℝ) : Measurable (exceedances (fun n ω => ‖err n ω‖) ε) :=
    measurable_exceedances he ε
  have hA : Measurable (timeOutside (normSeminorm ℝ H) B 0) :=
    measurable_timeOutside hB continuous_norm 0
  have hlip {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :=
    hF.tendsto_integral_comp_exceedances hB herr hi h4 hg
  have hmean : ∫⁻ ω, ENNReal.ofReal (timeOutside (normSeminorm ℝ H) B 0 ω) ∂ν =
      ENNReal.ofReal (featureVariance P Φ) :=
    lintegral_timeOutside_zero hB hΦ (ContinuousLinearMap.id ℝ H)
  have hN : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖err n ω‖) ε ω ∂μ) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (featureVariance P Φ))) := by
    have h1 := ENNReal.tendsto_ofReal (hlip LipschitzWith.id)
    simp only [id_eq] at h1
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_timeOutside hB)
      (ae_of_all _ fun ω => measureReal_nonneg), hmean] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h2 := lintegral_exceedances_ne_top (μ := μ) he (fun n ω => norm_nonneg _) hi h4 hε
    rw [integral_const_mul, integral_toReal (hNm ε).aemeasurable (ae_lt_top (hNm ε) h2),
      ENNReal.ofReal_mul (sq_nonneg ε), ENNReal.ofReal_toReal h2]
  refine ⟨ae_exceedances_lt_top he ENNReal.ofReal_ne_top hN, ⟨fun ε =>
    ((hNm ε).ennreal_toReal.const_mul _).aemeasurable, hA.aemeasurable, ?_⟩, hN, hmean⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f - ⟨K, hK⟩
  simp only [Measure.coe_toProbabilityMeasure]
  rw [integral_map hA.aemeasurable hK.continuous.aestronglyMeasurable]
  refine (hlip hK).congr fun ε => ?_
  exact (integral_map ((hNm ε).ennreal_toReal.const_mul _).aemeasurable
    hK.continuous.aestronglyMeasurable).symm

end Limit

end CovarianceLoss.ExceedanceLimit
