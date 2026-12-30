import CovarianceLoss.BergerCorollary.GridFunctional
import CovarianceLoss.BergerCorollary.PathMoments
import CovarianceLoss.LocalizedSampling.BergerLaw












namespace CovarianceLoss.BergerCorollary

open MeasureTheory Filter Finset LocalizedSampling SpectralCollapse Function
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω H ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {S Λ : H →L[ℝ] H} {W : ℝ → Ω → H} {τ κ s : ℝ}

omit [InnerProductSpace ℝ H] in
theorem integral_norm_le_sqrt [IsProbabilityMeasure P] {X : Ω → H} (hX : MemLp X 2 P) :
    ∫ ω, ‖X ω‖ ∂P ≤ √(∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  have h1 := integral_norm_mul_le (g := fun ω => ‖X ω‖) (g' := fun _ => (1 : ℝ)) hX.norm
    (memLp_const 1) le_rfl (c' := 1) (by simp)
  simpa using h1

theorem sqrt_min_mul_le {x : ℝ} (hs : 0 < s) (hx : 0 < x) (hκ : κ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (τ : ℝ) : √(min s x * τ) ≤ √τ * (s ^ (1 / 2 - κ) * x ^ κ) := by
  have hm : 0 < min s x := lt_min hs hx
  rw [Real.sqrt_mul hm.le, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc √(min s x) = min s x ^ (1 / 2 - κ) * min s x ^ κ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm]
        congr 1
        ring
    _ ≤ s ^ (1 / 2 - κ) * x ^ κ :=
        mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (by linarith [hκ.2]))
          (Real.rpow_le_rpow hm.le (min_le_right _ _) hκ.1) (by positivity) (by positivity)

section Path

variable [SecondCountableTopology H]

theorem trace_nonneg_of_path (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) : 0 ≤ τ := by
  have h := (memLp_path b hW hτ (s := 1) ⟨one_pos, le_rfl⟩).2
  rw [one_mul] at h
  rw [← h]
  exact integral_nonneg fun ω => sq_nonneg _

 
theorem moment_sub_heldPath (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (q : ℕ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun ω => W s ω - heldPath q (fun r => W r ω) s) 2 P ∧
      ∫ ω, ‖W s ω - heldPath q (fun r => W r ω) s‖ ^ 2 ∂P ≤ min s ((q : ℝ) + 1)⁻¹ * τ := by
  have hτ0 := trace_nonneg_of_path b hW hτ
  have hq : (0 : ℝ) < q + 1 := by positivity
  have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have h0 : 0 ≤ ((q : ℝ) + 1) * s := mul_nonneg hq.le hs.1.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (((q : ℝ) + 1) * s)
  set k := ⌊((q : ℝ) + 1) * s⌋₊ with hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · have e (ω : Ω) : W s ω - heldPath q (fun r => W r ω) s = W s ω := by
      rw [heldPath, ← hk, ite_eq_left hk0, sub_zero]
    simp only [e]
    obtain ⟨h3, h4⟩ := memLp_path b hW hτ hs'
    refine ⟨h3, h4.trans_le (mul_le_mul_of_nonneg_right (le_min le_rfl ?_) hτ0)⟩
    rw [hk0, Nat.cast_zero, zero_add] at h2
    rw [← one_div, le_div_iff₀ hq, mul_comm]
    exact h2.le
  · have e (ω : Ω) : W s ω - heldPath q (fun r => W r ω) s = W s ω - W (k / (q + 1)) ω := by
      rw [heldPath, ← hk, ite_eq_right hk0.ne']
    simp only [e]
    have hle : (k : ℝ) / (q + 1) ≤ s := by
      rw [div_le_iff₀ hq, mul_comm]
      exact h1
    have hmem : (k : ℝ) / (q + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast hk0) hq, hle.trans hs.2.le⟩
    obtain ⟨h3, h4⟩ := memLp_increment b hW hτ hmem hs'
    refine ⟨h3, h4.trans_le (mul_le_mul_of_nonneg_right ?_ hτ0)⟩
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    refine le_min (by linarith [hmem.1]) ?_
    have h5 : s < ((k : ℝ) + 1) / (q + 1) := by
      rw [lt_div_iff₀ hq, mul_comm]
      exact h2
    rw [add_div, one_div] at h5
    linarith

variable [CompleteSpace H]

omit [SecondCountableTopology H] in
theorem stronglyMeasurable_integrand (hW : BrownianMoments P S W) (Λ : H →L[ℝ] H) (q : ℕ) :
    StronglyMeasurable
      (uncurry fun ω s => algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)) := by
  have h1 : StronglyMeasurable fun z : Ω × ℝ => heldPath q (fun r => W r z.1) z.2 := by
    have hf : Measurable fun z : Ω × ℝ => ⌊((q : ℝ) + 1) * z.2⌋₊ :=
      Nat.measurable_floor.comp (measurable_snd.const_mul _)
    have hg : Measurable fun z : Ω × ℝ => ((⌊((q : ℝ) + 1) * z.2⌋₊ : ℝ) / (q + 1), z.1) :=
      ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hf |>.div_const _).prodMk
        measurable_fst
    exact StronglyMeasurable.ite (hf (measurableSet_singleton 0)) stronglyMeasurable_const
      (hW.measurable.comp_measurable hg)
  exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (((stronglyMeasurable_algPow (Λ - 1)).comp_measurable measurable_snd).prodMk
      ((hW.measurable.comp_measurable measurable_swap).sub h1))

variable [IsProbabilityMeasure P]

 
theorem lintegral_sub_heldPath_le (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (q : ℕ) :
    ∫⁻ ω, (∫⁻ s in Set.Ioo (0 : ℝ) 1,
      ‖algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)‖ₑ) ∂P ≤
        ENNReal.ofReal (√τ * ((q : ℝ) + 1)⁻¹ ^ κ / κ) := by
  have hq : (0 : ℝ) < ((q : ℝ) + 1)⁻¹ := by positivity
  set C := √τ * ((q : ℝ) + 1)⁻¹ ^ κ with hC
  have hC0 : 0 ≤ C := by positivity
  rw [lintegral_lintegral_swap (stronglyMeasurable_integrand hW Λ q).eNorm.aemeasurable]
  have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ ω, ‖algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)‖ₑ ∂P ≤
        ENNReal.ofReal (C * s ^ (κ - 1)) := by
    intro s hs
    obtain ⟨h2, h3⟩ := moment_sub_heldPath b hW hτ q hs
    have h4 := (integral_norm_le_sqrt h2).trans ((Real.sqrt_le_sqrt h3).trans
      (sqrt_min_mul_le hs.1 hq ⟨hκ.1.le, hκ.2⟩ τ))
    have h5 : ‖algPow (Λ - 1) s‖ ≤ s ^ (2 * κ - 1 / 2 - 1) := by
      have h := norm_algPow_shift_le hΛ 1 ⟨hs.1, hs.2.le⟩
      rwa [one_smul] at h
    have h6 := h2.integrable one_le_two
    have h7 : Integrable (fun ω => algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)) P :=
      (algPow (Λ - 1) s).integrable_comp h6
    rw [← ofReal_integral_norm_eq_lintegral_eNorm h7]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)‖ ∂P
        ≤ ∫ ω, s ^ (2 * κ - 1 / 2 - 1) * ‖W s ω - heldPath q (fun r => W r ω) s‖ ∂P := by
          refine integral_mono h7.norm (h6.norm.const_mul _) fun ω => ?_
          exact ((algPow (Λ - 1) s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
      _ ≤ s ^ (2 * κ - 1 / 2 - 1) * (√τ * (s ^ (1 / 2 - κ) * ((q : ℝ) + 1)⁻¹ ^ κ)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hs.1.le _)
      _ = C * (s ^ (2 * κ - 1 / 2 - 1) * s ^ (1 / 2 - κ)) := by
          rw [hC]
          ring
      _ = C * s ^ (κ - 1) := by
          rw [← Real.rpow_add hs.1]
          congr 2
          ring
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans (le_of_eq ?_)
  have h2 : IntervalIntegrable (fun s : ℝ => C * s ^ (κ - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [hκ.1])).const_mul C
  have h3 : IntegrableOn (fun s : ℝ => C * s ^ (κ - 1)) (Set.Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h2).mono_set
      Set.Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h3 ((ae_restrict_mem measurableSet_Ioo).mono
    fun s hs => mul_nonneg hC0 (Real.rpow_nonneg hs.1.le _)), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [hκ.1])), sub_add_cancel, Real.one_rpow,
    Real.zero_rpow hκ.1.ne', sub_zero, mul_one_div]



theorem ae_integrable_sub_heldPath (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (q : ℕ) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s => algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)) (Set.Ioo 0 1) := by
  have hm := stronglyMeasurable_integrand hW Λ q
  have h1 := ae_lt_top' (Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    hm.eNorm).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_sub_heldPath_le b hW hτ hκ hΛ q))
  filter_upwards [h1] with ω hω
  exact ⟨(hm.comp_measurable measurable_prodMk_left).aestronglyMeasurable, hω⟩

theorem ae_integrable_integrand (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s => algPow (Λ - 1) s (W s ω)) (Set.Ioo 0 1) := by
  filter_upwards [ae_integrable_sub_heldPath b hW hτ hκ hΛ 0] with ω hω
  refine (hω.add (gridFunctional_eq Λ 0 fun r => W r ω).1).congr (ae_of_all _ fun s => ?_)
  rw [Pi.add_apply, ← map_add, sub_add_cancel]

 
theorem lintegral_gridFunctional_sub_le (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (q : ℕ) :
    ∫⁻ ω, ‖gridFunctional Λ q (fun r => W r ω) - bergerFunctional Λ W ω‖ₑ ∂P ≤
      ENNReal.ofReal (‖Λ‖ * (√τ * ((q : ℝ) + 1)⁻¹ ^ κ / κ)) := by
  have h1 : ∀ᵐ ω ∂P, ‖gridFunctional Λ q (fun r => W r ω) - bergerFunctional Λ W ω‖ₑ ≤
      ‖Λ‖ₑ * ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ‖algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)‖ₑ := by
    filter_upwards [ae_integrable_integrand b hW hτ hκ hΛ] with ω hω
    obtain ⟨h2, h3⟩ := gridFunctional_eq Λ q fun r => W r ω
    have e : gridFunctional Λ q (fun r => W r ω) - bergerFunctional Λ W ω =
        Λ (∫ s in Set.Ioo (0 : ℝ) 1,
          algPow (Λ - 1) s (W s ω - heldPath q (fun r => W r ω) s)) := by
      simp only [map_sub]
      rw [h3, bergerFunctional, integral_sub hω h2, map_sub]
      abel
    rw [e]
    exact (Λ.le_opENorm _).trans (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _)
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ eNorm_ne_top, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  exact mul_le_mul_right (lintegral_sub_heldPath_le b hW hτ hκ hΛ q) _

omit [SecondCountableTopology H] [IsProbabilityMeasure P] in
theorem stronglyMeasurable_bergerFunctional (hW : BrownianMoments P S W) (Λ : H →L[ℝ] H) :
    StronglyMeasurable (bergerFunctional Λ W) := by
  have h := stronglyMeasurable_bergerLimit (A := Λ + 1) hW
  have e : bergerLimit (Λ + 1) W = bergerFunctional Λ W := by
    funext ω
    rw [bergerLimit, bergerFunctional, add_sub_cancel_right]
  rwa [e] at h

 
theorem measureReal_gridFunctional_sub_le (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (q : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖gridFunctional Λ q (fun r => W r ω) - bergerFunctional Λ W ω‖} ≤
      ‖Λ‖ * (√τ * ((q : ℝ) + 1)⁻¹ ^ κ / κ) / ε := by
  have h0 : 0 ≤ ‖Λ‖ * (√τ * ((q : ℝ) + 1)⁻¹ ^ κ / κ) :=
    mul_nonneg (norm_nonneg _) (div_nonneg (by positivity) hκ.1.le)
  have h1 := lintegral_gridFunctional_sub_le b hW hτ hκ hΛ q
  have h2 : {ω | ε ≤ ‖gridFunctional Λ q (fun r => W r ω) - bergerFunctional Λ W ω‖} =
      {ω | ENNReal.ofReal ε ≤
        ‖gridFunctional Λ q (fun r => W r ω) - bergerFunctional Λ W ω‖ₑ} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  have hgm : StronglyMeasurable fun ω => gridFunctional Λ q (fun r => W r ω) :=
    (stronglyMeasurable_path hW 1).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (ContinuousLinearMap.continuous _).comp_stronglyMeasurable (stronglyMeasurable_path hW _))
  have h3 := meas_ge_le_lintegral_div (μ := P)
    (hgm.sub (stronglyMeasurable_bergerFunctional hW Λ)).eNorm.aemeasurable
      (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top
  rw [h2]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg h0 hε.le) (h3.trans ?_)
  rw [ENNReal.ofReal_div_of_pos hε]
  exact ENNReal.div_le_div_right h1 _

end Path

end CovarianceLoss.BergerCorollary
