import CovarianceLoss.ExternalProbability
import CovarianceLoss.Interior.BallTransfer
import CovarianceLoss.BoundedLipschitz













namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  [InnerProductSpace ℝ H] [SecondCountableTopology H] {γ : Measure H} {α : ℝ}
  {Ω : Type*} {m : MeasurableSpace Ω} {S : Measure Ω}

 
theorem measurable_ballRadius {κ : Kernel Ω H} [IsMarkovKernel κ] {θ : Ω → H} (hθ : Measurable θ)
    (hα : α ∈ Ioo (0 : ℝ) 1) : Measurable fun ω => ballRadius (κ ω) (θ ω) α := by
  refine measurable_of_Iic fun t => ?_
  have h1 (ω : Ω) : ballRadius (κ ω) (θ ω) α ≤ t ↔ 1 - α ≤ (κ ω).real {z | ‖z - θ ω‖ ≤ t} := by
    have hp : IsProbabilityMeasure ((κ ω).map fun z => (1 : ℝ) • (z - θ ω)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have h2 := normQuantile_map (M := κ ω) (c := θ ω) (α := α) (s := 1) one_pos
    rw [one_mul] at h2
    rw [← h2, normQuantile_le_iff hα t, normCDF, map_measureReal_apply (by fun_prop)
      (measurableSet_le (by fun_prop) (by fun_prop))]
    simp only [preimage_ofPred_eq, one_smul]
  have h4 : (fun ω => ballRadius (κ ω) (θ ω) α) ⁻¹' Iic t =
      {ω | 1 - α ≤ (κ ω).real {z | ‖z - θ ω‖ ≤ t}} := by
    ext ω
    exact h1 ω
  rw [h4]
  have h5 : MeasurableSet {p : Ω × H | ‖p.2 - θ p.1‖ ≤ t} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact measurableSet_le measurable_const (Kernel.measurable_kernel_prodMk_left h5).ennreal_toReal

omit [BorelSpace H] [InnerProductSpace ℝ H] [SecondCountableTopology H] in
theorem boundedLipschitz_le_two (μ ν : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : boundedLipschitz μ ν ≤ ENNReal.ofReal 2 := by
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  have h1 (ρ : Measure H) [IsProbabilityMeasure ρ] : |∫ x, f x ∂ρ| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := 1)
      (ae_of_all _ fun x => (Real.norm_eq_abs (f x)).trans_le (hf x))
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (h1 _) (h1 _)
    _ = 2 := by norm_num

variable [CompleteSpace H] [IsGaussian γ]

 
theorem tendstoInMeasure_normCDF_of_vanishes (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    {κ : ℕ → Kernel Ω H} [∀ n, IsMarkovKernel (κ n)] {θ : ℕ → Ω → H} {s : ℕ → ℝ}
    (hL : VanishesUnder S fun n ω =>
      boundedLipschitz ((κ n ω).map fun z => s n • (z - θ n ω)) γ) (t : ℝ) :
    TendstoInMeasure S (fun n ω => normCDF ((κ n ω).map fun z => s n • (z - θ n ω)) t) atTop
      fun _ => normCDF γ t := by
  have hprob (n : ℕ) (ω : Ω) :
      IsProbabilityMeasure ((κ n ω).map fun z => s n • (z - θ n ω)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hfin (n : ℕ) (ω : Ω) :
      boundedLipschitz ((κ n ω).map fun z => s n • (z - θ n ω)) γ ≠ ∞ :=
    ((boundedLipschitz_le_two _ _).trans_lt ENNReal.ofReal_lt_top).ne
  refine tendstoInMeasure_normCDF_of_boundedLipschitz hγ hγ0
    (D := fun n ω => (boundedLipschitz ((κ n ω).map fun z => s n • (z - θ n ω)) γ).toReal)
    ?_ (fun n ω f hf hl => ?_) t
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine (hL (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)).congr fun n => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_iff_le_toReal (hfin n ω)
  · exact (ENNReal.ofReal_le_iff_le_toReal (hfin n ω)).1 (boundedLipschitz_test _ _ hf hl)







theorem coverage_transfer (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) (hα : α ∈ Ioo (0 : ℝ) 1)
    {κ : ℕ → Kernel Ω H} [∀ n, IsMarkovKernel (κ n)] {θ : ℕ → Ω → H} {θ₀ : H} {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, 0 < s n) [IsProbabilityMeasure S]
    (hL : VanishesUnder S fun n ω =>
      boundedLipschitz ((κ n ω).map fun z => s n • (z - θ n ω)) γ)
    (hZ : TendstoInDistribution (fun n ω => s n • (θ n ω - θ₀)) atTop id (fun _ => S) γ) :
    TendstoInMeasure S (fun n ω => s n * ballRadius (κ n ω) (θ n ω) α) atTop
        (fun _ => normQuantile γ α) ∧
      Tendsto (fun n => S.real {ω | ‖θ n ω - θ₀‖ ≤ ballRadius (κ n ω) (θ n ω) α}) atTop
        (𝓝 (1 - α)) :=
  gaussian_coverage_transfer hγ hγ0 hα hs
    (tendstoInMeasure_normCDF_of_vanishes hγ hγ0 hL) hZ




theorem tendstoInDistribution_error_radius (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0)
    (hα : α ∈ Ioo (0 : ℝ) 1) {κ : ℕ → Kernel Ω H} [∀ n, IsMarkovKernel (κ n)] {θ : ℕ → Ω → H}
    (hθ : ∀ n, Measurable (θ n)) {θ₀ : H} {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (hs' : ∀ᶠ n in atTop, 0 < s n) [IsProbabilityMeasure S]
    (hL : VanishesUnder S fun n ω =>
      boundedLipschitz ((κ n ω).map fun z => s n • (z - θ n ω)) γ)
    (hZ : TendstoInDistribution (fun n ω => s n • (θ n ω - θ₀)) atTop id (fun _ => S) γ) :
    TendstoInDistribution (fun n ω => (s n * ‖θ n ω - θ₀‖, s n * ballRadius (κ n ω) (θ n ω) α))
      atTop (fun x => (‖x‖, normQuantile γ α)) (fun _ => S) γ ∧
    γ {x | ‖x‖ = normQuantile γ α} = 0 := by
  have h1 := (coverage_transfer hγ hγ0 hα hs' hL hZ).1
  refine ⟨?_, measure_norm_eq hγ hγ0 _⟩
  have h2 := TendstoInDistribution.prodMk_of_tendstoInMeasure_const _ _ _
    (hZ.continuous_comp continuous_norm) h1
    fun n => ((measurable_ballRadius (hθ n) hα).const_mul _).aemeasurable
  have h3 (n : ℕ) (ω : Ω) : ‖s n • (θ n ω - θ₀)‖ = s n * ‖θ n ω - θ₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hs n)]
  simpa only [Function.comp_def, id_eq, h3] using h2

end CovarianceLoss.PrintedForms
