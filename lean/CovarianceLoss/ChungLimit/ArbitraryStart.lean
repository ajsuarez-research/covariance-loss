import CovarianceLoss.ChungLimit.MomentLimits
import Mathlib.Probability.HasLaw

















namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.DriftConvergence Asymptotics
open scoped Topology ENNReal NNReal BoundedContinuousFunction

section Conditioning

variable {Ω 𝓧 𝓨 : Type*} {m₀ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨} {μ : Measure Ω}

theorem restrict_compProd_left (ν : Measure 𝓧) [SFinite ν] (κ : Kernel 𝓧 𝓨) [IsSFiniteKernel κ]
    {B : Set 𝓧} (hB : MeasurableSet B) :
    (ν ⊗ₘ κ).restrict (B ×ˢ Set.univ) = (ν.restrict B) ⊗ₘ κ := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.compProd_apply (hs.inter (hB.prod .univ)),
    Measure.compProd_apply hs, ← lintegral_indicator hB]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ B
  · rw [Set.indicator_of_mem ha]
    congr 1
    ext b
    simp [ha]
  · rw [Set.indicator_of_notMem ha]
    have h1 : Prod.mk a ⁻¹' (s ∩ B ×ˢ Set.univ) = ∅ := by
      ext b
      simp [ha]
    rw [h1, measure_empty]

 
theorem hasCondDistrib_cond [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨}
    [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ μ) {B : Set 𝓧} (hB : MeasurableSet B) :
    HasCondDistrib Y X κ (μ[|X ⁻¹' B]) where
  aemeasurable := h.aemeasurable.mono_ac cond_absolutelyContinuous
  map_eq := by
    have h1 : (μ.restrict (X ⁻¹' B)).map (fun ω => (X ω, Y ω)) =
        (μ.restrict (X ⁻¹' B)).map X ⊗ₘ κ := by
      rw [← Measure.restrict_map_of_aemeasurable h.aemeasurable_fst hB,
        ← restrict_compProd_left _ _ hB, ← h.map_eq,
        Measure.restrict_map_of_aemeasurable h.aemeasurable (hB.prod .univ)]
      congr 2
      ext ω
      simp
    rw [ProbabilityTheory.cond, Measure.map_smul, Measure.map_smul, h1, Measure.compProd_smul_left]
    · exact h.aemeasurable_fst.restrict
    · exact h.aemeasurable.restrict



theorem abs_integral_sub_integral_cond_le [IsProbabilityMeasure μ] {A : Set Ω}
    (hA : NullMeasurableSet A μ) (hA0 : μ A ≠ 0) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ - ∫ ω, f ω ∂(μ[|A])| ≤ 2 * C * μ.real Aᶜ := by
  have hC' : ∀ ω, ‖f ω‖ ≤ C := hC
  have hi : Integrable f μ := Integrable.of_bound hf C (ae_of_all _ hC')
  have := cond_isProbabilityMeasure hA0
  have h1 : ∫ ω in A, f ω ∂μ = μ.real A * ∫ ω, f ω ∂(μ[|A]) := by
    have h2 : μ.real A ≠ 0 := (measureReal_ne_zero_iff).2 hA0
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← Measure.real, mul_inv_cancel_left₀ h2]
  have h2 : |∫ ω, f ω ∂(μ[|A])| ≤ C := by
    have h3 := norm_integral_le_of_norm_le_const (μ := μ[|A]) (ae_of_all _ hC')
    simpa using h3
  have h3 : |∫ ω in Aᶜ, f ω ∂μ| ≤ C * μ.real Aᶜ := by
    have h4 := norm_integral_le_of_norm_le_const (μ := μ.restrict Aᶜ)
      (ae_of_all _ hC')
    simpa using h4
  have h4 : μ.real A = 1 - μ.real Aᶜ := by
    have h5 := measureReal_add_measureReal_compl₀ hA
    rw [probReal_univ] at h5
    linarith
  rw [← integral_add_compl₀ hA hi, h1, h4]
  have h5 : 0 ≤ μ.real Aᶜ := measureReal_nonneg
  calc |(1 - μ.real Aᶜ) * ∫ ω, f ω ∂(μ[|A]) + ∫ ω in Aᶜ, f ω ∂μ - ∫ ω, f ω ∂(μ[|A])|
      = |-(μ.real Aᶜ * ∫ ω, f ω ∂(μ[|A])) + ∫ ω in Aᶜ, f ω ∂μ| := by
        congr 1
        ring
    _ ≤ μ.real Aᶜ * |∫ ω, f ω ∂(μ[|A])| + |∫ ω in Aᶜ, f ω ∂μ| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_neg, abs_mul, abs_of_nonneg h5]
    _ ≤ μ.real Aᶜ * C + C * μ.real Aᶜ :=
        add_le_add (mul_le_mul_of_nonneg_left h2 h5) h3
    _ = 2 * C * μ.real Aᶜ := by ring



theorem tendstoInDistribution_of_cond [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z P') {A : ℕ → Set Ω}
    (hA : ∀ R, NullMeasurableSet (A R) μ)
    (hA1 : Tendsto (fun R => μ.real (A R)ᶜ) atTop (𝓝 0))
    (h : ∀ R, μ (A R) ≠ 0 → ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (X n ω) ∂(μ[|A R])) atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) :
    TendstoInDistribution X atTop Z (fun _ => μ) P' := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ).2 fun f => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : Tendsto (fun R => 2 * ‖f‖ * μ.real (A R)ᶜ) atTop (𝓝 0) := by
    simpa using hA1.const_mul (2 * ‖f‖)
  obtain ⟨R, hR, hR'⟩ := ((h1.eventually_lt_const (show 0 < ε / 2 by positivity)).and
    (hA1.eventually_lt_const one_pos)).exists
  have hA0 : μ (A R) ≠ 0 := by
    intro h2
    have h3 := measureReal_add_measureReal_compl₀ (hA R)
    rw [probReal_univ, Measure.real, h2, ENNReal.toReal_zero, zero_add] at h3
    linarith
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (h R hA0 f) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h2 := abs_integral_sub_integral_cond_le (hA R) hA0
    (f.continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable (C := ‖f‖)
    fun ω => f.norm_coe_le_norm (X n ω)
  have h3 := hn₀ n hn
  rw [Real.dist_eq] at h3 ⊢
  simp only [Function.comp_apply] at h2
  calc |∫ ω, f (X n ω) ∂μ - ∫ ω, f (Z ω) ∂P'|
      ≤ |∫ ω, f (X n ω) ∂μ - ∫ ω, f (X n ω) ∂(μ[|A R])| +
        |∫ ω, f (X n ω) ∂(μ[|A R]) - ∫ ω, f (Z ω) ∂P'| := abs_sub_le _ _ _
    _ < ε := by linarith

end Conditioning

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
  {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {α θ K L c α₁ σsq : ℝ} {x y : ℕ → Ω → ℝ}

omit [IsMarkovKernel κ] in
 
theorem limitVariance_nonneg (h : ResponseBounds κ α θ K L) (hc : 1 / 2 < c * K)
    (hslope : (fun x => meanResponse κ x - α - α₁ * (x - θ)) =o[𝓝 θ] fun x => x - θ)
    (hvar : Tendsto (fun x => ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x)) (𝓝 θ) (𝓝 σsq)) :
    0 ≤ σsq * c ^ 2 / (2 * α₁ * c - 1) := by
  have hc0 : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c * K) h.lower_pos.le
  have h1 := mul_le_mul_of_nonneg_left (h.lower_le_slope hslope) hc0.le
  have h2 : 0 ≤ σsq := ge_of_tendsto' hvar fun x => integral_nonneg fun y => sq_nonneg _
  exact div_nonneg (by positivity) (by nlinarith)

 
theorem RobbinsMonro.tendstoInDistribution (hx : RobbinsMonro μ κ α c x y)
    (h : ResponseBounds κ α θ K L) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (hc : 1 / 2 < c * K)
    (hslope : (fun x => meanResponse κ x - α - α₁ * (x - θ)) =o[𝓝 θ] fun x => x - θ)
    (hvar : Tendsto (fun x => ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x)) (𝓝 θ) (𝓝 σsq))
    (hZ : HasLaw Z (gaussianReal 0 (σsq * c ^ 2 / (2 * α₁ * c - 1)).toNNReal) P') :
    TendstoInDistribution (normalizedError x θ) atTop Z (fun _ => μ) P' where
  forall_aemeasurable := hx.aemeasurable_normalizedError θ
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have hm := hx.aemeasurable_normalizedError θ
    have h1 := tendsto_gaussianReal_of_moments
      (μ := fun n => (μ.map (normalizedError x θ n)).toProbabilityMeasure)
      (v := (σsq * c ^ 2 / (2 * α₁ * c - 1)).toNNReal) (fun r n => by
        rw [Measure.coe_toProbabilityMeasure, memLp_map_measure_iff
          measurable_id.aestronglyMeasurable (hm n)]
        exact hx.memLp_normalizedError h h0 n r) fun r => by
        rw [Real.coe_toNNReal _ (limitVariance_nonneg h hc hslope hvar)]
        refine (hx.tendsto_integral_normalizedError_pow h h0 hc hslope hvar r).congr fun n => ?_
        rw [Measure.coe_toProbabilityMeasure, integral_map (hm n) (by fun_prop)]
    simpa only [hZ.map_eq] using h1



theorem tendstoInDistribution_normalizedError (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - c / ((n : ℝ) + 1) * (y n ω - α))
    (h : ResponseBounds κ α θ K L) (hc : 1 / 2 < c * K)
    (hslope : (fun x => meanResponse κ x - α - α₁ * (x - θ)) =o[𝓝 θ] fun x => x - θ)
    (hvar : Tendsto (fun x => ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x)) (𝓝 θ) (𝓝 σsq))
    (hZ : HasLaw Z (gaussianReal 0 (σsq * c ^ 2 / (2 * α₁ * c - 1)).toNNReal) P') :
    TendstoInDistribution (normalizedError x θ) atTop Z (fun _ => μ) P' := by
  have hlaw : ∀ n, HasCondDistrib (y n) (x n) κ μ := fun n => (hy n).comp_right
  have hx0 : AEMeasurable (x 0) μ := (hlaw 0).aemeasurable_fst
  have hR : RobbinsMonro μ κ α c x y := ⟨hlaw, hstep⟩
  set A : ℕ → Set Ω := fun R => {ω | |x 0 ω - θ| ≤ R} with hA
  have hAm : ∀ R, NullMeasurableSet (A R) μ := fun R =>
    nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable (hx0.sub_const θ))
      aemeasurable_const
  refine tendstoInDistribution_of_cond (hR.aemeasurable_normalizedError θ) hZ.aemeasurable hAm ?_ ?_
  · have h1 : Tendsto (fun R => μ (A R)ᶜ) atTop (𝓝 (μ (⋂ R, (A R)ᶜ))) := by
      refine tendsto_measure_iInter_atTop (fun R => (hAm R).compl) (fun R S hRS => ?_)
        ⟨0, measure_ne_top _ _⟩
      refine Set.compl_subset_compl.2 fun ω hω => ?_
      have h1 : |x 0 ω - θ| ≤ R := hω
      exact h1.trans (by exact_mod_cast hRS)
    have h2 : ⋂ R, (A R)ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
        not_not]
      exact ⟨⌈|x 0 ω - θ|⌉₊, Nat.le_ceil |x 0 ω - θ|⟩
    rw [h2, measure_empty] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  · intro R hR0 f
    have := cond_isProbabilityMeasure hR0
    have h1 : ∀ n, HasCondDistrib (y n) (x n) κ (μ[|A R]) := fun n => by
      have h2 := hasCondDistrib_cond (hy n)
        (B := {p | |p 0 - θ| ≤ R}) (measurableSet_le (by fun_prop) measurable_const)
      exact h2.comp_right
    have h2 : RobbinsMonro (μ[|A R]) κ α c x y :=
      ⟨h1, fun n => cond_absolutelyContinuous.ae_le (hstep n)⟩
    have h3 : ∀ p : ℕ, MemLp (x 0) p (μ[|A R]) := fun p => by
      refine MemLp.of_bound (h2.aemeasurable_state 0).aestronglyMeasurable (R + |θ|) ?_
      filter_upwards [ae_cond_mem₀ (hAm R)] with ω hω
      have h4 := abs_add_le (x 0 ω - θ) θ
      rw [sub_add_cancel] at h4
      rw [Real.norm_eq_abs]
      have h5 : |x 0 ω - θ| ≤ R := hω
      linarith
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (h2.aemeasurable_normalizedError θ) hZ.aemeasurable).1
        (h2.tendstoInDistribution h h3 hc hslope hvar hZ) f

end CovarianceLoss.ChungLimit
