import CovarianceLoss.CompletionLimit
import CovarianceLoss.CompletionProjection
import CovarianceLoss.GaussianInterval.UrnMixtureLimit
import CovarianceLoss.HorizonFactors
import CovarianceLoss.HorizonGaussian
import CovarianceLoss.Intervention.DeficitTrace
import CovarianceLoss.PrintedSteps.MatchedCovariance
import CovarianceLoss.RawMoments
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd


























namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal Topology InnerProductSpace

universe u



theorem future_eq_mixture {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
    (ha : 0 < a) (n k : ℕ) (x : Fin n → E) (y : ℕ → E) :
    R.future n k (withStart x k y) = ENNReal.ofReal (1 - 1 / (a + n + k) * k) • R.opinion n x +
      ENNReal.ofReal (1 / (a + n + k)) • R.rowTotal n k x y := by
  have h := R.horizonMeasure_balance ha n k zero_le_one
    (by rw [one_mul]; have := Nat.cast_nonneg (α := ℝ) n; linarith) x y
  rw [ENNReal.ofReal_one, one_smul, one_smul, add_comm] at h
  exact ((Measure.add_right_inj _ _ _).1 h).symm

section Factors

variable {a : ℝ} {n k : ℕ}

 
theorem adjusted_factor_eq (hk : 0 < k) :
    √((1 - (n : ℝ) / (n + k))⁻¹) * (k / (a + n + k)) =
      √(((n : ℝ) + k) * k) / (a + n + k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 - (n : ℝ) / (n + k))⁻¹ = (n + k) / k := by
    rw [one_sub_div (by positivity), add_sub_cancel_left, inv_div]
  rw [h1, mul_div_assoc', Real.sqrt_div' _ hk'.le, div_mul_eq_mul_div, mul_div_assoc (√_),
    Real.div_sqrt, Real.sqrt_mul (by positivity)]

 
theorem adjusted_factor_le (ha : 0 < a) :
    √(((n : ℝ) + k) * k) / (a + n + k) ≤ ((n : ℝ) + k) / (a + n + k) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ n + k by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sqrt_sq (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

 
theorem adjusted_factor_lt_one (ha : 0 < a) : ((n : ℝ) + k) / (a + n + k) < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)



theorem factor_mul_le (ha : 0 < a) (n k : ℕ) :
    √((1 - (n : ℝ) / (n + k))⁻¹) * k ≤ a + n + k ∧ √((a + n + k) / k) * k ≤ a + n + k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, mul_zero, add_zero, and_self]
    positivity
  · obtain ⟨h1, h2, h3⟩ := horizon_factors ha n k hk
    exact ⟨h1 ▸ h2, h3⟩



theorem tendsto_factors (ha : 0 < a) {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hk : Tendsto (fun i => ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    Tendsto (fun i => √((1 - (n i : ℝ) / (n i + k i))⁻¹)) atTop (𝓝 √((1 - r⁻¹)⁻¹)) ∧
      Tendsto (fun i => √((a + n i + k i) / k i)) atTop (𝓝 √((1 - r⁻¹)⁻¹)) := by
  have hr0 : 0 < 1 - r⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr)
  have h1 : Tendsto (fun i => 1 - (n i : ℝ) / (n i + k i)) atTop (𝓝 (1 - r⁻¹)) := by
    refine ((hk.inv₀ (zero_lt_one.trans hr).ne').const_sub 1).congr fun i => ?_
    rw [inv_div]
  have h2 := (h1.inv₀ hr0.ne').sqrt
  refine ⟨h2, ?_⟩
  have h3 : Tendsto (fun i => (n i : ℝ) + k i) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (Nat.cast_nonneg _))
      (tendsto_natCast_atTop_atTop.comp hn)
  have h4 := ((h3.const_div_atTop a).const_add 1).sqrt
  rw [add_zero, Real.sqrt_one] at h4
  have h5 := h4.mul h2
  rw [one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [h1.eventually_const_lt hr0, hn.eventually_gt_atTop 0] with i hi hni
  have hki : 0 < k i := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, add_zero, div_self (Nat.cast_pos.2 hni).ne', sub_self] at hi
    exact lt_irrefl _ hi
  rw [← horizon_factor_ratio ha (n i) (k i) hki, div_mul_cancel₀]
  exact (Real.sqrt_pos.2 (inv_pos.2 hi)).ne'

end Factors

section Hilbert

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

include ha in


theorem horizon_second_moment (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    ∫ z, ‖z‖ ^ 2 ∂(R.scaledHorizonLaw Φ n x k : Measure H) =
      n * k * featureVariance (R.opinion n x) Φ / ((a + n + k) * (a + n + 1)) -
        (a + n + k + 1) / (a + n + k) * R.prefixLoss Φ n x k := by
  have h := R.scaledHorizon_second ha n x hΦ hi k
  have h1 : 0 < a + n + k := by positivity
  have h2 : 0 < a + n + 1 := by positivity
  simp only at h
  field_simp at h ⊢
  linear_combination h

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem condExp_scaled_latent (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let Z := fun i ω => √(n : ℝ) • ((∫ y, Φ y ∂latentMeasure n i ω) - ∫ y, Φ y ∂R.opinion n x)
    Z k =ᵐ[μ] μ[Z 0 | completionSpace n k] := by
  intro μ Z
  have h := R.jointLaw_completion_projection ha n x hΦ (hi.integrable one_le_two) k
  have hX : Integrable (fun ω => ∫ y, Φ y ∂latentMeasure n 0 ω) μ := by
    have hm : Integrable Φ (latentMeasure n 0 ∘ₘ μ) := by
      rw [show latentMeasure n 0 ∘ₘ μ = R.opinion n x from R.jointLaw_latent_mixture ha n x 0]
      exact hi.integrable one_le_two
    exact hm.integral_comp
  have h1 := condExp_smul (μ := μ) (m := completionSpace n k) √(n : ℝ)
    (fun ω => (∫ y, Φ y ∂latentMeasure n 0 ω) - ∫ y, Φ y ∂R.opinion n x)
  have h2 := condExp_sub (m := completionSpace n k) hX
    (integrable_const (μ := μ) (∫ y, Φ y ∂R.opinion n x))
  have h3 := condExp_const (μ := μ) (completionSpace_le n k) (∫ y, Φ y ∂R.opinion n x)
  filter_upwards [h, h1, h2] with ω h h1 h2
  refine Eq.trans ?_ h1.symm
  simp only [Pi.smul_apply]
  refine congrArg (√(n : ℝ) • ·) ?_
  refine Eq.trans ?_ h2.symm
  rw [Pi.sub_apply, h3]
  exact congrArg (· - _) h





theorem completion_limit_iff (hΦ : Measurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (k : ℕ → ℕ) (ht : Tendsto (fun i => traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance P Φ)) atTop (𝓝 0)) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
      (Tendsto (fun i => R.scaledCompletionLaw ha Φ (n i) (x i) (k i)) atTop (𝓝 G) ↔
        Tendsto (fun i => R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) ∧
      (Tendsto (fun i => wassersteinTwo (R.scaledCompletionLaw ha Φ (n i) (x i) (k i) : Measure H)
        (G : Measure H)) atTop (𝓝 0) ↔
        Tendsto (fun i => R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) := by
  obtain ⟨G, hG, hc, hC, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ.stronglyMeasurable hb
  have := hG
  have h := R.completion_gaussian_iff_prefixLoss ha hΦ.stronglyMeasurable hb hn x k ht hc hC
  exact ⟨G, hG, hc, hC, h.1, h.2⟩

include ha in




theorem horizon_limit_iff (hΦ : Measurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {P : Measure E}
    [IsProbabilityMeasure P] {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 < r) (hk : Tendsto (fun i => ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (ht : Tendsto (fun i => traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance P Φ)) atTop (𝓝 0)) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance P Φ ∧
      (Tendsto (fun i => R.scaledHorizonLaw Φ (n i) (x i) (k i)) atTop (𝓝 G) ↔
        Tendsto (fun i => R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) ∧
      (Tendsto (fun i => wassersteinTwo (R.scaledHorizonLaw Φ (n i) (x i) (k i) : Measure H)
        (G : Measure H)) atTop (𝓝 0) ↔
        Tendsto (fun i => R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) := by
  have h0 : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr.le)
  obtain ⟨G, hG, hc, hC, -⟩ := HarmonicRule.exists_feature_gaussian P
    (Φ := fun y => √(1 - r⁻¹) • Φ y) (B := √(1 - r⁻¹) * B)
    (hΦ.stronglyMeasurable.const_smul _) (fun y => by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb y) (Real.sqrt_nonneg _))
  have hC' : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance P Φ := by
    have h := Intervention.featureCovariance_smul_add (q := P) (Φ := Φ)
      (memLp_two_of_norm_le hΦ.stronglyMeasurable hb P) √(1 - r⁻¹) 0
    simp only [add_zero, Real.sq_sqrt h0] at h
    exact hC.trans h
  have := hG
  have h := R.horizon_gaussian_iff_prefixLoss ha hΦ.stronglyMeasurable hb hn x hr.le hk ht hc hC'
  exact ⟨G, hG, hc, hC', h.1, h.2⟩

omit [CompleteSpace H] in
 
theorem tendsto_map_smul {L : ℕ → ProbabilityMeasure H} {G : ProbabilityMeasure H}
    (h : Tendsto L atTop (𝓝 G)) {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d)) :
    Tendsto (fun i => (L i).map fun z : H => c i • z) atTop
      (𝓝 (G.map fun z : H => d • z)) := by
  have hp : Tendsto (fun i => (diracProba (c i)).prod (L i)) atTop
      (𝓝 ((diracProba d).prod G)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp hc).prodMk_nhds h)
  have ht : Continuous fun z : ℝ × H => z.1 • z.2 := by fun_prop
  have he (r : ℝ) (μ : ProbabilityMeasure H) :
      ((diracProba r).prod μ).map (fun z : ℝ × H => z.1 • z.2) = μ.map fun z : H => r • z := by
    refine Subtype.ext ?_
    rw [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.val_eq_to_measure,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod]
    change ((Measure.dirac _).prod _).map _ = _
    rw [Measure.dirac_prod, Measure.map_map ht.measurable measurable_prodMk_left]
    rfl
  simpa only [he] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp ht

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
include ha in


theorem map_rescaled_forecast (hΦ : Measurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (n k : ℕ) (x : Fin n → E)
    {t : ℝ} (ht : 0 ≤ t) (hk : t * k ≤ a + n + k) :
    (continuation (R.future n) x).map (fun y => √(n : ℝ) •
      ((∫ z, Φ z ∂R.horizonMeasure n k t x y) - ∫ z, Φ z ∂R.opinion n x)) =
      (((R.scaledHorizonLaw Φ n x k).map fun z : H => t • z : ProbabilityMeasure H) :
        Measure H) := by
  have hi (μ : Measure E) [IsProbabilityMeasure μ] : Integrable Φ μ :=
    (memLp_two_of_norm_le hΦ.stronglyMeasurable hb μ).integrable one_le_two
  have hm := (hΦ.stronglyMeasurable.integral_kernel (κ := R.future n k)).measurable
  have hF : Measurable fun u : H => √(n : ℝ) • (u - ∫ z, Φ z ∂R.opinion n x) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, scaledHorizonLaw, Measure.coe_toProbabilityMeasure,
    Measure.map_map (hF.comp hm) (measurable_withStart x k),
    Measure.map_map (measurable_const_smul t) ((hF.comp hm).comp (measurable_withStart x k))]
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [(R.horizonMeasure_integral ha n k ht hk x y (hi _) (hi _)).2, add_sub_cancel_left, smul_comm]

include ha in





theorem tendsto_rescaled_forecast (hΦ : Measurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {P : Measure E}
    [IsProbabilityMeasure P] {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 < r) (hk : Tendsto (fun i => ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (ht : Tendsto (fun i => traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance P Φ)) atTop (𝓝 0))
    (hD : Tendsto (fun i => R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
      ∀ c ∈ ({fun i => √((1 - (n i : ℝ) / (n i + k i))⁻¹),
        fun i => √((a + n i + k i) / k i)} : Set (ℕ → ℝ)),
        TendstoInDistribution (fun i y => √(n i : ℝ) •
          ((∫ z, Φ z ∂R.horizonMeasure (n i) (k i) (c i) (x i) y) -
            ∫ z, Φ z ∂R.opinion (n i) (x i))) atTop id
          (fun i => continuation (R.future (n i)) (x i)) (G : Measure H) := by
  have hr0 : 0 < 1 - r⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr)
  obtain ⟨G₀, hG₀, hc₀, hC₀, h₀, -⟩ := horizon_limit_iff R ha hΦ hb hn x hr hk ht
  have hw := h₀.2 hD
  obtain ⟨h1, h2, h3⟩ := gaussian_sqrt_smul hc₀ (inv_pos.2 hr0).le
  rw [hC₀, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at h3
  set d := √((1 - r⁻¹)⁻¹) with hd
  refine ⟨G₀.map fun z : H => d • z, h1, h2, h3, fun c hcm => ?_⟩
  have hcd : Tendsto c atTop (𝓝 d) ∧ ∀ i, 0 ≤ c i ∧ c i * k i ≤ a + n i + k i := by
    rcases hcm with rfl | hcm
    · exact ⟨(tendsto_factors ha hn hr hk).1, fun i =>
        ⟨Real.sqrt_nonneg _, (factor_mul_le ha (n i) (k i)).1⟩⟩
    · rw [Set.mem_singleton_iff] at hcm
      subst hcm
      exact ⟨(tendsto_factors ha hn hr hk).2, fun i =>
        ⟨Real.sqrt_nonneg _, (factor_mul_le ha (n i) (k i)).2⟩⟩
  have h4 := tendsto_map_smul hw hcd.1
  have h5 (i : ℕ) : Measurable fun y : ℕ → E => √(n i : ℝ) •
      ((∫ z, Φ z ∂R.horizonMeasure (n i) (k i) (c i) (x i) y) - ∫ z, Φ z ∂R.opinion (n i) (x i)) :=
    ((PrintedSteps.measurable_rescaledFeature R ha hΦ.stronglyMeasurable (n i) (k i) (hcd.2 i).1
      (hcd.2 i).2 (x i)).sub_const _).const_smul _
  refine ⟨fun i => (h5 i).aemeasurable, aemeasurable_id, ?_⟩
  have h6 : (G₀.map fun z : H => d • z) =
      ((G₀.map fun z : H => d • z : ProbabilityMeasure H) : Measure H).toProbabilityMeasure :=
    Subtype.ext rfl
  simp only [Measure.map_id, ← h6]
  exact h4.congr fun i => Subtype.ext
    (map_rescaled_forecast R ha hΦ hb (n i) (k i) (x i) (hcd.2 i).1 (hcd.2 i).2).symm

end Hilbert

end CovarianceLoss.PrintedForms
