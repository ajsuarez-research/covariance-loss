import CovarianceLoss.TransportRegion.Region



















open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

variable {a : ℝ} {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {e₀ e₁ : H}




theorem ContinuesWith.featureLoss_rowMeans {E : Type u} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {R : HarmonicRule E a} {K : Kernel E E}
    (hK : ContinuesWith R n K) (ha : 0 < a) {Φ : E → H} {g : E → ℝ} {B C : ℝ}
    (hΦ : StronglyMeasurable Φ) (hΦB : ∀ e, ‖Φ e‖ ≤ B) (hg : Measurable g)
    (hgB : ∀ e, |g e| ≤ C) (h0 : ∀ e, featureVariance (K e) g = 0) {v : H}
    (hv : ∀ e, ∫ y, Φ y ∂K e = g e • v) (x : Fin n → E) :
    R.featureLoss Φ n x = n / (a + n + 1) *
      (featureVariance (R.opinion n x) Φ - ‖v‖ ^ 2 * featureVariance (R.opinion n x) g) := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (Eventually.of_forall hΦB)
  have hgi : MemLp g 2 (R.opinion n x) := memLp_two_of_abs_le hg hgB
  obtain ⟨h₁, -⟩ := R.scaledFeature_second ha n x hΦ hi
  obtain ⟨h₂, -⟩ := R.scaledFeature_second ha n x hg.stronglyMeasurable hgi
  rw [hK.featureLoss_eq_zero h0 x, sub_zero] at h₂
  have hq : K ∘ₘ R.opinion n x = R.opinion n x := by
    have h := hK.comp_future 0 (start x)
    rwa [R.future_zero] at h
  have hmean : ∫ z, Φ z ∂R.opinion n x = (∫ z, g z ∂R.opinion n x) • v := by
    rw [← invariant_average hq (hi.integrable one_le_two)]
    simp_rw [hv]
    exact integral_smul_const _ _
  have hτΦ := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hτg := (R.stronglyMeasurable_terminalFeature hg.stronglyMeasurable n x).measurable
  have hFΦ : Measurable fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hFg : Measurable fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, g z ∂R.opinion n x) := by
    fun_prop
  have hcH : Continuous fun u : H ↦ ‖u‖ ^ 2 := continuous_norm.pow 2
  have hcR : Continuous fun u : ℝ ↦ ‖u‖ ^ 2 := continuous_norm.pow 2
  have e₁ : (∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ n x : Measure H)) =
      ∫ y, ‖Real.sqrt n • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2
        ∂continuation (R.future n) x :=
    integral_map (hFΦ.comp hτΦ).aemeasurable hcH.aestronglyMeasurable
  have e₂ : (∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw g n x : Measure ℝ)) =
      ∫ y, ‖Real.sqrt n • (R.terminalFeature g n x y - ∫ z, g z ∂R.opinion n x)‖ ^ 2
        ∂continuation (R.future n) x :=
    integral_map (hFg.comp hτg).aemeasurable hcR.aestronglyMeasurable
  have e₃ : (∫ y, ‖Real.sqrt n • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2
        ∂continuation (R.future n) x) = ‖v‖ ^ 2 *
      ∫ y, ‖Real.sqrt n • (R.terminalFeature g n x y - ∫ z, g z ∂R.opinion n x)‖ ^ 2
        ∂continuation (R.future n) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((hK.terminalFeature_smul ha hΦ hΦB hg hgB hv x).mono
      fun y hy ↦ ?_)
    simp only [hy, hmean, ← sub_smul, norm_smul, mul_pow]
    ring
  rw [e₁, e₃, ← e₂, h₂] at h₁
  linear_combination h₁



theorem printed_coordinates (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (h₀ : ‖e₀‖ = 1)
    (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (α β : ℝ) (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ α signX fun e ↦ β * signY e
    featureVariance (R.opinion n x) Φ = α ^ 2 + β ^ 2 ∧
    R.featureLoss Φ n x = n / (a + n + 1) * (α ^ 2 * (1 - ρ ^ 2)) := by
  intro R Φ
  have hq : R.opinion n x = signLaw ρ := signRule_opinion ρ ha n x
  have hB : ∀ e : Bool × Bool, |β * signY e| ≤ |β| := fun e ↦ by
    rw [abs_mul, abs_signY, mul_one]
  have h1 : ∀ e : Bool × Bool, |signX e| ≤ 1 := fun e ↦ (abs_signX e).le
  have h1' : ∀ e : Bool × Bool, |signY e| ≤ 1 := fun e ↦ (abs_signY e).le
  have hm : Measurable fun e : Bool × Bool ↦ β * signY e := measurable_of_countable _
  have hΦm : Measurable Φ := measurable_planar measurable_signX hm
  have hint (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν] : ∫ y, Φ y ∂ν =
      (α * ∫ y, signX y ∂ν) • e₀ + (∫ y, β * signY y ∂ν) • e₁ :=
    integral_planar measurable_signX hm h1 hB ν
  have hv : featureVariance (R.opinion n x) Φ = α ^ 2 + β ^ 2 := by
    unfold featureVariance
    rw [hq, hint (signLaw ρ), integral_signX_law, integral_const_mul, integral_signY_law]
    have hn : ∀ e, ‖Φ e‖ ^ 2 = α ^ 2 + β ^ 2 := fun e ↦ by
      change ‖(α * signX e) • e₀ + (β * signY e) • e₁‖ ^ 2 = _
      rw [norm_pair_sq h₀ h₁ h₀₁, mul_pow, mul_pow, signX, signY, sgn_sq, sgn_sq]
      ring
    simp_rw [hn]
    rw [integral_const, probReal_univ, one_smul]
    simp
  have hrow : ∀ e, ∫ y, Φ y ∂signKernel ρ e = signY e • ((α * ρ) • e₀ + β • e₁) := fun e ↦ by
    rw [hint (signKernel ρ e), integral_signX_kernel, integral_const_mul,
      integral_signY_kernel, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hg : featureVariance (R.opinion n x) signY = 1 := by
    unfold featureVariance
    rw [hq, integral_signY_law]
    simp only [Real.norm_eq_abs, sq_abs, abs_zero]
    rw [integral_signY_sq_law]
    norm_num
  refine ⟨hv, ?_⟩
  rw [(signRule_continues ρ ha n).featureLoss_rowMeans ha hΦm.stronglyMeasurable
    (norm_planar_le h₀ h₁ h1 hB) measurable_signY h1' (featureVariance_signY_kernel ρ) hrow x,
    hv, hg, norm_pair_sq h₀ h₁ h₀₁]
  ring

 
noncomputable def printedAlpha (z ρ : ℝ) : ℝ := Real.sqrt (z / (1 - ρ ^ 2))

 
noncomputable def printedBeta (z ρ : ℝ) : ℝ := Real.sqrt (1 - printedAlpha z ρ ^ 2)



theorem printed_coefficients {z ρ : ℝ} (hz : 0 < z) (hρ : ρ ^ 2 ≤ 1 - z) :
    printedAlpha z ρ ^ 2 * (1 - ρ ^ 2) = z ∧ printedAlpha z ρ ^ 2 + printedBeta z ρ ^ 2 = 1 := by
  have h1 : 0 < 1 - ρ ^ 2 := by linarith
  have hα : printedAlpha z ρ ^ 2 = z / (1 - ρ ^ 2) := Real.sq_sqrt (div_nonneg hz.le h1.le)
  have hle : z / (1 - ρ ^ 2) ≤ 1 := (div_le_one h1).2 (by linarith)
  refine ⟨by rw [hα, div_mul_cancel₀ _ h1.ne'], ?_⟩
  rw [printedBeta, Real.sq_sqrt (by rw [hα]; linarith)]
  ring



theorem printed_loss (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1)
    (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) {z : ℝ} (hz : 0 < z) (hρ : (ρ : ℝ) ^ 2 ≤ 1 - z)
    (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H :=
      planar e₀ e₁ (printedAlpha z ρ) signX fun e ↦ printedBeta z ρ * signY e
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ)
    featureVariance (R.opinion n x) Φ = 1 ∧ 0 < σ ∧ R.featureLoss Φ n x = z * σ ^ 2 := by
  intro R Φ σ
  obtain ⟨c₁, c₂⟩ := printed_coordinates (e₀ := e₀) (e₁ := e₁) ρ ha h₀ h₁ h₀₁
    (printedAlpha z ρ) (printedBeta z ρ) x
  obtain ⟨p₁, p₂⟩ := printed_coefficients hz hρ
  have hc : (0 : ℝ) < n / (a + n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hv : featureVariance (R.opinion n x) Φ = 1 := c₁.trans p₂
  have hσ : σ ^ 2 = n / (a + n + 1) := by
    change Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ) ^ 2 = _
    rw [hv, mul_one, Real.sq_sqrt hc.le]
  refine ⟨hv, ?_, ?_⟩
  · change 0 < Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ)
    rw [hv, mul_one]
    exact Real.sqrt_pos.2 hc
  · rw [hσ, c₂, p₁]
    ring




theorem printed_endpoint_zero (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (α β : ℝ) (x : Fin n → Bool × Bool) :
    let ρ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ α signX fun e ↦ β * signY e
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
    quadraticTransportSq L L' = ENNReal.ofReal (n / (a + n + 1) * α ^ 2) := by
  have h : (planar e₀ e₁ α signX fun e ↦ β * signY e) =
      planar e₁ e₀ β signY fun e ↦ α * signX e := funext fun e ↦ add_comm _ _
  rw [h]
  exact (frozen_coordinates (e₀ := e₁) (e₁ := e₀) ha hn h₁ h₀
    (by rw [real_inner_comm]; exact h₀₁) β α x).2.2




theorem printed_endpoint_top (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n)
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (α : ℝ)
    (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ α signX fun e ↦ 0 * signY e
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
    quadraticTransportSq L L' = ENNReal.ofReal (n / (a + n + 1) * (α ^ 2 * (1 - ρ) ^ 2)) := by
  have h : (planar e₀ e₁ α signX fun e ↦ 0 * signY e) =
      planar e₀ e₁ α signX fun e ↦ 0 * (signX e - ρ * signY e) := by
    funext e
    simp only [planar, zero_mul]
  rw [h]
  refine (residual_coordinates (e₀ := e₀) (e₁ := e₁) ρ ha hn h₀ h₁ h₀₁ α 0 x).2.2.trans ?_
  congr 2
  ring

end CovarianceLoss.TransportRegion
