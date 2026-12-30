import CovarianceLoss.FeatureLaws
import CovarianceLoss.ZeroLossLaw
import CovarianceLoss.StickMarginals
import CovarianceLoss.TransportRegion.LineBound



















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {K : Kernel E E}
  {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



def ContinuesWith (R : HarmonicRule E a) (n : ℕ) (K : Kernel E E) : Prop :=
  ∀ k (z : History (Fin n → E) E k), (R.futureSmoothing n k).sectR z = K

 
def planar (e₀ e₁ : H) (κ : ℝ) (f₁ f₂ : E → ℝ) (e : E) : H := (κ * f₁ e) • e₀ + f₂ e • e₁

 
theorem ContinuesWith.comp_future (hK : ContinuesWith R n K) (k : ℕ)
    (z : History (Fin n → E) E k) : K ∘ₘ R.future n k z = R.future n k z := by
  have h := (R.harmonicSteps n).invariant k z
  rwa [hK k z] at h

 
theorem ContinuesWith.featureLoss_eq_zero (hK : ContinuesWith R n K) {Φ : E → H}
    (h0 : ∀ e, featureVariance (K e) Φ = 0) (x : Fin n → E) : R.featureLoss Φ n x = 0 := by
  have hD (k : ℕ) (y : ℕ → E) : R.stepDeficit Φ n k (withStart x k y) = 0 := by
    unfold HarmonicRule.stepDeficit kernelLoss
    rw [hK k (withStart x k y)]
    simp only [h0, integral_zero]
  unfold HarmonicRule.featureLoss pathLoss
  simp only [hD, integral_zero, zero_div, tsum_zero, mul_zero]

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {g : E → ℝ} {B C : ℝ}



theorem ContinuesWith.terminalFeature_smul (hK : ContinuesWith R n K) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hΦB : ∀ e, ‖Φ e‖ ≤ B) (hg : Measurable g)
    (hgB : ∀ e, |g e| ≤ C) {v : H} (hv : ∀ e, ∫ y, Φ y ∂K e = g e • v) (x : Fin n → E) :
    ∀ᵐ y ∂continuation (R.future n) x,
      R.terminalFeature Φ n x y = R.terminalFeature g n x y • v := by
  have hi (ν : Measure E) [IsProbabilityMeasure ν] : Integrable Φ ν :=
    (integrable_const B).mono' hΦ.aestronglyMeasurable (Eventually.of_forall hΦB)
  have hstep (k : ℕ) (y : ℕ → E) : ∫ z, Φ z ∂R.future n k (withStart x k y) =
      (∫ z, g z ∂R.future n k (withStart x k y)) • v := by
    rw [← invariant_average (hK.comp_future k _) (hi _)]
    simp_rw [hv]
    exact integral_smul_const _ _
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ (hi _),
    R.tendsto_terminalFeature ha n x hg.stronglyMeasurable (integrable_of_abs_le hg hgB)]
    with y h₁ h₂
  refine tendsto_nhds_unique h₁ ?_
  simp_rw [hstep]
  exact h₂.smul_const v



theorem ContinuesWith.terminalFeature_law (hK : ContinuesWith R n K) (ha : 0 < a) (hn : 1 ≤ n)
    (hg : Measurable g) (hgB : ∀ e, |g e| ≤ C) (h0 : ∀ e, featureVariance (K e) g = 0)
    (x : Fin n → E) :
    (continuation (R.future n) x).map (R.terminalFeature g n x) =
      (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (fun p : ProbabilityMeasure E ↦ ∫ y, g y ∂(p : Measure E)) := by
  have hi : MemLp g 2 (R.opinion n x) := memLp_two_of_abs_le hg hgB
  have hτ := (R.stronglyMeasurable_terminalFeature hg.stronglyMeasurable n x).measurable
  have hF : Measurable fun u : ℝ ↦ Real.sqrt n • (u - ∫ z, g z ∂R.opinion n x) := by
    fun_prop
  have hc : Continuous fun u : ℝ ↦ ‖u‖ ^ 2 := continuous_norm.pow 2
  have hd : Continuous fun u : ℝ ↦ ‖u - ∫ z, g z ∂R.opinion n x‖ ^ 2 :=
    (continuous_id.sub continuous_const).norm.pow 2
  obtain ⟨h₁, -⟩ := R.scaledFeature_second ha n x hg.stronglyMeasurable hi
  rw [hK.featureLoss_eq_zero h0 x, sub_zero] at h₁
  have h₂ : (∫ y, ‖Real.sqrt n • (R.terminalFeature g n x y - ∫ z, g z ∂R.opinion n x)‖ ^ 2
      ∂continuation (R.future n) x) = n / (a + n + 1) * featureVariance (R.opinion n x) g := by
    rw [← h₁]
    exact (integral_map (hF.comp hτ).aemeasurable hc.aestronglyMeasurable).symm
  refine R.terminalFeature_eq_stick_of_second ha n x hg.stronglyMeasurable hi ?_
  rw [integral_map hτ.aemeasurable hd.aestronglyMeasurable]
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)] at h₂ ⊢
  rw [integral_const_mul] at h₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < a + n + 1 := by positivity
  field_simp at h₂ ⊢
  linarith

variable {e₀ e₁ : H} {f₁ f₂ : E → ℝ} {c κ : ℝ}

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem measurable_planar (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (planar e₀ e₁ κ f₁ f₂) :=
  ((hf₁.const_mul κ).smul_const e₀).add (hf₂.smul_const e₁)

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem norm_planar_le (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (hf₁B : ∀ e, |f₁ e| ≤ B)
    (hf₂B : ∀ e, |f₂ e| ≤ C) (e : E) : ‖planar e₀ e₁ κ f₁ f₂ e‖ ≤ |κ| * B + C := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h₀, h₁, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf₁B e) (abs_nonneg κ)) (hf₂B e)

omit [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem integral_planar (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁B : ∀ e, |f₁ e| ≤ B)
    (hf₂B : ∀ e, |f₂ e| ≤ C) (ν : Measure E) [IsProbabilityMeasure ν] :
    ∫ y, planar e₀ e₁ κ f₁ f₂ y ∂ν = (κ * ∫ y, f₁ y ∂ν) • e₀ + (∫ y, f₂ y ∂ν) • e₁ := by
  have i₁ : Integrable (fun y ↦ (κ * f₁ y) • e₀) ν :=
    ((integrable_of_abs_le hf₁ hf₁B).const_mul κ).smul_const e₀
  have i₂ : Integrable (fun y ↦ f₂ y • e₁) ν := (integrable_of_abs_le hf₂ hf₂B).smul_const e₁
  unfold planar
  rw [integral_add i₁ i₂, integral_smul_const, integral_smul_const, integral_const_mul]







theorem ContinuesWith.collinear [IsMarkovKernel K] (hK : ContinuesWith R n K) (ha : 0 < a)
    (hn : 1 ≤ n)
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0)
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hgB : ∀ e, |g e| ≤ B) (hf₁B : ∀ e, |f₁ e| ≤ B) (hf₂B : ∀ e, |f₂ e| ≤ B) (hc : 0 ≤ c)
    (hgK : ∀ e, featureVariance (K e) g = 0)
    (hK₁ : ∀ e, ∫ y, f₁ y ∂K e = c * g e) (hK₂ : ∀ e, ∫ y, f₂ y ∂K e = 0) (x : Fin n → E)
    (hq₁ : ∫ y, f₁ y ∂R.opinion n x = 0) (hq₂ : ∫ y, f₂ y ∂R.opinion n x = 0)
    (hlaw : (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (fun p : ProbabilityMeasure E ↦ ∫ y, f₁ y ∂(p : Measure E)) =
      (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (fun p : ProbabilityMeasure E ↦ ∫ y, g y ∂(p : Measure E))) :
    let Φ := planar e₀ e₁ κ f₁ f₂
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let m₁ := ∫ y, f₁ y ^ 2 ∂q
    let m₂ := ∫ y, f₂ y ^ 2 ∂q
    featureVariance q Φ = κ ^ 2 * m₁ + m₂ ∧
    R.featureLoss Φ n x = n / (a + n + 1) * (κ ^ 2 * (1 - c ^ 2) * m₁ + m₂) ∧
    quadraticTransportSq L L' =
      ENNReal.ofReal (n / (a + n + 1) * (κ ^ 2 * (1 - c) ^ 2 * m₁ + m₂)) := by
  intro Φ q F L L' m₁ m₂
  have hs : 0 < a + n := by positivity
  let μ : Measure (ProbabilityMeasure E) := stickLaw (a + n) hs q
  have hΦm : Measurable Φ := measurable_planar hf₁ hf₂
  have hΦB : ∀ e, ‖Φ e‖ ≤ |κ| * B + B := norm_planar_le h₀ h₁ hf₁B hf₂B
  have hint (ν : Measure E) [IsProbabilityMeasure ν] :
      ∫ y, Φ y ∂ν = (κ * ∫ y, f₁ y ∂ν) • e₀ + (∫ y, f₂ y ∂ν) • e₁ :=
    integral_planar hf₁ hf₂ hf₁B hf₂B ν
  have hΦq : ∫ z, Φ z ∂q = 0 := by
    rw [hint q, hq₁, hq₂, mul_zero, zero_smul, zero_smul, add_zero]
  have hΦK (e : E) : ∫ y, Φ y ∂K e = g e • ((κ * c) • e₀) := by
    rw [hint (K e), hK₁, hK₂, zero_smul, add_zero, smul_smul]
    congr 1
    ring
  have hA {f : E → ℝ} (hf : Measurable f) :
      Measurable fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have hAB {f : E → ℝ} (hfB : ∀ e, |f e| ≤ B) (p : ProbabilityMeasure E) :
      |∫ y, f y ∂(p : Measure E)| ≤ B := abs_integral_le_of_abs_le hfB
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hτ := (R.stronglyMeasurable_terminalFeature hg.stronglyMeasurable n x).measurable
  have hline : Measurable fun t : ℝ ↦ F (t • ((κ * c) • e₀)) :=
    hF.comp (measurable_id.smul_const _)
  have hU : Measurable fun p : ProbabilityMeasure E ↦
      (c * (Real.sqrt n * κ * ∫ y, f₁ y ∂(p : Measure E))) • e₀ :=
    (((hA hf₁).const_mul _).const_mul c).smul_const e₀
  have hL : L = μ.map fun p : ProbabilityMeasure E ↦
      (c * (Real.sqrt n * κ * ∫ y, f₁ y ∂(p : Measure E))) • e₀ := by
    calc L = (continuation (R.future n) x).map
          fun y ↦ F (R.terminalFeature g n x y • ((κ * c) • e₀)) :=
        Measure.map_congr ((hK.terminalFeature_smul ha hΦm.stronglyMeasurable hΦB hg hgB hΦK
          x).mono fun y hy ↦ by simp only [Function.comp_apply, hy])
      _ = ((continuation (R.future n) x).map (R.terminalFeature g n x)).map
          fun t ↦ F (t • ((κ * c) • e₀)) := (Measure.map_map hline hτ).symm
      _ = (μ.map fun p : ProbabilityMeasure E ↦ ∫ y, f₁ y ∂(p : Measure E)).map
          fun t ↦ F (t • ((κ * c) • e₀)) := by
        rw [hK.terminalFeature_law ha hn hg hgB hgK x, ← hlaw]
      _ = μ.map fun p : ProbabilityMeasure E ↦
          F ((∫ y, f₁ y ∂(p : Measure E)) • ((κ * c) • e₀)) :=
        Measure.map_map hline (hA hf₁)
      _ = _ := by
        refine Measure.map_congr (Eventually.of_forall fun p ↦ ?_)
        simp only [F, hΦq, sub_zero, smul_smul]
        congr 1
        ring
  have hL' : L' = μ.map fun p : ProbabilityMeasure E ↦
      (Real.sqrt n * κ * ∫ y, f₁ y ∂(p : Measure E)) • e₀ +
        (Real.sqrt n * ∫ y, f₂ y ∂(p : Measure E)) • e₁ := by
    refine Measure.map_congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, F, hΦq, sub_zero, hint (p : Measure E), smul_add, smul_smul]
    congr 2
    ring
  have hb : BetaMarginals μ (evaluation E) q (a + n) := stickLaw_beta hs q
  have hvar {f : E → ℝ} (hf : Measurable f) (hfB : ∀ e, |f e| ≤ B) (h0 : ∫ y, f y ∂q = 0) :
      ∫ p, (∫ y, f y ∂(p : Measure E)) ^ 2 ∂μ = (∫ y, f y ^ 2 ∂q) / (a + n + 1) := by
    have h := variance_of_beta hs hb hf.stronglyMeasurable (memLp_two_of_abs_le hf hfB)
    simpa only [featureVariance, h0, evaluation_apply, sub_zero, Real.norm_eq_abs, sq_abs,
      abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h
  have hmem {f : E → ℝ} (hf : Measurable f) (hfB : ∀ e, |f e| ≤ B) :
      MemLp (fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E)) 2 μ :=
    MemLp.of_bound (hA hf).aestronglyMeasurable B (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      exact hAB hfB p)
  have ht : MemLp (fun p : ProbabilityMeasure E ↦
      Real.sqrt n * κ * ∫ y, f₁ y ∂(p : Measure E)) 2 μ := (hmem hf₁ hf₁B).const_mul _
  have hr : MemLp (fun p : ProbabilityMeasure E ↦
      Real.sqrt n * ∫ y, f₂ y ∂(p : Measure E)) 2 μ := (hmem hf₂ hf₂B).const_mul _
  have hT : ∫ p, (Real.sqrt n * κ * ∫ y, f₁ y ∂(p : Measure E)) ^ 2 ∂μ =
      n * κ ^ 2 * (m₁ / (a + n + 1)) := by
    simp_rw [mul_pow]
    rw [integral_const_mul, hvar hf₁ hf₁B hq₁, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hR : ∫ p, (Real.sqrt n * ∫ y, f₂ y ∂(p : Measure E)) ^ 2 ∂μ =
      n * (m₂ / (a + n + 1)) := by
    simp_rw [mul_pow]
    rw [integral_const_mul, hvar hf₂ hf₂B hq₂, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsq {f : E → ℝ} (hf : Measurable f) (hfB : ∀ e, |f e| ≤ B) :
      Integrable (fun y ↦ f y ^ 2) q := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_of_abs_le (q := q) hf hfB).norm.integrable_sq
  have hC1 : featureVariance q Φ = κ ^ 2 * m₁ + m₂ := by
    unfold featureVariance
    rw [hΦq, norm_zero, zero_pow two_ne_zero, sub_zero]
    simp_rw [Φ, planar, norm_pair_sq h₀ h₁ h₀₁, mul_pow]
    rw [integral_add ((hsq hf₁ hf₁B).const_mul _) (hsq hf₂ hf₂B), integral_const_mul]
  have hp : (0 : ℝ) < a + n + 1 := by positivity
  obtain ⟨h2, -⟩ := R.scaledFeature_second ha n x hΦm.stronglyMeasurable
    (MemLp.of_bound hΦm.aestronglyMeasurable _ (Eventually.of_forall hΦB))
  have hLs : (R.scaledFeatureLaw Φ n x : Measure H) = L := rfl
  have hc2 : Continuous fun z : H ↦ ‖z‖ ^ 2 := continuous_norm.pow 2
  rw [hLs, hL, integral_map hU.aemeasurable hc2.aestronglyMeasurable] at h2
  simp_rw [norm_smul, h₀, mul_one, Real.norm_eq_abs, sq_abs, mul_pow c] at h2
  rw [integral_const_mul, hT, hC1] at h2
  refine ⟨hC1, ?_, ?_⟩
  · have h3 : R.featureLoss Φ n x = n / (a + n + 1) * (κ ^ 2 * m₁ + m₂) -
        c ^ 2 * (n * κ ^ 2 * (m₁ / (a + n + 1))) := by linarith
    rw [h3]
    field_simp
    ring
  · rw [hL, hL', line_cost h₀ h₁ h₀₁ ht hr hc, hT, hR]
    congr 1
    field_simp

end CovarianceLoss.TransportRegion
