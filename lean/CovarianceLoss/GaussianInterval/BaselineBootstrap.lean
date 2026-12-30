import CovarianceLoss.GaussianInterval.BayesianBootstrap
import CovarianceLoss.GaussianInterval.CellLimits
import CovarianceLoss.GaussianInterval.EmpiricalUrn
import CovarianceLoss.GaussianInterval.LoCoupling
import CovarianceLoss.GaussianInterval.PairedQuantile
import CovarianceLoss.GaussianInterval.PastOccupation
import Mathlib.Probability.Kernel.Posterior













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

namespace HarmonicRule

section Centering

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a B : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H}

theorem integral_polyaRule_opinion (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ Q₀) (n : ℕ)
    (x : Fin n → E) : ∫ y, Φ y ∂((polyaRule Q₀ ha).opinion n x) =
      (a / (a + n)) • ∫ y, Φ y ∂Q₀ + (a + n)⁻¹ • ∑ i, Φ (x i) := by
  have h0 : 0 ≤ (a + n)⁻¹ := by positivity
  have h1 (i : Fin n) : Integrable Φ (ENNReal.ofReal (a + n)⁻¹ • Measure.dirac (x i)) :=
    (integrable_dirac' hΦ eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h2 := integral_weightedAtoms x (w := fun _ => (a + n)⁻¹) (fun _ => h0) hΦ
  rw [weightedAtoms] at h2
  rw [polyaRule_opinion, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (integrable_finsetSum_measure.2 fun i _ => h1 i), integral_smul_measure, h2,
    ENNReal.toReal_ofReal (by positivity), Finset.smul_sum]



theorem smul_integral_sub_empiricalMean (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ Q₀) (n : ℕ)
    (x : Fin n → E) :
    √n • (∫ y, Φ y ∂((polyaRule Q₀ ha).opinion n x) - empiricalMean Φ n x) =
      (a * (√n / (a + n))) • (∫ y, Φ y ∂Q₀ - empiricalMean Φ n x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h0 : a + n ≠ 0 := by positivity
    have h1 : ∑ i, Φ (x i) = (n : ℝ) • empiricalMean Φ n x := by
      rw [empiricalMean, smul_smul, mul_inv_cancel₀ hn', one_smul]
    have h2 : a / (a + n) = 1 - (a + n)⁻¹ * n := by field_simp; ring
    have h3 : a * (√n / (a + n)) = √n * (a / (a + n)) := by ring
    have h4 : (a / (a + n)) • empiricalMean Φ n x =
        empiricalMean Φ n x - ((a + n)⁻¹ * n) • empiricalMean Φ n x := by
      rw [h2, sub_smul, one_smul]
    rw [integral_polyaRule_opinion Q₀ ha hΦ hi, h1, h3, ← smul_smul,
      smul_sub (a / (a + n)), h4, smul_smul (a + n : ℝ)⁻¹]
    congr 1
    abel

 
theorem norm_smul_integral_sub_empiricalMean_le (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ‖√n • (∫ y, Φ y ∂((polyaRule Q₀ ha).opinion n x) - empiricalMean Φ n x)‖ ≤
      2 * a * B * (√n / (a + n)) := by
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure Q₀
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z)
  have h0 : 0 ≤ a * (√n / (a + n)) := by positivity
  have h1 : ‖∫ y, Φ y ∂Q₀‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := Q₀) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h2 : ‖empiricalMean Φ n x‖ ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [empiricalMean] using hB0
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [empiricalMean, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn']
      calc ‖∑ i, Φ (x i)‖ ≤ ∑ _i : Fin n, B := norm_sum_le_of_le _ fun i _ => hB (x i)
        _ = n * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [smul_integral_sub_empiricalMean Q₀ ha hΦ (Integrable.of_bound hΦ.aestronglyMeasurable B
    (ae_of_all _ hB)), norm_smul, Real.norm_of_nonneg h0]
  calc a * (√n / (a + n)) * ‖∫ y, Φ y ∂Q₀ - empiricalMean Φ n x‖
      ≤ a * (√n / (a + n)) * (B + B) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) h0
    _ = 2 * a * B * (√n / (a + n)) := by ring

 
theorem tendsto_smul_integral_sub_empiricalMean (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => √n • (∫ y, Φ y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => norm_smul_integral_sub_empiricalMean_le Q₀ ha hΦ hB n _)
    (tendsto_const_mul_sqrt_div ha (2 * a * B))

end Centering

section Images

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [TopologicalSpace E] [PolishSpace E] [BorelSpace E] {a : ℝ} (R : HarmonicRule E a)

 
theorem map_terminalFeature_eq (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    (continuation (R.future n) x).map (R.terminalFeature Φ n x) =
      (R.occupationPosterior n x).map
        fun m : ProbabilityMeasure E => ∫ y, Φ y ∂(m : Measure E) := by
  have hF : Measurable fun m : ProbabilityMeasure E => ∫ y, Φ y ∂(m : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hm : Measurable (R.occupation ∘ joinedPath x) :=
    R.measurable_occupation.comp ((measurable_joinedPath n).comp measurable_prodMk_left)
  rw [occupationPosterior_apply, Measure.map_map hF hm]
  refine Measure.map_congr ?_
  filter_upwards [R.occupation_feature ha n x hΦ hi] with y hy
  exact hy.2.1

 
theorem terminalLaw_eq_map (ha : 0 < a) {f : E → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw f n x = (R.occupationPosterior n x).map
      fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) := by
  have hF : Measurable fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have hm : Measurable (R.occupation ∘ joinedPath x) :=
    R.measurable_occupation.comp ((measurable_joinedPath n).comp measurable_prodMk_left)
  have hi : MemLp f 2 (R.opinion n x) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hB y)
  rw [R.terminalLaw_apply hf, occupationPosterior_apply, Measure.map_map hF hm]
  refine Measure.map_congr ?_
  filter_upwards [R.occupation_feature ha n x hf.stronglyMeasurable hi,
    (R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf hB x] with y h1 h2
  exact tendsto_nhds_unique h2 h1.2.2.1

end Images

end HarmonicRule

section Bootstrap

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {f : E → ℝ} {n : ℕ}
  [NeZero n] (x : Fin n → E)



theorem bootstrapKernel_eq_map (hf : Measurable f) :
    bootstrapKernel hf n x = (stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).map
      fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) := by
  have hF : Measurable fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have hg : Measurable (gammaNormalized : (Fin n → ℝ) → Fin n → ℝ) := measurable_gammaNormalized
  have hm : Measurable fun e => bootstrapMeasure x (gammaNormalized e) :=
    (measurable_bootstrapMeasure x).comp hg
  have h1 := ae_bootstrapMeasure_eq x
  rw [← map_gammaNormalized_unitExponentials] at h1
  rw [← map_bootstrapMeasure_unitExponentials, Measure.map_map hF hm, bootstrapKernel_apply]
  refine Measure.map_congr ?_
  filter_upwards [ae_of_ae_map hg.aemeasurable h1] with e he
  change bootstrapMean f x e = ∫ y, f y ∂(bootstrapMeasure x (gammaNormalized e) : Measure E)
  rw [he.2.2, integral_weightedAtoms x he.1 hf.stronglyMeasurable, bootstrapMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, gammaNormalized, gammaTotal]
  ring

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E] {a B : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem wassersteinTwo_baseline_bootstrap_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    wassersteinTwo ((HarmonicRule.polyaRule Q₀ ha).terminalLaw f n x) (bootstrapKernel hf n x) ≤
      ENNReal.ofReal (2 * B * √(a / (a + n))) := by
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure Q₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z)
  have h1 := quadraticTransportSq_baseline_le Q₀ ha x hf.stronglyMeasurable
    (fun y => by rw [Real.norm_eq_abs]; exact hB y)
  rw [← HarmonicRule.terminalLaw_eq_map _ ha hf hB, ← bootstrapKernel_eq_map x hf,
    ← wassersteinTwo_sq] at h1
  have h2 : ENNReal.ofReal (4 * B ^ 2 * (a / (a + n))) =
      ENNReal.ofReal (2 * B * √(a / (a + n))) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  rw [h2] at h1
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1

end Bootstrap

section Posterior

variable (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]



noncomputable def independentDraws (n : ℕ) : Kernel (ProbabilityMeasure E) (Fin n → E) :=
  (drawSequence E).map (samplePrefix n)

theorem independentDraws_apply (n : ℕ) (m : ProbabilityMeasure E) :
    independentDraws E n m = Measure.pi fun _ : Fin n => (m : Measure E) := by
  rw [independentDraws, Kernel.map_apply _ (measurable_samplePrefix n), drawSequence_apply,
    map_samplePrefix]

instance isMarkovKernel_independentDraws (n : ℕ) : IsMarkovKernel (independentDraws E n) :=
  Kernel.IsMarkovKernel.map _ (measurable_samplePrefix n)

variable {E} [TopologicalSpace E] [PolishSpace E] [BorelSpace E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a)

attribute [local instance] probabilityMeasure_standardBorel law_nonempty



theorem occupationPosterior_polyaRule_eq_posterior (n : ℕ) :
    (HarmonicRule.polyaRule Q₀ ha).occupationPosterior n
      =ᵐ[independentDraws E n ∘ₘ stickLaw a ha Q₀]
        posterior (independentDraws E n) (stickLaw a ha Q₀) := by
  have hs : Measurable (samplePrefix (E := E) n) := measurable_samplePrefix n
  refine ae_eq_posterior_of_compProd_eq ?_
  have h1 : independentDraws E n ∘ₘ stickLaw a ha Q₀ =
      (HarmonicRule.polyaRule Q₀ ha).workingLaw.map (samplePrefix n) := by
    rw [HarmonicRule.workingLaw_polyaRule, independentDraws, Measure.map_comp _ _ hs]
  have h2 : (HarmonicRule.polyaRule Q₀ ha).occupationPosterior n =
      stickKernel (a + n) (by positivity) ((HarmonicRule.polyaRule Q₀ ha).opinion n) := by
    ext x : 1
    rw [HarmonicRule.occupationPosterior_polyaRule]
    rfl
  rw [h1, h2, ← HarmonicRule.drawSequence_posterior, independentDraws, Measure.compProd_map hs,
    Measure.map_map measurable_swap (measurable_id.prodMap hs)]
  rfl

end Posterior

end CovarianceLoss.GaussianInterval
