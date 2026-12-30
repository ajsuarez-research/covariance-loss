import CovarianceLoss.ContinuationLimit.ContrastLimit
import CovarianceLoss.GaussianProjections
import CovarianceLoss.ScalarStickLimit
import CovarianceLoss.SpectralCollapse.CredibleBall
import CovarianceLoss.TraceVariance




















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

section Image

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [SecondCountableTopology F] in
 
theorem errorLaw_clm (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (L : H →L[ℝ] F) (m n : ℕ) (x : Fin n → E) :
    errorLaw R (fun y => L (Φ y)) m n x = (errorLaw R Φ m n x).map L := by
  have hi (p : Measure E) [IsProbabilityMeasure p] : Integrable Φ p := integrable_of_norm_le hΦ hB p
  rw [errorLaw, errorLaw,
    Measure.map_map L.continuous.measurable (measurable_scaledError R hΦ m n x)]
  refine Measure.map_congr ?_
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ (hi _)] with y hy
  have h1 : R.terminalFeature (fun y => L (Φ y)) n x y = L (R.terminalFeature Φ n x y) := by
    refine Tendsto.limUnder_eq ?_
    refine ((L.continuous.tendsto _).comp hy).congr fun k => ?_
    exact (L.integral_comp_comm (hi _)).symm
  rw [Function.comp_apply, h1, L.integral_comp_comm (hi _), ← map_sub, map_smul]

omit [SecondCountableTopology F] in
 
theorem scaledFeatureLaw_clm (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (L : H →L[ℝ] F) (n : ℕ) (x : Fin n → E) :
    (R.scaledFeatureLaw (fun y => L (Φ y)) n x : Measure F) =
      (R.scaledFeatureLaw Φ n x : Measure H).map L := by
  rw [errorLaw_self R (L.continuous.comp_stronglyMeasurable hΦ), errorLaw_self R hΦ,
    errorLaw_clm R ha hΦ hB]

 
theorem scaledFeatureLaw_inner (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (t : H) (n : ℕ) (x : Fin n → E) :
    (R.scaledFeatureLaw (fun y => ⟪t, Φ y⟫) n x : Measure ℝ) =
      (R.scaledFeatureLaw Φ n x : Measure H).map fun z => ⟪t, z⟫ :=
  scaledFeatureLaw_clm R ha hΦ hB (innerSL ℝ t) n x

end Image

section Tail

 
theorem integral_norm_sq_scaledFeatureLaw_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (n : ℕ)
    (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ n x : Measure H) ≤ featureVariance (R.opinion n x) Φ := by
  rw [(R.scaledFeature_second ha n x hΦ hi).1]
  have h1 := R.featureLoss_nonneg ha hΦ n x hi
  have h2 : 0 ≤ featureVariance (R.opinion n x) Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  have h3 : (n : ℝ) / (a + n + 1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith)
  linarith [mul_le_mul_of_nonneg_right h3 h2]

variable {κ : Type*} {b : κ → H}

 
noncomputable def residualMap (b : κ → H) (s : Finset κ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ∑ j ∈ s, (innerSL ℝ (b j)).smulRight (b j)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem residualMap_apply (b : κ → H) (s : Finset κ) (z : H) :
    residualMap b s z = z - ∑ j ∈ s, ⟪b j, z⟫ • b j := by
  simp [residualMap]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace E]
  [Nonempty E] in


theorem featureVariance_residual (hb : Orthonormal ℝ b) (s : Finset κ) {q : Measure E}
    [IsProbabilityMeasure q] (hi : MemLp Φ 2 q) :
    featureVariance q (fun y => residualMap b s (Φ y)) =
      featureVariance q Φ - ∑ j ∈ s, featureVariance q (fun y => ⟪b j, Φ y⟫) := by
  have h1 := hi.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h2 (j : κ) : Integrable (fun y => ‖⟪b j, Φ y⟫‖ ^ 2) q :=
    (hi.const_inner (𝕜 := ℝ) (b j)).norm.integrable_sq
  have h3 (z : H) : ‖residualMap b s z‖ ^ 2 = ‖z‖ ^ 2 - ∑ j ∈ s, ‖⟪b j, z⟫‖ ^ 2 := by
    rw [residualMap_apply, projection_residual hb]
  unfold featureVariance
  rw [(residualMap b s).integral_comp_comm h1]
  simp only [h3]
  rw [integral_sub hi.norm.integrable_sq (integrable_finsetSum s fun j _ => h2 j),
    integral_finsetSum s fun j _ => h2 j, Finset.sum_sub_distrib]
  simp only [integral_inner h1]
  ring

end Tail

section Limit






theorem exists_gaussian_limit_of_scalar (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (x : ∀ j, Fin (n j) → E) {v : H → ℝ≥0}
    (h : ∀ t : H, Tendsto (fun j => R.scaledFeatureLaw (fun y => ⟪t, Φ y⟫) (n j) (x j)) atTop
      (𝓝 (gaussianReal 0 (v t)).toProbabilityMeasure))
    {κ : Type*} {b : κ → H} (hb : Orthonormal ℝ b)
    (htail : ∀ c : ℝ, 0 < c → ∃ s : Finset κ, ∀ᶠ j in atTop,
      featureVariance (R.opinion (n j) (x j)) (fun y => residualMap b s (Φ y)) ≤ c) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      (∀ t : H, (G : Measure H).map (fun z => ⟪t, z⟫) = gaussianReal 0 (v t)) ∧
      Tendsto (fun j => wassersteinTwo (R.scaledFeatureLaw Φ (n j) (x j) : Measure H)
        (G : Measure H)) atTop (𝓝 0) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : MemLp Φ 2 q := memLp_two_of_norm_le hΦ hB q
  have h4 (j : ℕ) := (R.scaledFeature_fourth ha (n j) (x j) hΦ hB).1
  have ht : IsTightMeasureSet
      (Set.range fun j => (R.scaledFeatureLaw Φ (n j) (x j) : Measure H)) := by
    refine tight_of_projection_tails hb (fun j => memLp_two_of_fourth (h4 j))
      ⟨B ^ 2, Eventually.of_forall fun j => (integral_norm_sq_scaledFeatureLaw_le R ha hΦ _ _
        (hi _)).trans (HarmonicRule.featureVariance_le_sq hB)⟩ fun c hc => ?_
    obtain ⟨s, hs⟩ := htail c hc
    refine ⟨s, hs.mono fun j hj => le_trans (le_of_eq ?_)
      ((integral_norm_sq_scaledFeatureLaw_le R ha
        ((residualMap b s).continuous.comp_stronglyMeasurable hΦ) (n j) (x j)
          ((residualMap b s).comp_memLp' (hi _))).trans hj)⟩
    rw [scaledFeatureLaw_clm R ha hΦ hB, integral_map (residualMap b s).continuous.aemeasurable
      (by fun_prop)]
    simp only [residualMap_apply]
  obtain ⟨G, hG, hlim⟩ := limit_of_tight_inner_laws
    (ν := fun t => (gaussianReal 0 (v t)).toProbabilityMeasure) ht fun t => by
      refine (h t).congr fun j => ProbabilityMeasure.toMeasure_injective ?_
      rw [ProbabilityMeasure.toMeasure_map, scaledFeatureLaw_inner R ha hΦ hB]
  have hm (t : H) : (G : Measure H).map (fun z => ⟪t, z⟫) = gaussianReal 0 (v t) := by
    rw [← ProbabilityMeasure.toMeasure_map, hG, Measure.coe_toProbabilityMeasure]
  obtain ⟨hg, hc, -⟩ := centered_of_inner_gaussian hm
  exact ⟨G, hg, hc, hm, tendsto_wassersteinTwo_of_fourth hlim h4⟩

 
theorem tendsto_wassersteinTwo_of_scalar (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (x : ∀ j, Fin (n j) → E) {v : H → ℝ≥0}
    (h : ∀ t : H, Tendsto (fun j => R.scaledFeatureLaw (fun y => ⟪t, Φ y⟫) (n j) (x j)) atTop
      (𝓝 (gaussianReal 0 (v t)).toProbabilityMeasure))
    {κ : Type*} {b : κ → H} (hb : Orthonormal ℝ b)
    (htail : ∀ c : ℝ, 0 < c → ∃ s : Finset κ, ∀ᶠ j in atTop,
      featureVariance (R.opinion (n j) (x j)) (fun y => residualMap b s (Φ y)) ≤ c)
    {G : ProbabilityMeasure H}
    (hG : ∀ t : H, (G : Measure H).map (fun z => ⟪t, z⟫) = gaussianReal 0 (v t)) :
    Tendsto (fun j => wassersteinTwo (R.scaledFeatureLaw Φ (n j) (x j) : Measure H)
      (G : Measure H)) atTop (𝓝 0) := by
  obtain ⟨G', -, -, hG', hlim⟩ := exists_gaussian_limit_of_scalar R ha hΦ hB x h hb htail
  have h1 : G' = G := eq_of_inner_laws fun t => ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hG', hG])
  rwa [h1] at hlim

omit [StandardBorelSpace E] [Nonempty E] in



theorem exists_residual_le_of_traceNorm (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    {p : Measure E} [IsProbabilityMeasure p] {q : ℕ → Measure E} [∀ j, IsProbabilityMeasure (q j)]
    (ht : Tendsto (fun j => traceNorm (featureCovariance (q j) Φ - featureCovariance p Φ)) atTop
      (𝓝 0)) {κ : Type*} [Countable κ] (b : HilbertBasis κ ℝ H) {c : ℝ} (hc : 0 < c) :
    ∃ s : Finset κ, ∀ᶠ j in atTop,
      featureVariance (q j) (fun y => residualMap b s (Φ y)) ≤ c := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : MemLp Φ 2 q := memLp_two_of_norm_le hΦ hB q
  obtain ⟨hV, hv⟩ := tendsto_featureVariance_of_trace (fun j => hi (q j)) (hi p) ht
  obtain ⟨s, hs⟩ := ((featureVariance_trace b (hi p)).eventually
    (lt_mem_nhds (sub_lt_self _ hc))).exists
  have h1 := hV.sub (tendsto_finsetSum s fun k _ => hv (b k))
  refine ⟨s, (h1.eventually (ge_mem_nhds (sub_lt_comm.mp hs))).mono fun j hj => ?_⟩
  rwa [featureVariance_residual b.orthonormal s (hi (q j))]

end Limit

section Settle

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]



theorem tendsto_scaledFeatureLaw_of_settlesAt (ha : 0 < a) {f : E → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) {Ψ : E → G} (hΨ : StronglyMeasurable Ψ) {C : ℝ}
    (hC : ∀ y, ‖Ψ y‖ ≤ C) {ψ : G} {v : ℝ} (hv : 0 ≤ v) (h : SettlesAt R f Ψ ψ v) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (x : ∀ j, Fin (n j) → E)
    (hx : Tendsto (fun j => ∫ z, Ψ z ∂R.opinion (n j) (x j)) atTop (𝓝 ψ)) :
    Tendsto (fun j => R.scaledFeatureLaw f (n j) (x j)) atTop
      (𝓝 (gaussianReal 0 v.toNNReal).toProbabilityMeasure) := by
  refine tendsto_weak_of_wassersteinTwo ?_
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_centredErrorLaw_le R ha hf hB hΨ hC hv h hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((hn.eventually_ge_atTop N).and (Metric.tendsto_nhds.1 hx δ hδ))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hJ j hj
  rw [dist_eq_norm] at h2
  have h3 := hN (n j) h1 (x j) h2.le
  rwa [centredErrorLaw_terminalLaw R ha hf hB] at h3






theorem tendsto_wassersteinTwo_of_settlesAt (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {Ψ : H → E → G} (hΨ : ∀ t, StronglyMeasurable (Ψ t)) {C : H → ℝ}
    (hC : ∀ t y, ‖Ψ t y‖ ≤ C t) {ψ : H → G} {v : H → ℝ} (hv : ∀ t, 0 ≤ v t)
    (hloc : ∀ t, SettlesAt R (fun y => ⟪t, Φ y⟫) (Ψ t) (ψ t) (v t)) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (x : ∀ j, Fin (n j) → E)
    (hx : ∀ t, Tendsto (fun j => ∫ z, Ψ t z ∂R.opinion (n j) (x j)) atTop (𝓝 (ψ t)))
    {p : Measure E} [IsProbabilityMeasure p]
    (htr : Tendsto (fun j => traceNorm (featureCovariance (R.opinion (n j) (x j)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0)) {N : ProbabilityMeasure H}
    (hN : ∀ t : H, (N : Measure H).map (fun z => ⟪t, z⟫) = gaussianReal 0 (v t).toNNReal) :
    Tendsto (fun j => wassersteinTwo (R.scaledFeatureLaw Φ (n j) (x j) : Measure H)
      (N : Measure H)) atTop (𝓝 0) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_orthonormal b.orthonormal
  exact tendsto_wassersteinTwo_of_scalar R ha hΦ hB x (v := fun t => (v t).toNNReal)
    (fun t => tendsto_scaledFeatureLaw_of_settlesAt R ha
      (stronglyMeasurable_inner_left hΦ t).measurable (abs_inner_le_of_norm_le hB t) (hΨ t) (hC t)
        (hv t) (hloc t) hn x (hx t)) b.orthonormal
    (fun _ hc => exists_residual_le_of_traceNorm hΦ hB htr b hc) hN

end Settle

end CovarianceLoss.ContinuationLimit
