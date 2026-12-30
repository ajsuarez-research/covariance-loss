import CovarianceLoss.GaussianInterval.PooledDichotomy
import CovarianceLoss.GaussianInterval.VaryingPrefix














namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal RealInnerProductSpace

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}

section Limits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem TendsRows.tendsto_mean_displacement (h : TendsRows R S) (Φ : E → H) (n k : ℕ)
    (x : Fin n → E) (m : H) :
    Tendsto (fun j => ∫ z, ‖∫ e, Φ e ∂((R j).opinion (n + k) z) - m‖ ∂(historyLaw (R j) n k x))
      atTop (𝓝 (∫ z, ‖∫ e, Φ e ∂(S.opinion (n + k) z) - m‖ ∂(historyLaw S n k x))) := by
  have h1 (z : Fin (n + k) → E) : Tendsto (fun j => ∫ e, Φ e ∂((R j).opinion (n + k) z)) atTop
      (𝓝 (∫ e, Φ e ∂(S.opinion (n + k) z))) :=
    tendsto_integral_of_tendsto_singleton (h.1 (n + k) z) fun _ => tendsto_const_nhds
  exact tendsto_integral_of_tendsto_singleton (μ := fun j => historyLaw (R j) n k x)
    (f := fun j z => ‖∫ e, Φ e ∂((R j).opinion (n + k) z) - m‖)
    (g := fun z => ‖∫ e, Φ e ∂(S.opinion (n + k) z) - m‖) (h.tendsto_historyLaw n k x)
    fun z => ((h1 z).sub_const m).norm

 
theorem TendsRows.tendsto_first_moment (h : TendsRows R S) (ha : 0 < a) (Φ : E → H) (n : ℕ)
    (x : Fin n → E) (m : H) :
    Tendsto (fun j => ∫ y, ‖(R j).terminalFeature Φ n x y - m‖ ∂(continuation ((R j).future n) x))
      atTop (𝓝 (∫ y, ‖S.terminalFeature Φ n x y - m‖ ∂(continuation (S.future n) x))) := by
  have hG : LipschitzWith (1 * (1 + 0)) fun p : H × H => ‖p.2 - m‖ :=
    lipschitzWith_one_norm.comp (LipschitzWith.prod_snd.sub (LipschitzWith.const m))
  exact h.tendsto_integral_pair ha Φ hG n 0 x

 
theorem TendsRows.tendsto_second_moment (h : TendsRows R S) (ha : 0 < a) (Φ : E → H) (n : ℕ)
    (x : Fin n → E) (m : H) :
    Tendsto (fun j => ∫ y, ‖(R j).terminalFeature Φ n x y - m‖ ^ 2
        ∂(continuation ((R j).future n) x))
      atTop (𝓝 (∫ y, ‖S.terminalFeature Φ n x y - m‖ ^ 2 ∂(continuation (S.future n) x))) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ e, ‖Φ e‖ ≤ B := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun e => ‖Φ e‖).bddAbove
    exact ⟨C, fun e => hC ⟨e, rfl⟩⟩
  have hΦ : StronglyMeasurable Φ := .of_discrete
  have hcont : Continuous fun u : H => min (‖u - m‖ ^ 2) ((B + ‖m‖) ^ 2) := by fun_prop
  have h1 (T : HarmonicRule E a) :
      ∫ y, ‖T.terminalFeature Φ n x y - m‖ ^ 2 ∂(continuation (T.future n) x) =
        ∫ u, min (‖u - m‖ ^ 2) ((B + ‖m‖) ^ 2) ∂(terminalFeatureLaw Φ T n x : Measure H) := by
    have h2 : ∫ u, min (‖u - m‖ ^ 2) ((B + ‖m‖) ^ 2) ∂(terminalFeatureLaw Φ T n x : Measure H) =
        ∫ y, min (‖T.terminalFeature Φ n x y - m‖ ^ 2) ((B + ‖m‖) ^ 2)
          ∂(continuation (T.future n) x) :=
      integral_map (T.stronglyMeasurable_terminalFeature hΦ n x).measurable.aemeasurable
        hcont.aestronglyMeasurable
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [T.ae_norm_terminalFeature_le ha hΦ hB n x] with y hy
    exact (min_eq_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left hy _)) 2)).symm
  simp only [h1]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (h.tendsto_terminalLaw ha Φ n x))
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hcont ((B + ‖m‖) ^ 2) fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_right _ _)

end Limits

section Compactness

variable (f : E → ℝ)

omit [Nonempty E] in


theorem le_transport_of_tendsto {M L : ℕ → ProbabilityMeasure ℝ} {M₀ L₀ : ProbabilityMeasure ℝ}
    {B : ℝ} (hM : Tendsto M atTop (𝓝 M₀)) (hL : Tendsto L atTop (𝓝 L₀))
    (hMB : ∀ j, ∀ᵐ u ∂(M j : Measure ℝ), ‖u‖ ≤ B) (hLB : ∀ j, ∀ᵐ u ∂(L j : Measure ℝ), ‖u‖ ≤ B)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (h : ∀ j, ENNReal.ofReal (c j) ≤ quadraticTransportSq (M j : Measure ℝ) (L j : Measure ℝ)) :
    ENNReal.ofReal c₀ ≤ quadraticTransportSq (M₀ : Measure ℝ) (L₀ : Measure ℝ) := by
  have h4 (Q : ℕ → ProbabilityMeasure ℝ) (hQ : ∀ j, ∀ᵐ u ∂(Q j : Measure ℝ), ‖u‖ ≤ B) (j : ℕ) :
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 4) ∂(Q j : Measure ℝ) ≤ ((B ^ 4).toNNReal : ℝ≥0∞) := by
    refine (lintegral_mono_ae ((hQ j).mono fun u hu => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg u) hu 4))).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  have hroot : Continuous fun t : ℝ≥0∞ => t ^ (2 : ℝ)⁻¹ := ENNReal.continuous_rpow_const
  have h1 := (hroot.tendsto _).comp (tendsto_quadraticTransportSq_of_fourth hM (h4 M hMB))
  have h2 := (hroot.tendsto _).comp (tendsto_quadraticTransportSq_of_fourth hL (h4 L hLB))
  have h3 := (hroot.tendsto _).comp (ENNReal.tendsto_ofReal hc)
  have h5 := (h1.add_const (quadraticTransportSq (M₀ : Measure ℝ) (L₀ : Measure ℝ) ^
    (2 : ℝ)⁻¹)).add h2
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_add, add_zero] at h5
  refine (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)⁻¹) (by norm_num)).1
    (le_of_tendsto_of_tendsto' h3 h5 fun j => ?_)
  refine (ENNReal.rpow_le_rpow (h j) (by norm_num)).trans ?_
  refine (quadraticTransportSq_triangle (M j : Measure ℝ) (M₀ : Measure ℝ)
    (L j : Measure ℝ)).trans ?_
  rw [Function.comp_apply, Function.comp_apply, add_assoc]
  refine add_le_add le_rfl ((quadraticTransportSq_triangle (M₀ : Measure ℝ) (L₀ : Measure ℝ)
    (L j : Measure ℝ)).trans (add_le_add le_rfl ?_))
  rw [TransportRegion.quadraticTransportSq_comm]

 
theorem ae_norm_le_terminalFeatureLaw (ha : 0 < a) (T : HarmonicRule E a) {B : ℝ}
    (hB : ∀ e, ‖f e‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ u ∂(terminalFeatureLaw f T n x : Measure ℝ), ‖u‖ ≤ B :=
  (ae_map_iff (T.stronglyMeasurable_terminalFeature .of_discrete n x).measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).2
      (T.ae_norm_terminalFeature_le ha .of_discrete hB n x)

 
theorem ae_norm_le_pooledMidpointLaw (ha : 0 < a) (T : HarmonicRule E a) {B : ℝ}
    (hB : ∀ e, ‖f e‖ ≤ B) (n k : ℕ) (x : Fin n → E) :
    ∀ᵐ u ∂(pooledMidpointLaw T ha f n k x : Measure ℝ), ‖u‖ ≤ B := by
  have hf : StronglyMeasurable f := .of_discrete
  have hs : MeasurableSet {u : ℝ | ‖u‖ ≤ B} := measurableSet_le measurable_norm measurable_const
  have hm : Measurable fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E) :=
    (hf.integral_kernel (κ := evaluation E)).measurable
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, f y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hB)
  have hk := isMarkovKernel_midpointKernel T ha (n + k) hf
  have h1 : (pooledMidpointLaw T ha f n k x : Measure ℝ) =
      midpointKernel T ha (n + k) f ∘ₘ historyLaw T n k x := rfl
  rw [h1]
  refine (Measure.ae_comp_iff hs).2 (ae_of_all _ fun z => ?_)
  rw [midpointKernel_apply T ha (n + k) hf, midpointLaw]
  have h2 : Measurable fun p : ProbabilityMeasure E =>
      (1 / 2 : ℝ) • (∫ y, f y ∂(T.opinion (n + k) z) + ∫ y, f y ∂(p : Measure E)) :=
    (hm.const_add _).const_smul (1 / 2 : ℝ)
  have h6 (p : ProbabilityMeasure E) :
      ‖(1 / 2 : ℝ) • (∫ y, f y ∂(T.opinion (n + k) z) + ∫ y, f y ∂(p : Measure E))‖ ≤ B := by
    have h3 := norm_add_le (∫ y, f y ∂(T.opinion (n + k) z)) (∫ y, f y ∂(p : Measure E))
    have h4 := hb' (T.opinion (n + k) z)
    have h5 := hb' (p : Measure E)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  exact (ae_map_iff h2.aemeasurable hs).2 (ae_of_all _ h6)





theorem exists_small_terminal_move (ha : 0 < a) {n k : ℕ} (hN : 1 ≤ n + k) (x : Fin n → E)
    (q : Measure E) [IsProbabilityMeasure q] (hq : 0 < featureVariance q f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ T : HarmonicRule E a, T.opinion n x = q →
      ∫ z, ‖∫ e, f e ∂(T.opinion (n + k) z) - ∫ e, f e ∂q‖ ∂(historyLaw T n k x) ≤ c →
      ∫ y, ‖T.terminalFeature f n x y - ∫ e, f e ∂q‖ ^ 2 ∂(continuation (T.future n) x) ≤
        3 * (featureVariance q f / (4 * (a + (n + k : ℕ) + 1))) + c →
      ENNReal.ofReal (featureVariance q f / (4 * (a + (n + k : ℕ) + 1)) - c) ≤
        quadraticTransportSq (pooledMidpointLaw T ha f n k x : Measure ℝ)
          (terminalFeatureLaw f T n x : Measure ℝ) →
      ∫ y, ‖T.terminalFeature f n x y - ∫ e, f e ∂q‖ ∂(continuation (T.future n) x) ≤ δ := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  have hf : StronglyMeasurable f := .of_discrete
  set m := ∫ e, f e ∂q with hm
  set V₀ := featureVariance q f / (4 * (a + (n + k : ℕ) + 1)) with hV₀
  have hV₀pos : 0 < V₀ := by positivity
  by_contra hne
  push Not at hne
  have hj (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  choose T hTq hT1 hT2 hT3 hT4 using fun j : ℕ => hne (1 / (j + 1)) (hj j)
  obtain ⟨S, φ, hφ, hS⟩ := exists_subseq_tendsRows ha.le T
  have hlim0 : Tendsto (fun j => (1 / ((φ j : ℕ) + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hSq : S.opinion n x = q := by
    refine ext_iff_measureReal_singleton.2 fun e => tendsto_nhds_unique (hS.1 n x e) ?_
    simp only [hTq]
    exact tendsto_const_nhds
  have hW : ENNReal.ofReal V₀ ≤ quadraticTransportSq (pooledMidpointLaw S ha f n k x : Measure ℝ)
      (terminalFeatureLaw f S n x : Measure ℝ) := by
    refine le_transport_of_tendsto (hS.tendsto_pooledMidpoint ha f hN x)
      (hS.tendsto_terminalLaw ha f n x)
      (fun j => ae_norm_le_pooledMidpointLaw f ha (T (φ j)) hB n k x)
      (fun j => ae_norm_le_terminalFeatureLaw f ha (T (φ j)) hB n x)
      (c := fun j => V₀ - 1 / ((φ j : ℕ) + 1)) ?_ fun j => hT3 (φ j)
    simpa using hlim0.const_sub V₀
  have hzero : ∫ z, ‖∫ e, f e ∂(S.opinion (n + k) z) - m‖ ∂(historyLaw S n k x) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' (hS.tendsto_mean_displacement f n k x m) hlim0
      fun j => hT1 (φ j)) (integral_nonneg fun _ => norm_nonneg _)
  have hmean' := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    Integrable.of_finite).1 hzero
  have hmean (z : Fin (n + k) → E) (hz : historyLaw S n k x {z} ≠ 0) :
      ∫ e, f e ∂(S.opinion (n + k) z) = m :=
    sub_eq_zero.1 (norm_eq_zero.1 (ae_iff_of_countable.1 hmean' z hz))
  have hfirst : δ ≤ ∫ y, ‖S.terminalFeature f n x y - m‖ ∂(continuation (S.future n) x) :=
    ge_of_tendsto' (hS.tendsto_first_moment ha f n x m) fun j => (hT4 (φ j)).le
  have hsecond : ∫ y, ‖S.terminalFeature f n x y - m‖ ^ 2 ∂(continuation (S.future n) x) ≤
      3 * V₀ :=
    le_of_tendsto_of_tendsto' (hS.tendsto_second_moment ha f n x m)
      (by simpa using hlim0.const_add (3 * V₀)) fun j => hT2 (φ j)
  have hX : featureVariance (historyLaw S n k x) (fun z => ∫ e, f e ∂(S.opinion (n + k) z)) =
      0 := by
    have h1 : (fun z => ∫ e, f e ∂(S.opinion (n + k) z)) =ᵐ[historyLaw S n k x] fun _ => m :=
      ae_iff_of_countable.2 hmean
    rw [featureVariance_eq MemLp.of_discrete, integral_congr_ae h1, integral_const, probReal_univ,
      one_smul]
    refine integral_eq_zero_of_ae (h1.mono fun z hz => ?_)
    simp only [hz, sub_self, norm_zero, Pi.zero_apply]
    norm_num
  have hvar : ∫ z, featureVariance (S.opinion (n + k) z) f ∂(historyLaw S n k x) =
      featureVariance q f := by
    rw [(mixture_featureVariance (opinion_comp_historyLaw S (k := k) x ha) (Φ := f)
      MemLp.of_discrete).2.2.2, hX, hSq, sub_zero]
  have hdich := S.terminal_dichotomy ha x hN (f := f) (by rwa [hSq])
    (fun z hz => by rw [hSq]; exact hmean z hz) (by rw [hvar]; exact hW)
  rw [hSq, hvar] at hdich
  have h4 : featureVariance q f / (a + (n + k : ℕ) + 1) = 4 * V₀ := by
    rw [hV₀]
    field_simp
  rcases hdich with h1 | h1 <;> linarith

end Compactness

end CovarianceLoss.GaussianInterval.HarmonicRule
