import CovarianceLoss.GaussianInterval.PooledStability
import CovarianceLoss.GaussianInterval.TransportGains




















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal RealInnerProductSpace

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (f : E → ℝ)

omit [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
 
theorem integral_affine_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (h : MemLp Y 2 μ) (h0 : ∫ ω, Y ω ∂μ = 0) (c d : ℝ) :
    ∫ ω, (c * Y ω + d) ^ 2 ∂μ = c ^ 2 * ∫ ω, ‖Y ω‖ ^ 2 ∂μ + d ^ 2 := by
  have h1 (ω : Ω) : (c * Y ω + d) ^ 2 = c ^ 2 * ‖Y ω‖ ^ 2 + (2 * c * d * Y ω + d ^ 2) := by
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have h2 : Integrable (fun ω => c ^ 2 * ‖Y ω‖ ^ 2) μ := h.norm.integrable_sq.const_mul _
  have h3 : Integrable (fun ω => 2 * c * d * Y ω) μ := (h.integrable one_le_two).const_mul _
  have h4 : Integrable (fun ω => 2 * c * d * Y ω + d ^ 2) μ := h3.add (integrable_const _)
  simp only [h1]
  rw [integral_add h2 h4, integral_add h3 (integrable_const _), integral_const_mul,
    integral_const_mul, h0, integral_const, probReal_univ, one_smul, mul_zero, zero_add]

section Stick

variable {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]

omit [Nonempty E] in
theorem memLp_stick_centered : MemLp (fun p : ProbabilityMeasure E =>
    ∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q) 2 (stickLaw s hs q) :=
  (mixture_featureVariance (mixture_of_rectangles hs (rectangles_of_beta hs (stickLaw_beta hs q)))
    (MemLp.of_discrete (f := f))).1.sub (memLp_const _)

omit [Nonempty E] in
theorem integral_stick_centered : ∫ p : ProbabilityMeasure E,
    (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q) ∂(stickLaw s hs q) = 0 := by
  have h1 := mixture_featureVariance (mixture_of_rectangles hs
    (rectangles_of_beta hs (stickLaw_beta hs q))) (MemLp.of_discrete (f := f))
  have h2 : Integrable (fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E))
      (stickLaw s hs q) := h1.1.integrable one_le_two
  have h3 : ∫ p : ProbabilityMeasure E, ∫ y, f y ∂(p : Measure E) ∂(stickLaw s hs q) =
      ∫ y, f y ∂q := h1.2.2.1
  rw [integral_sub h2 (integrable_const _), h3, integral_const, probReal_univ, one_smul, sub_self]

omit [Nonempty E] in
 
theorem integral_stick_affine (c d : ℝ) : ∫ p : ProbabilityMeasure E,
    (c * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q) + d) ∂(stickLaw s hs q) = d := by
  have h1 := (memLp_stick_centered f hs q).integrable one_le_two
  rw [integral_add (h1.const_mul c) (integrable_const _), integral_const_mul,
    integral_stick_centered, integral_const, probReal_univ, one_smul, mul_zero, zero_add]

omit [Nonempty E] in
 
theorem integral_stick_affine_sq (c d : ℝ) : ∫ p : ProbabilityMeasure E,
    (c * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q) + d) ^ 2 ∂(stickLaw s hs q) =
      c ^ 2 * (featureVariance q f / (s + 1)) + d ^ 2 := by
  have h1 := variance_of_beta hs (stickLaw_beta hs q) (StronglyMeasurable.of_discrete (f := f))
    (MemLp.of_discrete (f := f))
  rw [integral_affine_sq (memLp_stick_centered f hs q) (integral_stick_centered f hs q) c d]
  exact congrArg (fun t => c ^ 2 * t + d ^ 2) h1

end Stick

section Midpoint

variable (T : HarmonicRule E a) (ha : 0 < a) {n k : ℕ} (x : Fin n → E)

theorem memLp_pooledMidpointLaw : MemLp id 2 (pooledMidpointLaw T ha f n k x : Measure ℝ) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  exact MemLp.of_bound measurable_id.aestronglyMeasurable B
    (ae_norm_le_pooledMidpointLaw f ha T hB n k x)

 
theorem integral_pooledMidpointLaw_eq {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable g (pooledMidpointLaw T ha f n k x : Measure ℝ)) :
    ∫ u, g u ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) =
      ∫ z, ∫ p : ProbabilityMeasure E, g ((1 / 2 : ℝ) • (∫ y, f y ∂(T.opinion (n + k) z) +
          ∫ y, f y ∂(p : Measure E)))
        ∂(stickLaw (a + (n + k : ℕ)) (by positivity) (T.opinion (n + k) z))
          ∂(historyLaw T n k x) := by
  have hf : StronglyMeasurable f := .of_discrete
  have hk := isMarkovKernel_midpointKernel T ha (n + k) hf
  have h1 : (pooledMidpointLaw T ha f n k x : Measure ℝ) =
      midpointKernel T ha (n + k) f ∘ₘ historyLaw T n k x := rfl
  have hm : Measurable fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E) :=
    (hf.integral_kernel (κ := evaluation E)).measurable
  rw [h1, Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h2 : Measurable fun p : ProbabilityMeasure E =>
      (1 / 2 : ℝ) • (∫ y, f y ∂(T.opinion (n + k) z) + ∫ y, f y ∂(p : Measure E)) :=
    (hm.const_add _).const_smul (1 / 2 : ℝ)
  simp only [midpointKernel_apply T ha (n + k) hf, midpointLaw]
  exact integral_map h2.aemeasurable hg.aestronglyMeasurable

 
theorem integral_id_pooledMidpointLaw :
    ∫ u, u ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) = ∫ y, f y ∂(T.opinion n x) := by
  have h1 := T.integral_pooledMidpointLaw_eq f ha x (n := n) (k := k) measurable_id
    ((T.memLp_pooledMidpointLaw f ha x).integrable one_le_two)
  simp only [id_eq] at h1
  rw [h1, ← (mixture_featureVariance (opinion_comp_historyLaw T (k := k) x ha)
    (MemLp.of_discrete (f := f))).2.2.1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h2 := integral_stick_affine f (by positivity : (0 : ℝ) < a + (n + k : ℕ))
    (T.opinion (n + k) z) (1 / 2) (∫ y, f y ∂(T.opinion (n + k) z))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h2
  simp only [smul_eq_mul]
  ring

 
theorem integral_sq_pooledMidpointLaw (m : ℝ) :
    ∫ u, (u - m) ^ 2 ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) =
      (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
          (4 * (a + (n + k : ℕ) + 1)) +
        ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw T n k x) := by
  have h0 : Integrable (fun u => (u - m) ^ 2) (pooledMidpointLaw T ha f n k x : Measure ℝ) :=
    ((T.memLp_pooledMidpointLaw f ha x).sub (memLp_const m)).integrable_sq
  rw [T.integral_pooledMidpointLaw_eq f ha x (by fun_prop) h0, ← integral_div,
    ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h2 := integral_stick_affine_sq f (by positivity : (0 : ℝ) < a + (n + k : ℕ))
    (T.opinion (n + k) z) (1 / 2) (∫ y, f y ∂(T.opinion (n + k) z) - m)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (h2.trans ?_)
  · simp only [smul_eq_mul]
    ring
  · simp only [Real.norm_eq_abs, sq_abs]
    have h3 : (0 : ℝ) < a + (n + k : ℕ) + 1 := by positivity
    field_simp
    ring



theorem integral_sq_copying (hN : 0 < n + k) (m : ℝ) :
    ∫ v, (v - m) ^ 2 ∂(terminalFeatureLaw f (splice T (n + k) ha.le le_rfl zero_le_one) n x :
        Measure ℝ) =
      4 * ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) +
        ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw T n k x) := by
  have hf : StronglyMeasurable f := .of_discrete
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  set C := splice T (n + k) ha.le le_rfl zero_le_one with hC
  have hmem : C ∈ continuationRules T (n + k) :=
    splice_mem_continuationRules T (n + k) ha.le le_rfl zero_le_one
  have hg : Measurable fun v : ℝ => (v - m) ^ 2 := by fun_prop
  have hm : Measurable fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E) :=
    (hf.integral_kernel (κ := evaluation E)).measurable
  have hmap (N : ℕ) (z : Fin N → E) := (C.stronglyMeasurable_terminalFeature hf N z).measurable
  have h1 : ∫ v, (v - m) ^ 2 ∂(terminalFeatureLaw f C n x : Measure ℝ) =
      ∫ y, (C.terminalFeature f n x y - m) ^ 2 ∂(continuation (C.future n) x) :=
    integral_map (hmap n x).aemeasurable hg.aestronglyMeasurable
  have h2 : MemLp (C.terminalFeature f n x) 2 (continuation (C.future n) x) :=
    MemLp.of_bound (hmap n x).aestronglyMeasurable B (C.ae_norm_terminalFeature_le ha hf hB n x)
  rw [h1, C.integral_terminal_restart hf n k x hg.stronglyMeasurable
    (h2.sub (memLp_const m)).integrable_sq, historyLaw_congr T x hmem, ← integral_div,
    ← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h3 := splice_zero_terminal T (n + k) ha hN z hf MemLp.of_discrete
  rw [← hC] at h3
  have h4 : ∫ y, (C.terminalFeature f (n + k) z y - m) ^ 2 ∂(continuation (C.future (n + k)) z) =
      ∫ p : ProbabilityMeasure E, (∫ y, f y ∂(p : Measure E) - m) ^ 2
        ∂(stickLaw (a + (n + k : ℕ)) (by positivity) (T.opinion (n + k) z)) := by
    rw [← integral_map (hmap (n + k) z).aemeasurable (f := fun v : ℝ => (v - m) ^ 2)
      hg.aestronglyMeasurable, h3, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  have h5 := integral_stick_affine_sq f (by positivity : (0 : ℝ) < a + (n + k : ℕ))
    (T.opinion (n + k) z) 1 (∫ y, f y ∂(T.opinion (n + k) z) - m)
  refine h4.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (h5.trans ?_))
  · simp only
    ring
  · simp only [Real.norm_eq_abs, sq_abs]
    have h6 : (0 : ℝ) < a + (n + k : ℕ) + 1 := by positivity
    field_simp

include ha in
 
theorem pooledValue_eq :
    (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
        (4 * (a + (n + k : ℕ) + 1)) =
      featureVariance (T.opinion n x) f / (4 * (a + (n + k : ℕ) + 1)) -
        (∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂(T.opinion n x)‖ ^ 2
          ∂(historyLaw T n k x)) / (4 * (a + (n + k : ℕ) + 1)) := by
  have h1 := mixture_featureVariance (opinion_comp_historyLaw T (k := k) x ha)
    (MemLp.of_discrete (f := f))
  rw [h1.2.2.2, featureVariance_eq h1.1, h1.2.2.1, sub_div]

include ha in
 
theorem pow_displacement_le (m : ℝ) (r : ℕ) :
    ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ r ∂(historyLaw T n k x) ≤
      ∫ y, ‖T.terminalFeature f n x y - m‖ ^ r ∂(continuation (T.future n) x) := by
  have hf : StronglyMeasurable f := .of_discrete
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  have hc : Continuous fun u : ℝ => ‖u - m‖ ^ r := by fun_prop
  have hi (N : ℕ) (z : Fin N → E) : Integrable (fun y => ‖T.terminalFeature f N z y - m‖ ^ r)
      (continuation (T.future N) z) := by
    refine Integrable.of_bound (hc.stronglyMeasurable.comp_measurable
      (T.stronglyMeasurable_terminalFeature hf N z).measurable).aestronglyMeasurable
      ((B + ‖m‖) ^ r) ?_
    filter_upwards [T.ae_norm_terminalFeature_le ha hf hB N z] with y hy
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left hy _)) r
  rw [T.integral_terminal_restart hf n k x hc.stronglyMeasurable (hi n x)]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z => ?_
  have h1 : ConvexOn ℝ Set.univ fun u : ℝ => ‖u - m‖ ^ r :=
    ((convexOn_univ_norm.translate_left (-m)).congr fun u _ => by
      simp [sub_eq_add_neg]).pow (fun u _ => norm_nonneg _) r
  have h2 := h1.map_integral_le (μ := continuation (T.future (n + k)) z)
    (f := T.terminalFeature f (n + k) z) hc.continuousOn isClosed_univ
    (ae_of_all _ fun _ => trivial)
    ((TraceClass.memLp_terminalFeature T ha (n + k) z hf MemLp.of_discrete).integrable one_le_two)
    (hi (n + k) z)
  rwa [TraceClass.integral_terminalFeature T ha (n + k) z hf MemLp.of_discrete] at h2



theorem value_sub_le_transport_copying (hN : 0 < n + k) :
    ENNReal.ofReal ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
          (4 * (a + (n + k : ℕ) + 1)) -
        (∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂(T.opinion n x)‖ ^ 2
          ∂(historyLaw T n k x)) / 2) ≤
      quadraticTransportSq (pooledMidpointLaw T ha f n k x : Measure ℝ)
        (terminalFeatureLaw f (splice T (n + k) ha.le le_rfl zero_le_one) n x : Measure ℝ) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  set m := ∫ y, f y ∂(T.opinion n x) with hm
  set C := splice T (n + k) ha.le le_rfl zero_le_one with hC
  have hL : MemLp id 2 (terminalFeatureLaw f C n x : Measure ℝ) :=
    MemLp.of_bound measurable_id.aestronglyMeasurable B
      (ae_norm_le_terminalFeatureLaw f ha C hB n x)
  have hM := T.memLp_pooledMidpointLaw f ha (n := n) (k := k) x
  have h1 := quadraticTransportSq_dirac_add (pooledMidpointLaw T ha f n k x : Measure ℝ)
    (terminalFeatureLaw f C n x : Measure ℝ) m
  have h2 := lintegral_const_mul_sq_sub hM m zero_le_one
  simp only [one_mul] at h2
  rw [quadraticTransportSq_dirac, lintegral_const_mul_sq_sub hL m (by norm_num)] at h1
  simp only [CovarianceLoss.TransportRegion.edist_sq_eq_ofReal] at h1
  rw [h2, T.integral_sq_pooledMidpointLaw f ha x m, T.integral_sq_copying f ha x hN m] at h1
  set V := (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
    (4 * (a + (n + k : ℕ) + 1)) with hV
  set t := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw T n k x) with ht
  have hV0 : 0 ≤ V := by
    refine div_nonneg (integral_nonneg fun z => ?_) (by positivity)
    exact featureVariance_nonneg .of_discrete hB (T.opinion (n + k) z)
  have ht0 : 0 ≤ t := integral_nonneg fun z => by positivity
  have h3 : V - t / 2 = 1 / 2 * (4 * V + t) - (V + t) := by ring
  rw [h3, ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_left.2 (le_add_self.trans h1.ge)

end Midpoint

section Displacement



theorem exists_sq_displacement_le (ha : 0 < a) {n : ℕ} (k : ℕ) (x : Fin n → E) (q : Measure E)
    [IsProbabilityMeasure q] :
    ∃ C > 0, ∀ T : HarmonicRule E a, T.opinion n x = q → ∀ m : ℝ,
      ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw T n k x) ≤
        C * (∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ∂(historyLaw T n k x)) ^ 2 := by
  obtain ⟨p, hp0, hpt, hp⟩ := exists_pos_le_historyLaw ha x q k
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hpt
  refine ⟨p.toReal⁻¹, inv_pos.2 hr, fun T hT m => ?_⟩
  set D : (Fin (n + k) → E) → ℝ := fun z => ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ with hD
  have hD0 (z : Fin (n + k) → E) : 0 ≤ D z := norm_nonneg _
  set e := ∫ z, D z ∂(historyLaw T n k x) with he
  have h1 : ∀ᵐ z ∂(historyLaw T n k x), D z ≤ p.toReal⁻¹ * e := by
    refine ae_iff_of_countable.2 fun z hz => ?_
    have h2 : p.toReal ≤ (historyLaw T n k x).real {z} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hp T hT z hz)
    have h3 : (historyLaw T n k x).real {z} * D z ≤ e := by
      rw [he, integral_fintype Integrable.of_finite]
      exact Finset.single_le_sum (f := fun w => (historyLaw T n k x).real {w} • D w)
        (fun w _ => mul_nonneg measureReal_nonneg (hD0 w)) (Finset.mem_univ z)
    rw [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (hD0 z)).trans h3
  calc ∫ z, D z ^ 2 ∂(historyLaw T n k x) ≤
      ∫ z, p.toReal⁻¹ * e * D z ∂(historyLaw T n k x) :=
        integral_mono_ae Integrable.of_finite Integrable.of_finite (h1.mono fun z hz => by
          simp only [sq]
          exact mul_le_mul_of_nonneg_right hz (hD0 z))
    _ = p.toReal⁻¹ * e ^ 2 := by
      rw [integral_const_mul, ← he]
      ring

end Displacement

end CovarianceLoss.GaussianInterval.HarmonicRule
