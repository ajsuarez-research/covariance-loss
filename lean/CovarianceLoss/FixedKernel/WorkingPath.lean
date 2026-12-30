import CovarianceLoss.CellStreams.ContinuationSplit
import CovarianceLoss.ContinuationLimit.WithinCellConsistency
import CovarianceLoss.FixedKernel.Rows










namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.CellStreams CovarianceLoss.ContinuationLimit
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
noncomputable def opinionMean (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∫ z, f z ∂R.opinion n (samplePrefix n ω)

variable {R} {f g : E → ℝ} {B : ℝ}

theorem abs_opinionMean_le (hB : ∀ y, |f y| ≤ B) (n : ℕ) (ω : ℕ → E) :
    |opinionMean R f n ω| ≤ B :=
  abs_integral_le_of_abs_le hB

theorem stronglyMeasurable_opinionMean (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable[prefixFiltration E n] (opinionMean R f n) := by
  have h1 : StronglyMeasurable fun x : Fin n → E => ∫ z, f z ∂R.opinion n x :=
    hf.stronglyMeasurable.integral_kernel
  exact h1.comp_measurable (comap_measurable (samplePrefix n))

theorem measurable_opinionMean (hf : Measurable f) (n : ℕ) : Measurable (opinionMean R f n) :=
  ((stronglyMeasurable_opinionMean hf n).mono ((prefixFiltration E).le n)).measurable

 
theorem opinionMean_succ_sub (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ)
    (ω : ℕ → E) : opinionMean R f (n + 1) ω - opinionMean R f n ω =
      (∫ z, f z ∂R.smoothing n (samplePrefix n ω, ω n) - opinionMean R f n ω) / (a + n + 1) := by
  have h0 : a + n + 1 ≠ 0 := by positivity
  have h1 := integral_opinion_snoc R ha hf hB n (samplePrefix n ω) (ω n)
  rw [← samplePrefix_succ] at h1
  rw [eq_div_iff h0]
  unfold opinionMean
  linear_combination h1

variable [StandardBorelSpace E] [Nonempty E]

 
theorem condExp_next_working {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (R : HarmonicRule E a) (n : ℕ) {φ : (Fin n → E) × E → G} (hφ : StronglyMeasurable φ)
    (hi : Integrable (fun ω => φ (samplePrefix n ω, ω n)) R.workingLaw) :
    R.workingLaw[fun ω => φ (samplePrefix n ω, ω n) | prefixFiltration E n] =ᵐ[R.workingLaw]
      fun ω => ∫ z, φ (samplePrefix n ω, z) ∂R.opinion n (samplePrefix n ω) := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib (measurable_samplePrefix n)
    (measurable_pi_apply n).aemeasurable hφ hi
  have h2 := ae_of_ae_map (measurable_samplePrefix n).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix n).aemeasurable
      (measurable_pi_apply n).aemeasurable).mp (R.workingLaw_predicts n))
  refine h1.trans ?_
  filter_upwards [h2] with ω hω
  rw [hω]

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E] [PolishSpace E]
  [BorelSpace E] in
theorem joinedPath_elim0 (y : ℕ → E) : joinedPath (Fin.elim0 : Fin 0 → E) y = y := by
  funext i
  have h1 := joinedPath_tail (Fin.elim0 : Fin 0 → E) y i
  rwa [Nat.zero_add] at h1



theorem ae_working_limits (R : HarmonicRule E a) (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ y, |g y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw,
      Tendsto (fun n => opinionMean R g n ω) atTop (𝓝 (∫ z, g z ∂(R.occupation ω : Measure E))) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) atTop
        (𝓝 (∫ z, g z ∂(R.occupation ω : Measure E))) := by
  have hL : MemLp g 2 (R.opinion 0 Fin.elim0) := memLp_two_of_abs_le hg hB
  have hn (y : E) : ‖g y‖ ≤ B := hB y
  rw [workingLaw_eq_continuation]
  filter_upwards [R.occupation_feature ha 0 Fin.elim0 hg.stronglyMeasurable hL,
    R.ae_empirical_future ha 0 Fin.elim0 hg.stronglyMeasurable hn] with ω h1 h2
  dsimp only at h1
  rw [joinedPath_elim0] at h1
  refine ⟨h1.2.2.1.congr fun n => ?_, ?_⟩
  · rw [future_elim0]
    rfl
  · rw [h1.2.1] at h2
    exact h2

 
theorem condExp_occupation (R : HarmonicRule E a) (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ y, |g y| ≤ B) (n : ℕ) :
    R.workingLaw[fun ω => ∫ z, g z ∂(R.occupation ω : Measure E) | prefixFiltration E n]
      =ᵐ[R.workingLaw] opinionMean R g n := by
  have := probabilityMeasure_standardBorel (E := E)
  have hne : Nonempty (ProbabilityMeasure E) := ⟨R.startProbability⟩
  have hm : StronglyMeasurable fun m : ProbabilityMeasure E => ∫ z, g z ∂(evaluation E m) :=
    hg.stronglyMeasurable.integral_kernel
  have hb (m : ProbabilityMeasure E) : ‖∫ z, g z ∂(evaluation E m)‖ ≤ B :=
    abs_integral_le_of_abs_le hB
  have hi : Integrable (fun ω => ∫ z, g z ∂(evaluation E (R.occupation ω))) R.workingLaw :=
    Integrable.of_bound (hm.comp_measurable R.measurable_occupation).aestronglyMeasurable B
      (ae_of_all _ fun ω => hb _)
  have h1 := condExp_ae_eq_integral_condDistrib (measurable_samplePrefix n)
    R.measurable_occupation.aemeasurable hm hi
  have h2 := ae_of_ae_map (measurable_samplePrefix n).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix n).aemeasurable
      R.measurable_occupation.aemeasurable).mp (R.occupationPosterior_condDistrib n))
  refine h1.trans ?_
  filter_upwards [h2] with ω hω
  have h3 := HilbertCoupling.setIntegral_feature_mean (M := evaluation E)
    (μ := R.occupationPosterior n (samplePrefix n ω)) (Φ := g) (integrable_of_abs_le hg hB) Set.univ
  rw [Measure.restrict_univ, R.occupationPosterior_barycenter ha n (samplePrefix n ω)] at h3
  rw [hω]
  exact h3

 
noncomputable def terminalError (R : HarmonicRule E a) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  √(n : ℝ) * (∫ z, f z ∂(R.occupation ω : Measure E) - opinionMean R f n ω)

theorem measurable_integral_occupation (hf : Measurable f) :
    Measurable fun ω => ∫ z, f z ∂(R.occupation ω : Measure E) := by
  have hm : StronglyMeasurable fun m : ProbabilityMeasure E => ∫ z, f z ∂(evaluation E m) :=
    hf.stronglyMeasurable.integral_kernel
  exact (hm.comp_measurable R.measurable_occupation).measurable

theorem measurable_terminalError (hf : Measurable f) (n : ℕ) :
    Measurable (terminalError R f n) :=
  ((measurable_integral_occupation hf).sub (measurable_opinionMean hf n)).const_mul _

 
noncomputable def terminalErrorKernel (R : HarmonicRule E a) (f : E → ℝ) (n : ℕ) :
    Kernel (Fin n → E) ℝ :=
  (R.specifiedContinuation n).map (terminalError R f n)



theorem hasCondDistrib_terminalError (R : HarmonicRule E a) (hf : Measurable f) (n : ℕ) :
    HasCondDistrib (terminalError R f n) (samplePrefix n) (terminalErrorKernel R f n)
      R.workingLaw :=
  (R.specifiedContinuation_condDistrib n).comp_left (measurable_terminalError hf n)

theorem terminalErrorKernel_apply (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    terminalErrorKernel R f n x = (R.scaledFeatureLaw f n x : Measure ℝ) := by
  have hj : Measurable (joinedPath x) := (measurable_joinedPath n).comp measurable_prodMk_left
  have hL : MemLp f 2 (R.opinion n x) := memLp_two_of_abs_le hf hB
  rw [terminalErrorKernel, Kernel.map_apply _ (measurable_terminalError hf n),
    R.specifiedContinuation_apply, Measure.map_map (measurable_terminalError hf n) hj]
  change _ = (continuation (R.future n) x).map _
  refine Measure.map_congr ?_
  filter_upwards [R.occupation_feature ha n x hf.stronglyMeasurable hL] with y hy
  dsimp only at hy
  rw [Function.comp_apply, Function.comp_apply, terminalError, opinionMean, prefix_start, hy.2.1,
    smul_eq_mul]

variable {K : Kernel E E}

 
theorem UsesKernel.ae_comp_occupation (h : UsesKernel R K) (ha : 0 < a) :
    ∀ᵐ ω ∂R.workingLaw, K ∘ₘ (R.occupation ω : Measure E) = (R.occupation ω : Measure E) := by
  have := h.isMarkovKernel
  have he := measurableEmbedding_embeddingReal E
  have h1 : ∀ᵐ ω ∂R.workingLaw, ∀ r : ℚ,
      (K ∘ₘ (R.occupation ω : Measure E)) (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) =
        (R.occupation ω : Measure E) (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) := by
    refine ae_all_iff.2 fun r => ?_
    set s := embeddingReal E ⁻¹' Set.Iic (r : ℝ) with hs
    have hsm : MeasurableSet s := he.measurable measurableSet_Iic
    have hg : Measurable (s.indicator (1 : E → ℝ)) := measurable_one.indicator hsm
    have hb := abs_indicator_one_le s
    filter_upwards [ae_working_limits R ha hg hb,
      ae_working_limits R ha (measurable_cellMean (K := K) hg) (abs_cellMean_le hb)] with ω h2 h3
    have h4 (n : ℕ) : opinionMean R (cellMean K (s.indicator 1)) n ω =
        opinionMean R (s.indicator 1) n ω :=
      integral_cellMean (h.comp_opinion n _) hg hb
    have h5 := tendsto_nhds_unique (h3.1.congr h4) h2.1
    have h6 (x : E) : cellMean K (s.indicator 1) x = (K x).real s := integral_indicator_one hsm
    rw [integral_indicator_one hsm] at h5
    simp only [h6] at h5
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    rw [← h5, measureReal_def, Measure.bind_apply hsm K.aemeasurable,
      ← integral_toReal (K.measurable_coe hsm).aemeasurable
        (ae_of_all _ fun y => measure_lt_top _ _)]
    rfl
  filter_upwards [h1] with ω hω
  exact eq_of_forall_rat hω

end CovarianceLoss.FixedKernel
