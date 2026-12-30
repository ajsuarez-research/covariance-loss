import CovarianceLoss.ScalarHorizon
import CovarianceLoss.TruncationTransport
import CovarianceLoss.ContinuationLimit.ContrastLimit
import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.GaussianInterval.IntervalTransfer
import CovarianceLoss.GaussianInterval.PartitionKernel
import CovarianceLoss.GaussianInterval.PolyaExit

















namespace CovarianceLoss.ModelClass

open MeasureTheory ProbabilityTheory Set Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_pathMean_prod (hf : Measurable f) (n k : ℕ) :
    Measurable fun p : (Fin n → E) × (ℕ → E) => pathMean (R.future n) f p.1 k p.2 := by
  have h1 : Measurable fun p : (Fin n → E) × (ℕ → E) => withStart p.1 k p.2 :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (i : ℕ)).comp measurable_snd)
  exact (hf.stronglyMeasurable.integral_kernel (κ := R.future n k)).measurable.comp h1



noncomputable def horizonLaw (f : E → ℝ) (n k : ℕ) : Kernel (Fin n → E) ℝ :=
  (Kernel.id ×ₖ continuationKernel (R.future n)).map fun p => pathMean (R.future n) f p.1 k p.2

theorem horizonLaw_apply (hf : Measurable f) (n k : ℕ) (x : Fin n → E) :
    horizonLaw R f n k x =
      (continuation (R.future n) x).map (pathMean (R.future n) f x k) := by
  have hm := measurable_pathMean_prod R hf n k
  rw [horizonLaw, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    continuationKernel_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

theorem isMarkovKernel_horizonLaw (hf : Measurable f) (n k : ℕ) :
    IsMarkovKernel (horizonLaw R f n k) :=
  Kernel.IsMarkovKernel.map _ (measurable_pathMean_prod R hf n k)



theorem wassersteinTwo_horizonLaw_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (n k : ℕ) (x : Fin n → E) (c : ℝ) :
    wassersteinTwo ((horizonLaw R f n k x).map fun y => √n * (y - c))
        ((R.terminalLaw f n x).map fun y => √n * (y - c)) ≤
      ENNReal.ofReal (n / (a + n + k + 1) * B ^ 2) ^ (1 / 2 : ℝ) := by
  have he (ρ : Measure ℝ) : (ρ.map fun y => √n * (y - c)) =
      (ρ.map fun y => √n * (y - ∫ y, f y ∂(R.opinion n x))).map
        fun z => √n * (∫ y, f y ∂(R.opinion n x) - c) + z := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    simp only [Function.comp_apply]
    ring
  have h1 : ((R.terminalLaw f n x).map fun y => √n * (y - ∫ y, f y ∂(R.opinion n x))) =
      (R.scaledFeatureLaw f n x : Measure ℝ) := by
    rw [← ContinuationLimit.centredErrorLaw_terminalLaw R ha hf hB, centredErrorLaw,
      R.integral_terminalLaw ha hf hB]
  have h2 : ((horizonLaw R f n k x).map fun y => √n * (y - ∫ y, f y ∂(R.opinion n x))) =
      (R.scaledHorizonLaw f n x k : Measure ℝ) := by
    have hm : Measurable fun y => pathMean (R.future n) f x k y := by
      have h3 := (measurable_pathMean_prod R hf n k).comp (measurable_prodMk_left (x := x))
      simpa only [Function.comp_def] using h3
    have h4 := congrArg (fun ρ : ProbabilityMeasure ℝ => (ρ : Measure ℝ))
      (R.scaledHorizonLaw_real hf n x k)
    rw [horizonLaw_apply R hf]
    exact (Measure.map_map (g := fun y : ℝ => √n * (y - ∫ y, f y ∂(R.opinion n x)))
      (by fun_prop) hm).trans h4.symm
  rw [he, he (R.terminalLaw f n x), h1, h2, wassersteinTwo_map_const_add, wassersteinTwo_comm]
  exact ENNReal.rpow_le_rpow
    (R.finite_continuation_bound ha n x hf.stronglyMeasurable (fun y => hB y) k) (by norm_num)

 
theorem tendsto_truncation_bound {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) (B : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n / (a + n + k n + 1) * B ^ 2) ^ (1 / 2 : ℝ)) atTop
      (𝓝 0) := by
  have h1 := (tendsto_inv_atTop_zero.comp hk).mul_const (B ^ 2)
  rw [zero_mul] at h1
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (a + n + k n + 1) * B ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Function.comp_apply, inv_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  have h4 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h3
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h4

variable {P : Measure E}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem vanishesInProbability_of_tendsto {t : ℕ → ℝ≥0∞} (ht : Tendsto t atTop (𝓝 0)) :
    VanishesInProbability P fun n _ => t n := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually_lt_const hε] with n hn
  have h1 : {ω : ℕ → E | ε ≤ t n} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hn
  rw [h1, measure_empty]



theorem vanishes_horizonLaw (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {c : ∀ n, (Fin n → E) → ℝ}
    {γ : Measure ℝ} [IsProbabilityMeasure γ]
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo ((R.terminalLaw f n x).map fun y => √n * (y - c n x)) γ) :
    VanishesInProbability P fun n x =>
      wassersteinTwo ((horizonLaw R f n (k n) x).map fun y => √n * (y - c n x)) γ := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have : ∀ n, IsMarkovKernel (horizonLaw R f n (k n)) := fun n => isMarkovKernel_horizonLaw R hf n _
  refine (vanishesInProbability_of_tendsto (tendsto_truncation_bound ha hk B)).of_le_add hlim
    (Eventually.of_forall fun n x => ?_)
  exact (wassersteinTwo_triangle _ ((R.terminalLaw f n x).map fun y => √n * (y - c n x)) _).trans
    (add_le_add_left (wassersteinTwo_horizonLaw_le R ha hf hB n (k n) x (c n x)) _)

variable [IsProbabilityMeasure P]





theorem tendsto_coverage_long_horizon (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop)
    (hlim : VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal))
    (h : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P f (fun n => horizonLaw R f n (k n)) n h α) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  have : ∀ n, IsMarkovKernel (horizonLaw R f n (k n)) := fun n => isMarkovKernel_horizonLaw R hf n _
  exact tendsto_coverageProb (κ := fun n => horizonLaw R f n (k n)) hf hB hv
    (vanishes_horizonLaw R ha hf hB hk (c := fun n x => empMean f n x) hlim) (h := fun _ => h)
    (M := |h|) (fun _ => le_rfl) hα

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P] in
 
theorem tendsto_coverage_of_scaled {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]
    {c : ∀ n, (Fin n → E) → ℝ} {v : ℝ} (hv : 0 < v)
    (hW : VanishesInProbability P fun n x =>
      wassersteinTwo ((κ n x).map fun y => √n * (y - c n x)) (gaussianReal 0 v.toNNReal))
    {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ] {θ : ℝ}
    (hγ : ∀ s t : ℝ, Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | √n / √v * (θ - c n (samplePrefix n ω)) ∈ Icc s t}) atTop (𝓝 (γ (Icc s t))))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | θ ∈ equalTailed (κ n (samplePrefix n ω)) α}) atTop
      (𝓝 (γ (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  refine tendsto_coverage_of_limits (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun n ω => κ n (samplePrefix n ω)) (c := fun n ω => c n (samplePrefix n ω))
    (θ := fun _ _ => θ) (r := fun n => √n / √v) ?_ (fun δ hδ => ?_) hγ hα
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) hs
  · have h1 := hW (ENNReal.ofReal √v * δ) (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hs).ne' hδ.ne')
    refine h1.congr fun n => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [wassersteinTwo_rescale _ hv, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne'
      ENNReal.ofReal_ne_top]

omit [IsProbabilityMeasure P] in





theorem tendsto_coverage_long_horizon_of_limits (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {v : ℝ} (hv : 0 < v)
    (hW : VanishesInProbability P fun n x => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 v.toNNReal))
    {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ] {θ : ℝ}
    (hγ : ∀ s t : ℝ, Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | √n / √v * (θ - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))) ∈ Icc s t}) atTop
        (𝓝 (γ (Icc s t)))) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | θ ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (γ (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) ∧
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | θ ∈ equalTailed (horizonLaw R f n (k n) (samplePrefix n ω)) α}) atTop
      (𝓝 (γ (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have : ∀ n, IsMarkovKernel (horizonLaw R f n (k n)) := fun n => isMarkovKernel_horizonLaw R hf n _
  simp only [centredErrorLaw, R.integral_terminalLaw ha hf hB] at hW
  exact ⟨tendsto_coverage_of_scaled hv hW hγ hα,
    tendsto_coverage_of_scaled (κ := fun n => horizonLaw R f n (k n)) hv
      (vanishes_horizonLaw R ha hf hB hk hW) hγ hα⟩

end Rule

section Polya

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {f : E → ℝ} {B : ℝ}
  {P : Measure E} [IsProbabilityMeasure P]

include ha in
 
theorem vanishes_polyaRule (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) :
    VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw ((HarmonicRule.polyaRule Q₀ ha).terminalLaw f) f n x)
        (gaussianReal 0 Var[f; P].toNNReal) := by
  refine (HarmonicRule.efficient_width_of_cellMean_ae ha (isCellKernel_id Q₀) hf hB hv
    (ae_of_all _ fun x => ?_)).2.2.1
  rw [cellMean, Kernel.id_apply, integral_dirac]

include ha in


theorem polyaRule_coverage_long_horizon (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) (h : ℝ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P f
      (fun n => horizonLaw (HarmonicRule.polyaRule Q₀ ha) f n (k n)) n h α) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) :=
  tendsto_coverage_long_horizon _ ha hf hB hv hk (vanishes_polyaRule Q₀ ha hf hB hv) h hα

end Polya

end CovarianceLoss.ModelClass
