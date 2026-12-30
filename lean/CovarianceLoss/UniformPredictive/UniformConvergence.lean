import CovarianceLoss.UniformPredictive.SupremumMoment















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.GeneralGains
open CovarianceLoss.StationaryPrediction CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

section Tails

variable {γ : ℕ → ℝ}

theorem summable_tailSum (hγ : Summable fun k => γ k ^ 2) (n : ℕ) :
    Summable fun k => γ (n + k) ^ 2 :=
  hγ.comp_injective (add_right_injective n)

theorem sum_le_tailSum (hγ : Summable fun k => γ k ^ 2) (n k : ℕ) :
    ∑ j ∈ range k, γ (n + j) ^ 2 ≤ ∑' j, γ (n + j) ^ 2 :=
  (summable_tailSum hγ n).sum_le_tsum _ fun _ _ => sq_nonneg _

theorem tendsto_tailSum (γ : ℕ → ℝ) : Tendsto (fun n => ∑' j, γ (n + j) ^ 2) atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add fun k => γ k ^ 2
  simpa only [add_comm] using h

end Tails

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {Q : ∀ n, Kernel (Fin n → E) E} {K : ∀ n, Kernel ((Fin n → E) × E) E} {M : Kernel (ℕ → E) E}
  {γ : ℕ → ℝ} [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] [IsMarkovKernel M]
  {f : E → ℝ}

 
noncomputable def predictiveDist (Q : ∀ n, Kernel (Fin n → E) E) (M : Kernel (ℕ → E) E)
    (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ := thresholdDist f (M ω) (Q n (samplePrefix n ω))

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_predictiveDist (hf : Measurable f) (n : ℕ) :
    Measurable (predictiveDist Q M f n) :=
  measurable_thresholdDist hf M ((Q n).comap (samplePrefix n) (measurable_samplePrefix n))

omit [StandardBorelSpace E] [Nonempty E] in
theorem predictiveDist_nonneg (n : ℕ) (ω : ℕ → E) : 0 ≤ predictiveDist Q M f n ω :=
  thresholdDist_nonneg f _ _

omit [StandardBorelSpace E] [Nonempty E] in
theorem integrable_predictiveDist (hf : Measurable f) (n : ℕ) :
    Integrable (predictiveDist Q M f n) P :=
  .of_bound (measurable_predictiveDist hf n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (predictiveDist_nonneg n ω)]
    exact thresholdDist_le_one f _ _)

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem ae_predictiveDist_le (hM : IsDirectingMeasure P Q M) (hf : Measurable f) {m n : ℕ}
    (hmn : m ≤ n) : ∀ᵐ ω ∂P, predictiveDist Q M f n ω ≤
      (P[predictiveDist Q M f m | prefixFiltration E n]) ω + predictiveDist Q M f m ω := by
  have hle := (prefixFiltration E).le n
  have hr : ∀ᵐ ω ∂P, ∀ q : ℚ, |(Q n (samplePrefix n ω)).real {y | f y ≤ q} -
      (Q m (samplePrefix m ω)).real {y | f y ≤ q}| ≤
        (P[predictiveDist Q M f m | prefixFiltration E n]) ω := by
    refine ae_all_iff.2 fun q => ?_
    have hB : MeasurableSet {y | f y ≤ (q : ℝ)} := measurableSet_le hf measurable_const
    have hi1 : Integrable (fun ω => (M ω).real {y | f y ≤ (q : ℝ)}) P := integrable_kernel_real hB
    have hi2 : Integrable (fun ω => (Q m (samplePrefix m ω)).real {y | f y ≤ (q : ℝ)}) P :=
      integrable_kernel_real (α := (Q m).comap (samplePrefix m) (measurable_samplePrefix m)) hB
    have hs : StronglyMeasurable[prefixFiltration E n]
        fun ω => (Q m (samplePrefix m ω)).real {y | f y ≤ (q : ℝ)} := by
      have h1 : StronglyMeasurable[prefixFiltration E m]
          fun ω => (Q m (samplePrefix m ω)).real {y | f y ≤ (q : ℝ)} :=
        (((Q m).measurable_coe hB).ennreal_toReal.comp (comap_measurable _)).stronglyMeasurable
      exact h1.mono ((prefixFiltration E).mono hmn)
    have h2 := condExp_sub (m := prefixFiltration E n) hi1 hi2 (μ := P)
    rw [condExp_of_stronglyMeasurable hle hs hi2] at h2
    have h3 := condExp_mono (m := prefixFiltration E n) (μ := P) (hi1.sub hi2)
      (integrable_predictiveDist (M := M) (Q := Q) hf m) (ae_of_all _ fun ω =>
        (le_abs_self _).trans (le_thresholdDist f (M ω) (Q m (samplePrefix m ω)) q))
    have h4 := condExp_mono (m := prefixFiltration E n) (μ := P)
      (integrable_predictiveDist (M := M) (Q := Q) hf m).neg (hi1.sub hi2) (ae_of_all _ fun ω =>
        neg_le.1 ((neg_le_abs _).trans (le_thresholdDist f (M ω) (Q m (samplePrefix m ω)) q)))
    have h5 := condExp_neg (m := prefixFiltration E n) (μ := P) (predictiveDist Q M f m)
    filter_upwards [hM.condExp n hB, h2, h3, h4, h5] with ω e1 e2 e3 e4 e5
    rw [e2, Pi.sub_apply, ← e1] at e3 e4
    rw [e5, Pi.neg_apply] at e4
    exact abs_le.2 ⟨e4, e3⟩
  filter_upwards [hr] with ω hω
  refine thresholdDist_le_of_rat hf _ _ fun q => ?_
  have h1 := le_thresholdDist f (M ω) (Q m (samplePrefix m ω)) q
  have h2 := hω q
  rw [abs_sub_comm] at h2
  refine (abs_sub_le _ ((Q m (samplePrefix m ω)).real {y | f y ≤ (q : ℝ)}) _).trans ?_
  rw [add_comm]
  exact add_le_add h2 h1

 
theorem tendstoInMeasure_predictiveDist (h : GainRecursion P Q K γ)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hγ : Summable fun k => γ k ^ 2) :
    TendstoInMeasure P (predictiveDist Q M f) atTop fun _ => 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun n => ∑' j, γ (n + j) ^ 2 + 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr0 (n : ℕ) : 0 < r n := by
    rw [hr]
    exact add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
  have hrs (n k : ℕ) : ∑ j ∈ range k, γ (n + j) ^ 2 ≤ r n := by
    rw [hr]
    exact (sum_le_tailSum hγ n k).trans (le_add_of_nonneg_right (by positivity))
  have hr1 : Tendsto r atTop (𝓝 0) := by
    have h1 := (tendsto_tailSum γ).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h1
    rw [hr]
    exact h1
  refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
  have h2 : Tendsto (fun n => ENNReal.ofReal (2 * 10 ^ 12 * r n ^ 2) / ENNReal.ofReal (ε ^ 4)) atTop
      (𝓝 0) := by
    have h3 := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal ((hr1.pow 2).const_mul
      (2 * 10 ^ 12))) (Or.inr (ENNReal.ofReal_pos.2 (by positivity : 0 < ε ^ 4)).ne')
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  have h4 : {ω | ε ≤ ‖predictiveDist Q M f n ω - 0‖} ⊆
      {ω | ENNReal.ofReal (ε ^ 4) ≤ ENNReal.ofReal (predictiveDist Q M f n ω ^ 4)} := by
    intro ω hω
    have hω' : ε ≤ ‖predictiveDist Q M f n ω - 0‖ := hω
    rw [sub_zero, Real.norm_of_nonneg (predictiveDist_nonneg n ω)] at hω'
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω' 4)
  refine (measure_mono h4).trans ((meas_ge_le_lintegral_div
    ((measurable_predictiveDist hf n).pow_const 4).ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  exact ENNReal.div_le_div_right
    (lintegral_thresholdDist_pow_four_le h hM hf (hr0 n) (hrs n)) _



theorem ae_tendsto_predictiveDist (h : GainRecursion P Q K γ) (hM : IsDirectingMeasure P Q M)
    (hf : Measurable f) (hγ : Summable fun k => γ k ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n => predictiveDist Q M f n ω) atTop (𝓝 0) := by
  obtain ⟨ns, -, h1⟩ := (tendstoInMeasure_predictiveDist h hM hf hγ).exists_seq_tendsto_ae
  have h0 : ⨆ n, prefixFiltration E n = (inferInstance : MeasurableSpace (ℕ → E)) :=
    Agreement.Probability.iSup_prefixFiltration E
  have h2 (m : ℕ) : P[predictiveDist Q M f m | ⨆ n, prefixFiltration E n] =
      predictiveDist Q M f m := by
    rw [h0]
    exact condExp_of_stronglyMeasurable le_rfl
      (measurable_predictiveDist hf m).stronglyMeasurable (integrable_predictiveDist hf m)
  have h3 : ∀ᵐ ω ∂P, ∀ m n, m ≤ n → predictiveDist Q M f n ω ≤
      (P[predictiveDist Q M f m | prefixFiltration E n]) ω + predictiveDist Q M f m ω :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => by
      by_cases hmn : m ≤ n
      · exact (ae_predictiveDist_le hM hf hmn).mono fun ω hω _ => hω
      · exact ae_of_all _ fun ω h => absurd h hmn
  have h4 : ∀ᵐ ω ∂P, ∀ m, Tendsto
      (fun n => (P[predictiveDist Q M f m | prefixFiltration E n]) ω) atTop
        (𝓝 (predictiveDist Q M f m ω)) := by
    refine ae_all_iff.2 fun m => ?_
    have h5 := tendsto_ae_condExp (μ := P) (ℱ := prefixFiltration E) (predictiveDist Q M f m)
    rwa [h2 m] at h5
  filter_upwards [h1, h3, h4] with ω e1 e3 e4
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (e1.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  have h6 := (e4 (ns i)).eventually (gt_mem_nhds
    (by linarith : predictiveDist Q M f (ns i) ω < 2 * (ε / 3)))
  filter_upwards [h6, eventually_ge_atTop (ns i)] with n h7 h8
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (predictiveDist_nonneg n ω)]
  have h9 := e3 _ n h8
  linarith

end CovarianceLoss.UniformPredictive
