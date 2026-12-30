import CovarianceLoss.GaussianInterval.HighLevelConverse
import CovarianceLoss.NormalCompletion.Distance
import CovarianceLoss.NormalCompletion.PathRow











namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {g : E → ℝ} {B : ℝ}

 
theorem mem_completable_of_tendsto_history (ha : 0 < a) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ j, Fin (n j) → E)
    (hceil : Tendsto (fun j => max (Var[g; R.opinion (n j) (x j)] - 1) 0) atTop (𝓝 0))
    {μs : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ j, (μs j : Measure ℝ) = centredErrorLaw (R.terminalLaw g) (n j) (x j))
    (hν : Tendsto μs atTop (𝓝 ν)) : ν ∈ completable := by
  have hp (j : ℕ) := (R.harmonicSteps (n j)).harmonicPath (by positivity) hg hB (x j)
  simp_rw [R.future_zero] at hp
  refine mem_completable_of_tendsto_path hp (fun j => by positivity)
    (fun j => (R.harmonicSteps (n j)).ae_tendsto_pathTerminal (by positivity) hg hB (x j))
    (fun j => measurable_pathTerminal_right _ hg (x j)) (fun j => by linarith) hn ?_
    (hν.congr fun j => Subtype.ext ?_)
  · refine hceil.congr fun j => ?_
    rw [variance_eq_sub (memLp_two_of_abs_le hg hB)]
    rfl
  · change (μs j : Measure ℝ) = _
    rw [hμs, centredErrorLaw, R.integral_terminalLaw ha hg hB, R.terminalLaw_apply hg,
      Measure.map_map (by fun_prop) (measurable_pathTerminal_right _ hg (x j))]
    rfl

 
theorem exists_mem_ball (ha : 0 < a) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (n : ℕ)
    (x : Fin n → E) : ∃ ν : fourthMomentBall (64 * B ^ 4).toNNReal,
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) = centredErrorLaw (R.terminalLaw g) n x := by
  have : IsMarkovKernel (R.terminalLaw g n) := R.isMarkovKernel_terminalLaw hg n
  refine ⟨⟨((R.terminalLaw g n x).map fun y =>
    √n * (y - ∫ z, z ∂(R.terminalLaw g n x))).toProbabilityMeasure, ?_⟩, rfl⟩
  change ∫⁻ y, ENNReal.ofReal (y ^ 4)
    ∂((R.terminalLaw g n x).map fun y => √n * (y - ∫ z, z ∂(R.terminalLaw g n x))) ≤ _
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  exact fourth_moment_le_of_terminalBounds (R.terminalBounds ha hg hB) n x



theorem tendsto_completableDist_history (ha : 0 < a) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ j, Fin (n j) → E)
    (hceil : Tendsto (fun j => max (Var[g; R.opinion (n j) (x j)] - 1) 0) atTop (𝓝 0)) :
    Tendsto (fun j => completableDist (centredErrorLaw (R.terminalLaw g) (n j) (x j))) atTop
      (𝓝 0) := by
  choose μs hμs using fun j => exists_mem_ball R ha hg hB (n j) (x j)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν, -, φ, hφ, hν⟩ := isCompact_univ.tendsto_subseq (x := fun k => μs (ns k))
    fun _ => mem_univ _
  refine ⟨φ, ?_⟩
  have hsub : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hmem : (ν : ProbabilityMeasure ℝ) ∈ completable :=
    mem_completable_of_tendsto_history R ha hg hB (hn.comp hsub) (fun k => x (ns (φ k)))
      (hceil.comp hsub) (μs := fun k => (μs (ns (φ k)) : ProbabilityMeasure ℝ))
      (fun k => hμs _) ((continuous_subtypeVal.tendsto ν).comp hν)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_wassersteinTwo hν)
    (fun _ => zero_le) fun k => ?_
  simp only [← hμs]
  exact completableDist_le hmem _



theorem exists_completableDist_lt (ha : 0 < a) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x : Fin n → E,
      Var[g; R.opinion n x] - 1 < δ →
        completableDist (centredErrorLaw (R.terminalLaw g) n x) < ε := by
  by_contra hcon
  push Not at hcon
  have h1 (k : ℕ) : ∃ n, k ≤ n ∧ ∃ x : Fin n → E, Var[g; R.opinion n x] - 1 < 1 / ((k : ℝ) + 1) ∧
      ε ≤ completableDist (centredErrorLaw (R.terminalLaw g) n x) := by
    obtain ⟨n, hn, x, hx⟩ := (frequently_atTop.1 (hcon (1 / ((k : ℝ) + 1)) (by positivity))) k
    exact ⟨n, hn, x, hx⟩
  choose n hn x hx1 hx2 using h1
  have h2 := tendsto_completableDist_history R ha hg hB (tendsto_atTop_mono hn tendsto_id) x
    (squeeze_zero (fun k => le_max_right _ _)
      (fun k => max_le (hx1 k).le (by positivity)) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact absurd hk (not_lt.2 (hx2 k))



theorem vanishes_completableDist {P : Measure E} (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ x, |g x| ≤ B)
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (Var[g; R.opinion n x] - 1)) :
    VanishesInProbability P fun n x => completableDist (centredErrorLaw (R.terminalLaw g) n x) := by
  refine hceil.of_small fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := exists_completableDist_lt R ha hg hB (ENNReal.ofReal_pos.2 hε)
  exact ⟨δ, hδ, h1.mono fun n hn x hx => hn x ((ENNReal.ofReal_lt_ofReal_iff hδ).1 hx)⟩

end CovarianceLoss.NormalCompletion
