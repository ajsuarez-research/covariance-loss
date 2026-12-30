import CovarianceLoss.HorizonNominal
import CovarianceLoss.HorizonNumbers
import CovarianceLoss.ModelClass.PersistentHorizon











namespace CovarianceLoss.ModelClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval.HarmonicRule CovarianceLoss.GaussianInterval.PersistentSmoother
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology

universe u

section Polya

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {f : E → ℝ} {B : ℝ}
  {P : Measure E} [IsProbabilityMeasure P]



theorem polyaRule_efficient (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P]) :
    ConvergesInProbability P (fun n x =>
        √n * (∫ y, f y ∂((polyaRule Q₀ ha).opinion n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P ((polyaRule Q₀ ha).futureLoss f) 0 ∧
      ConvergesInProbability P (fun n x => Var[f; (polyaRule Q₀ ha).opinion n x]) Var[f; P] := by
  have h0 (x : E) : cellMean Kernel.id f x = f x := by
    rw [cellMean, Kernel.id_apply, integral_dirac]
  have h1 := efficient_width_of_cellMean_ae ha (isCellKernel_id Q₀) hf hB hσ
    (ae_of_all P h0)
  have h2 : ∫ y, cellVariance Kernel.id f y ∂P = 0 := by
    simp [cellVariance, Kernel.id_apply]
  have h3 : ConvergesInProbability P (fun n x => Var[f; (polyaRule Q₀ ha).opinion n x])
      Var[f; P] := by
    have h4 := h1.2.2.2.1
    rwa [h2, add_zero] at h4
  have hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; (polyaRule Q₀ ha).opinion n x] - Var[f; P]) :=
    h3.mono (Eventually.of_forall fun n x => ENNReal.ofReal_le_ofReal (le_abs_self _))
  have h5 := (local_coverage_converse_ceiling (polyaRule Q₀ ha) ha hf hB hσ (D := Set.Ioo 0 1)
    subset_rfl subset_closure hceil).2
  exact (h5.out 2 4).1 h1.2.2.1




theorem polyaRule_early_stopping (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P])
    {r : ℝ} (hr : 1 < r) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop (𝓝 r)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed (horizonLaw (polyaRule Q₀ ha) f n (k n) (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (1 - r⁻¹))) := by
  obtain ⟨h1, h2, h3⟩ := polyaRule_efficient Q₀ ha hf hB hσ
  have h4 := (polyaRule Q₀ ha).tendsto_raw_horizon_coverage ha hf hB hσ hr hk h3 h2 h1 hα
  have h5 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h4
  have h6 : 0 < 1 - r⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr)
  have h7 := limitCoverage_pos hα h6
  rw [limitCoverage] at h7 ⊢
  rw [ENNReal.toReal_ofReal h7.le] at h5
  refine h5.congr fun n => ?_
  simp only [Function.comp_apply, measureReal_def, horizonLaw_apply _ hf]



theorem polyaRule_long_simulation (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P])
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed (horizonLaw (polyaRule Q₀ ha) f n (k n) (samplePrefix n ω)) α}) atTop
      (𝓝 (1 - α)) := by
  have hκ : ∀ n, IsMarkovKernel (horizonLaw (polyaRule Q₀ ha) f n (k n)) := fun n =>
    isMarkovKernel_horizonLaw _ hf n _
  have h1 := polyaRule_coverage_long_horizon Q₀ ha hf hB hσ hk 0 hα
  simp only [coverageProb, localTilt_zero] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  rw [ENNReal.toReal_ofReal (by linarith [hα.2])] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, measureReal_def,
    ← measure_samplePrefix P (measurableSet_mem_equalTailed _ _ _)]
  rfl

end Polya

section Opening

variable {E : Type u} [Fintype E] [DecidableEq E] [Nontrivial E] [MeasurableSpace E]
  [MeasurableSingletonClass E] {a : ℝ}

theorem limitCoverage_three_quarters (α : ℝ) :
    limitCoverage α (2 * (3 / 4) - 1) = limitCoverage α (1 - 2⁻¹) := by
  norm_num










theorem opening_example (ha : 0 < a) (q₀ p : openSimplex E) {f : E → ℝ} (hf : ∃ i j, f i ≠ f j)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c : ℝ := 3 / 4
    let R := (refresh (E := E) c (by norm_num) (by norm_num)).rule ha q₀
    let S := polyaRule (vecLaw (q₀ : EuclideanSpace ℝ E)) ha
    let P := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)
    let θ := ∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E))
    let L := limitCoverage α (1 - 2⁻¹)
    (∀ᵐ ω ∂P, Tendsto (fun n => (refresh (E := E) c (by norm_num) (by norm_num)).state ha q₀ n
      (samplePrefix n ω)) atTop (𝓝 p)) ∧
    Tendsto (fun n => P.real {ω | θ ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 L) ∧
    Tendsto (fun n => P.real {ω | θ ∈ equalTailed (horizonLaw S f n n (samplePrefix n ω)) α}) atTop
      (𝓝 L) ∧
    Tendsto (fun n => P.real {ω | θ ∈ equalTailed (horizonLaw S f n (k n) (samplePrefix n ω)) α})
      atTop (𝓝 (1 - α)) ∧
    Tendsto (fun n => P.real {ω | θ ∈ equalTailed (horizonLaw R f n (k n) (samplePrefix n ω)) α})
      atTop (𝓝 L) ∧
    L < 1 - α ∧ |limitCoverage (1 / 20) (1 - 2⁻¹) - 0.8342| < 0.00005 := by
  intro c R S P θ L
  obtain ⟨B, hB⟩ := exists_abs_le f
  have hfm : Measurable f := measurable_of_countable f
  have hσ := variance_vecLaw_pos p hf
  have hθ : θ = ∑ x, f x * (p : EuclideanSpace ℝ E) x := integral_vecLaw p f
  have hc : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  have h1 := refresh_coverage (E := E) (c := 3 / 4) (by norm_num) (by norm_num) ha hc q₀ p hf hα
  have h2 := (refresh_horizon_coverage (E := E) (c := 3 / 4) (by norm_num) (by norm_num) ha hc q₀ p
    hf hk hα).1
  rw [limitCoverage_three_quarters] at h1 h2
  refine ⟨ae_tendsto_refresh _ _ ha (by norm_num) q₀ p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hθ] using h1
  · refine polyaRule_early_stopping _ ha hfm hB hσ one_lt_two (k := fun n => n) ?_ hα
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    norm_num
  · exact polyaRule_long_simulation _ ha hfm hB hσ hk hα
  · simpa only [hθ] using h2
  · rw [limitCoverage_lt_iff hα (by norm_num)]
    norm_num
  · rw [← limitCoverage_three_quarters]
    exact refresh_coverage_three_quarters

end Opening

end CovarianceLoss.ModelClass
