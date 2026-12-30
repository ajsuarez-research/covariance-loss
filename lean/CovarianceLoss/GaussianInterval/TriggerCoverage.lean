import CovarianceLoss.GaussianInterval.MixtureQuantile













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

section Visits

variable {E : Type*} [MeasurableSpace E] {A : Set E} [DecidablePred (· ∈ A)] {P : Measure E}
  [IsProbabilityMeasure P]

 
theorem ae_hitCount_samplePrefix (hA : P A = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ n, hitCount A (samplePrefix n ω) = 0 := by
  have h1 (i : ℕ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ω i ∉ A :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hA)
  filter_upwards [ae_all_iff.2 h1] with ω hω n
  rw [hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => hω i

end Visits

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {f : E → ℝ} {B : ℝ}

section Loss

variable [StandardBorelSpace E] [Nonempty E]



theorem tendsto_futureLoss_of_variance (Q : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => x ^ 2) ν) {l : Filter (Σ n, Fin n → E)}
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) {v : ℝ}
    (hV : Tendsto (fun p : Σ n, Fin n → E => Var[f; Q.opinion p.1 p.2]) l (𝓝 v))
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (Q.terminalLaw f) p.1 p.2) ν) l (𝓝 0)) :
    Tendsto (fun p : Σ n, Fin n → E => Q.futureLoss f p.1 p.2) l
      (𝓝 (v - ∫ x, x ^ 2 ∂ν)) := by
  have hmk : ∀ n, IsMarkovKernel (Q.terminalLaw f n) := Q.isMarkovKernel_terminalLaw hf
  have hT := Q.terminalBounds ha hf hB
  have h4 := fourth_moment_le_of_terminalBounds hT
  have hν3 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν = ENNReal.ofReal (∫ x, x ^ 2 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ fun x => sq_nonneg x)).symm
  have hν4 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ∞ := by
    rw [hν3]
    exact ENNReal.ofReal_ne_top
  have h1 := tendsto_lintegral_sq_of_wassersteinTwo hW hν4
  have h2 := (ENNReal.tendsto_toReal hν4).comp h1
  rw [hν3, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg x)] at h2
  have h6 := (((tendsto_nat_div_add ha).comp hN).mul hV).sub h2
  rw [one_mul] at h6
  refine h6.congr fun p => ?_
  have h7 := (hT p.1 p.2).variance_identity
  have h8 := congrArg ENNReal.toReal (lintegral_sq_centredErrorLaw h4 p.1 p.2)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun y => sq_nonneg _), h7] at h8
  simp only [Function.comp_apply]
  rw [h8]
  ring

end Loss

variable [StandardBorelSpace E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  {P : Measure E} [IsProbabilityMeasure P]

 
theorem ae_tendsto_variance_polyaRule (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      Var[f; (polyaRule Q₀ ha).opinion n (samplePrefix n ω)]) atTop (𝓝 Var[f; P]) := by
  have hf2 : Measurable fun x => f x ^ 2 := hf.pow_const 2
  have hB2 (x : E) : |f x ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have hmean {φ : E → ℝ} {C : ℝ} (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) :
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
        ∫ y, φ y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) atTop (𝓝 (∫ y, φ y ∂P)) := by
    filter_upwards [ae_tendsto_empMean (P := P) hφ (integrable_of_abs_le hφ hC)] with ω hω
    have h1 : Tendsto (fun n : ℕ => ∫ y, φ y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) -
        empMean φ n (samplePrefix n ω)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_add_nat (a := a) (2 * a * C))
      have h2 := abs_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hφ hC n
        (samplePrefix n ω)
      rw [cellMean_id hφ] at h2
      exact h2
    simpa using h1.add hω
  have hvar (p : Measure E) [IsProbabilityMeasure p] :
      Var[f; p] = ∫ y, f y ^ 2 ∂p - (∫ y, f y ∂p) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    rfl
  filter_upwards [hmean hf hB, hmean hf2 hB2] with ω h1 h2
  have := fun n => (polyaRule Q₀ ha).markov_opinion n
  simp only [hvar]
  exact h2.sub (h1.pow 2)

variable {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {k : ℕ} (hk : 0 < k)
  (hPA : P A = 0) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)

include hk hPA hf hB

 
theorem ae_tendsto_displacement_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      √n * (∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA] with ω hω
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_mul_sqrt_div ha (2 * a * B))
  have h := abs_sqrt_mul_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hf hB n
    (samplePrefix n ω)
  rw [cellMean_id hf] at h
  rw [triggerRule_opinion_of_lt Q₀ ha hA ((hω n).trans_lt hk)]
  exact h

 
theorem ae_tendsto_variance_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      Var[f; (triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)]) atTop (𝓝 Var[f; P]) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_variance_polyaRule (P := P) Q₀ ha hf hB] with ω hω h
  refine h.congr fun n => ?_
  rw [triggerRule_opinion_of_lt Q₀ ha hA ((hω n).trans_lt hk)]

variable [Nonempty E] (hη : 0 < a * Q₀.real A)

include hη




theorem ae_tendsto_centredErrorLaw_triggerRule
    [∀ n, IsMarkovKernel ((triggerRule Q₀ ha hA k).terminalLaw f n)]
    [IsProbabilityMeasure (triggerLaw k (a * Q₀.real A) Var[f; P].toNNReal)] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => (centredErrorLaw
        ((triggerRule Q₀ ha hA k).terminalLaw f) n (samplePrefix n ω)).toProbabilityMeasure) atTop
      (𝓝 (triggerLaw k (a * Q₀.real A) Var[f; P].toNNReal).toProbabilityMeasure) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_variance_triggerRule Q₀ ha hA hk hPA hf hB] with ω hω h
  have h1 := tendsto_centredErrorLaw_triggerRule' Q₀ ha hA hf hB hη (i := 0)
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → E))
    (v := Var[f; P].toNNReal) (κ := k) (η := a * Q₀.real A) (by simp) (by simp)
    (tendsto_map'_iff.2 tendsto_id) hk (eventually_map.2 (Eventually.of_forall hω))
    (tendsto_map'_iff.2 (by rwa [Real.coe_toNNReal _ (variance_nonneg f P)]))
  exact tendsto_map'_iff.1 h1



theorem ae_tendsto_wassersteinTwo_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo (centredErrorLaw
        ((triggerRule Q₀ ha hA k).terminalLaw f) n (samplePrefix n ω))
      (triggerLaw k (a * Q₀.real A) Var[f; P].toNNReal)) atTop (𝓝 0) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_variance_triggerRule Q₀ ha hA hk hPA hf hB] with ω hω h
  have h1 := tendsto_wassersteinTwo_triggerRule Q₀ ha hA hf hB hη (i := 0)
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → E))
    (v := Var[f; P].toNNReal)
    (tendsto_map'_iff.2 tendsto_id) hk (eventually_map.2 (Eventually.of_forall hω))
    (tendsto_map'_iff.2 (by rwa [Real.coe_toNNReal _ (variance_nonneg f P)]))
  rw [Nat.cast_zero, sub_zero, add_zero] at h1
  exact tendsto_map'_iff.1 h1

 
theorem ae_tendsto_futureLoss_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      (triggerRule Q₀ ha hA k).futureLoss f n (samplePrefix n ω)) atTop
      (𝓝 (a * Q₀.real A / (k + a * Q₀.real A) * Var[f; P])) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := isProbabilityMeasure_triggerLaw hk0 hη Var[f; P].toNNReal
  have hint : Integrable (fun x : ℝ => x ^ 2)
      (triggerLaw k (a * Q₀.real A) Var[f; P].toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg x),
      lintegral_sq_triggerLaw hk0 hη]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_tendsto_wassersteinTwo_triggerRule Q₀ ha hA hk hPA hf hB hη,
    ae_tendsto_variance_triggerRule Q₀ ha hA hk hPA hf hB] with ω hW hV
  have h1 := tendsto_futureLoss_of_variance (triggerRule Q₀ ha hA k) ha hf hB hint
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → E))
    (tendsto_map'_iff.2 tendsto_id) (tendsto_map'_iff.2 hV) (tendsto_map'_iff.2 hW)
  have h2 : Var[f; P] - ∫ x, x ^ 2 ∂(triggerLaw k (a * Q₀.real A) Var[f; P].toNNReal) =
      a * Q₀.real A / (k + a * Q₀.real A) * Var[f; P] := by
    rw [integral_sq_triggerLaw hk0 hη, Real.coe_toNNReal _ (variance_nonneg f P)]
    have h3 : (k : ℝ) + a * Q₀.real A ≠ 0 := by positivity
    field_simp
    ring
  rw [h2] at h1
  exact tendsto_map'_iff.1 h1




theorem tendsto_coverage_triggerRule (hv : 0 < Var[f; P]) {α c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hc : (triggerLaw k (a * Q₀.real A) 1).real (Iic c) = 1 - α / 2) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed ((triggerRule Q₀ ha hA k).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (2 * stdCDF c - 1))) ∧ 2 * stdCDF c - 1 < 1 - α := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hv0 : Var[f; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hβ := isProbabilityMeasureBeta hk0 hη
  have := isProbabilityMeasure_triggerLaw hk0 hη Var[f; P].toNNReal
  have hmk := (triggerRule Q₀ ha hA k).isMarkovKernel_terminalLaw hf
  have hβ1 : ∀ᵐ u ∂(betaMeasure k (a * Q₀.real A)), 0 < u ∧ u < 1 :=
    Dirichlet.beta_open_interval _ _
  have hc0 := rootMixture_cutoff_pos hβ1 hα hc
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := lawQuantile_rootMixture hβ1 hα hc hv0
  refine ⟨?_, two_mul_stdCDF_cutoff_lt hβ1 hα hc⟩
  have hdisp : ConvergesInProbability P (fun (n : ℕ) (x : Fin n → E) =>
      √n * (∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n x) - empMean f n x)) 0 := by
    rw [convergesInProbability_iff]
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (ae_tendsto_displacement_triggerRule Q₀ ha hA hk hPA hf hB)
    exact ((((triggerRule Q₀ ha hA k).measurable_predictiveMean hf n).sub
      (measurable_empMean hf n)).const_mul _ |>.comp
        (measurable_samplePrefix n)).aestronglyMeasurable
  have h1 := (triggerRule Q₀ ha hA k).tendsto_coverage_of_ae_tendsto ha hf hB hv hdisp
    (ν := triggerLaw k (a * Q₀.real A) Var[f; P].toNNReal)
    (ae_tendsto_centredErrorLaw_triggerRule Q₀ ha hA hk hPA hf hB hη) hα hq2 hq4
  rw [triggerLaw, hq1, hq3, gaussianReal_Icc_sqrt_mul hv0 hc0.le] at h1
  exact h1

end HarmonicRule

end CovarianceLoss.GaussianInterval
