import CovarianceLoss.GaussianInterval.LocalTilt
import CovarianceLoss.GaussianInterval.WassersteinLine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Kernel.MeasurableIntegral
import Probability.Prefix










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def score (P : Measure E) (f : E → ℝ) (x : E) : ℝ :=
  (f x - ∫ y, f y ∂P) / √Var[f; P]

 
noncomputable def equalTailed (ν : Measure ℝ) (α : ℝ) : Set ℝ :=
  Icc (lawQuantile ν (α / 2)) (lawQuantile ν (1 - α / 2))




noncomputable def reportedWidth (ν : Measure ℝ) (v : ℝ) (n : ℕ) : ℝ :=
  n / (4 * v) * ∫ u in (0 : ℝ)..1, (lawQuantile ν ((1 + u) / 2) - lawQuantile ν ((1 - u) / 2)) ^ 2

section Score

variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}

theorem isBoundedScore_score (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P]) :
    IsBoundedScore P (score P f) (2 * B / √Var[f; P]) := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hσ
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have hmean : |∫ y, f y ∂P| ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := B)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
    simpa using h
  refine ⟨(hf.sub_const _).div_const _, fun x => ?_, ?_, ?_⟩
  · rw [score, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    linarith [abs_sub (f x) (∫ y, f y ∂P), hB x]
  · simp only [score]
    rw [integral_div, integral_sub hi (integrable_const _)]
    simp
  · simp only [score, div_pow, Real.sq_sqrt hσ.le]
    rw [integral_div, ← variance_eq_integral hf.aemeasurable, div_self hσ.ne']



theorem integral_localTilt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hσ : 0 < Var[f; P]) {n : ℕ}
    {h : ℝ} (hn : h ^ 2 * (2 * B / √Var[f; P]) ^ 2 ≤ n) :
    ∫ y, f y ∂(localTilt P (score P f) n h) = ∫ y, f y ∂P + h * √Var[f; P] * (√n)⁻¹ := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hσ
  have hg := isBoundedScore_score hf hB hσ
  have hc := local_scale_le hn
  have _ := hg.isProbabilityMeasure_localTilt hn
  have hi : Integrable (score P f) (localTilt P (score P f) n h) :=
    Integrable.of_bound hg.measurable.aestronglyMeasurable (2 * B / √Var[f; P])
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg.bound x)
  have he : ∀ y, f y = ∫ y, f y ∂P + √Var[f; P] * score P f y := fun y => by
    rw [score]
    field_simp
    ring
  calc ∫ y, f y ∂(localTilt P (score P f) n h)
      = ∫ y, (∫ y, f y ∂P + √Var[f; P] * score P f y) ∂(localTilt P (score P f) n h) :=
        integral_congr_ae (ae_of_all _ he)
    _ = ∫ y, f y ∂P + √Var[f; P] * (h * (√n)⁻¹) := by
        rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
          show ∫ y, score P f y ∂(localTilt P (score P f) n h) = h * (√n)⁻¹ from
            hg.integral_score hc]
        simp
    _ = _ := by ring

omit [IsProbabilityMeasure P] in
 
theorem scoreSum_score {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    scoreSum (score P f) n x = √n / √Var[f; P] * (empMean f n x - ∫ y, f y ∂P) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hs : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← div_eq_inv_mul, eq_div_iff hs0,
      Real.mul_self_sqrt hn0.le]
  simp only [scoreSum, score, empMean]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs]
  field_simp

end Score

section Rescaling

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {a : ℝ}

omit [IsProbabilityMeasure ν] in
theorem map_rescale (a c d : ℝ) :
    (ν.map fun y => a * (y - c)).map (fun y => a * (c - d) + y) =
      ν.map fun y => a * (y - d) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply]
  ring

theorem lawQuantile_rescale (ha : 0 < a) (c : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (ν.map fun y => a * (y - c)) p = a * (lawQuantile ν p - c) := by
  have he : (fun y : ℝ => a * (y - c)) = (fun z => a * z) ∘ fun y => -c + y := by
    funext y
    simp only [Function.comp_apply]
    ring
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), lawQuantile_map_const_mul _ ha hp,
    lawQuantile_map_const_add _ _ hp]
  ring

private theorem levels_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 ∧ (1 - u) / 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩

theorem lawMidpoint_rescale (ha : 0 < a) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawMidpoint (ν.map fun y => a * (y - c)) u = a * (lawMidpoint ν u - c) := by
  rw [lawMidpoint, lawMidpoint, lawQuantile_rescale ν ha c (levels_mem hu).1,
    lawQuantile_rescale ν ha c (levels_mem hu).2]
  ring

theorem lawHalfWidth_rescale (ha : 0 < a) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawHalfWidth (ν.map fun y => a * (y - c)) u = a * lawHalfWidth ν u := by
  rw [lawHalfWidth, lawHalfWidth, lawQuantile_rescale ν ha c (levels_mem hu).1,
    lawQuantile_rescale ν ha c (levels_mem hu).2]
  ring

theorem halfWidthSq_rescale (ha : 0 < a) (c : ℝ) :
    halfWidthSq (ν.map fun y => a * (y - c)) = ENNReal.ofReal (a ^ 2) * halfWidthSq ν := by
  rw [halfWidthSq, halfWidthSq, ← lintegral_const_mul _
    (((measurable_lawHalfWidth_right ν).pow_const 2).ennreal_ofReal)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [lawHalfWidth_rescale ν ha c hu, mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]



theorem mem_equalTailed_iff (ν : Measure ℝ) (t u : ℝ) :
    t ∈ equalTailed ν (1 - u) ↔ |lawMidpoint ν u - t| ≤ lawHalfWidth ν u := by
  have h1 := lawMidpoint_add_lawHalfWidth ν u
  have h2 := lawMidpoint_sub_lawHalfWidth ν u
  rw [equalTailed, mem_Icc, show 1 - (1 - u) / 2 = (1 + u) / 2 by ring, ← h1, ← h2, abs_le]
  constructor
  · rintro ⟨h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h3, h4⟩
    constructor <;> linarith

 
theorem halfWidthSq_rescale_eq_reportedWidth {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 0 < n) (c : ℝ)
    (h2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ∞) :
    halfWidthSq (ν.map fun y => √n / √v * (y - c)) = ENNReal.ofReal (reportedWidth ν v n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < √(n : ℝ) / √v := div_pos (Real.sqrt_pos.mpr hn0) (Real.sqrt_pos.mpr hv)
  have hfin : halfWidthSq ν ≠ ∞ := ((halfWidthSq_le_second_moment ν).trans_lt h2.lt_top).ne
  have hm : Measurable fun u => lawHalfWidth ν u ^ 2 :=
    (measurable_lawHalfWidth_right ν).pow_const 2
  have hi : IntegrableOn (fun u => lawHalfWidth ν u ^ 2) (Ioo (0 : ℝ) 1) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
    exact hfin.lt_top
  have hw : reportedWidth ν v n = (√(n : ℝ) / √v) ^ 2 * ∫ u in Ioo (0 : ℝ) 1,
      lawHalfWidth ν u ^ 2 := by
    have he : ∀ u, (lawQuantile ν ((1 + u) / 2) - lawQuantile ν ((1 - u) / 2)) ^ 2 =
        4 * lawHalfWidth ν u ^ 2 := fun u => by
      rw [lawHalfWidth]
      ring
    rw [reportedWidth, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [he]
    rw [integral_const_mul, div_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hv.le]
    field_simp
  rw [halfWidthSq_rescale ν ha, hw, ENNReal.ofReal_mul (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => sq_nonneg _), halfWidthSq]

 
theorem lintegral_sq_ne_top_of_rescale (ha : 0 < a) (c : ℝ)
    (h : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(ν.map fun y => a * (y - c)) ≠ ∞) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν ≠ ∞ := by
  rw [lintegral_map (by fun_prop) (by fun_prop)] at h
  have h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν ≤
      ∫⁻ y, (ENNReal.ofReal (2 * a⁻¹ ^ 2) * ENNReal.ofReal ((a * (y - c)) ^ 2) +
        ENNReal.ofReal (2 * c ^ 2)) ∂ν := by
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 2 * a⁻¹ ^ 2 * (a * (y - c)) ^ 2 = 2 * (y - c) ^ 2 := by
      field_simp
    rw [h3]
    nlinarith [sq_nonneg (y - c - c)]
  refine (h2.trans_lt ?_).ne
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop), lintegral_const,
    measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lt_top,
    ENNReal.ofReal_lt_top⟩

end Rescaling

section RandomLaws

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ]

 
theorem measurable_rescale (a : ℝ) {c : 𝒳 → ℝ} (hc : Measurable c) :
    Measurable fun x => ((κ x).map fun y => a * (y - c x)).toProbabilityMeasure := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  have hj : Measurable fun z : 𝒳 × ℝ => a * (z.2 - c z.1) :=
    (measurable_snd.sub (hc.comp measurable_fst)).const_mul a
  have he : (fun x => (κ x).map (fun y => a * (y - c x)) s) =
      fun x => κ x (Prod.mk x ⁻¹' ((fun z : 𝒳 × ℝ => a * (z.2 - c z.1)) ⁻¹' s)) := by
    funext x
    rw [Measure.map_apply (by fun_prop) hs]
    rfl
  rw [he]
  exact Kernel.measurable_kernel_prodMk_left (hj hs)

theorem measurable_kernel_mean : Measurable fun x => ∫ y, y ∂(κ x) :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (measurable_snd.stronglyMeasurable : StronglyMeasurable fun z : 𝒳 × ℝ => z.2)).measurable

end RandomLaws

 
theorem measurable_wassersteinTwo :
    Measurable fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
      wassersteinTwo (z.1 : Measure ℝ) (z.2 : Measure ℝ) := by
  have hj : Measurable fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) × ℝ =>
      ENNReal.ofReal ((lawQuantile (w.1.1 : Measure ℝ) w.2 -
        lawQuantile (w.1.2 : Measure ℝ) w.2) ^ 2) := by
    have h1 : Measurable fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) × ℝ =>
        lawQuantile (w.1.1 : Measure ℝ) w.2 :=
      Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawQuantile (x.1 : Measure ℝ) x.2)
        (f := fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) × ℝ => (w.1.1, w.2))
        measurable_lawQuantile ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) × ℝ =>
        lawQuantile (w.1.2 : Measure ℝ) w.2 :=
      Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawQuantile (x.1 : Measure ℝ) x.2)
        (f := fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) × ℝ => (w.1.2, w.2))
        measurable_lawQuantile ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ((h1.sub h2).pow_const 2).ennreal_ofReal
  simp only [wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile]
  exact (Measurable.lintegral_prod_right (ν := volume.restrict (Ioo (0 : ℝ) 1)) hj).pow_const _

section Sampling

 
def samplePrefix (n : ℕ) (ω : ℕ → E) : Fin n → E := Agreement.Probability.samplePrefix n ω

theorem measurable_samplePrefix (n : ℕ) : Measurable (samplePrefix (E := E) n) :=
  Agreement.Probability.measurable_samplePrefix n

 
theorem map_samplePrefix (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (samplePrefix n) =
      Measure.pi fun _ : Fin n => P :=
  Agreement.Probability.infinitePi_map_prefix P n

theorem measure_samplePrefix (P : Measure E) [IsProbabilityMeasure P] {n : ℕ} {A : Set (Fin n → E)}
    (hA : MeasurableSet A) :
    (Measure.infinitePi fun _ : ℕ => P) {ω | samplePrefix n ω ∈ A} =
      (Measure.pi fun _ : Fin n => P) A := by
  rw [← map_samplePrefix P n, Measure.map_apply (measurable_samplePrefix n) hA]
  rfl



def VanishesInProbability (P : Measure E) (X : ∀ n, (Fin n → E) → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n =>
    (Measure.infinitePi fun _ : ℕ => P) {ω | ε ≤ X n (samplePrefix n ω)}) atTop (𝓝 0)

theorem vanishesInProbability_of_ae_prefix {P : Measure E} [IsProbabilityMeasure P] {X : ∀ n, (Fin n → E) → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => X n (samplePrefix n ω)) atTop (𝓝 0)) : VanishesInProbability P X := by
  intro ε hε
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := Measure.infinitePi fun _ : ℕ => P) (A := ∅)
    (As := fun n => {ω : ℕ → E | ε ≤ X n (samplePrefix n ω)}) MeasurableSet.empty
    (fun n => measurableSet_le measurable_const ((hX n).comp (measurable_samplePrefix n))) (by
      filter_upwards [h] with ω hω
      filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn
      simp only [mem_empty_iff_false, iff_false, not_le]
      exact hn)
  rwa [measure_empty] at h1

theorem vanishesInProbability_iff {P : Measure E} [IsProbabilityMeasure P]
    {X : ∀ n, (Fin n → E) → ℝ≥0∞} (hX : ∀ n, Measurable (X n)) :
    VanishesInProbability P X ↔ ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {x | ε ≤ X n x}) atTop (𝓝 0) := by
  have he : ∀ (ε : ℝ≥0∞) (n : ℕ),
      (Measure.infinitePi fun _ : ℕ => P) {ω | ε ≤ X n (samplePrefix n ω)} =
        (Measure.pi fun _ : Fin n => P) {x | ε ≤ X n x} := fun ε n => by
    rw [← map_samplePrefix P n, Measure.map_apply (measurable_samplePrefix n)
      (measurableSet_le measurable_const (hX n))]
    rfl
  simp only [VanishesInProbability, he]

end Sampling

end CovarianceLoss.GaussianInterval
