import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.GaussianInterval.WindowSampling











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open HarmonicRule (cellCount)
open scoped ENNReal NNReal Topology

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P]

 
theorem tendsto_integral_abs_mean_sub {f : E → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    Tendsto (fun n : ℕ => ∫ p, |∫ y, f y ∂(p.2.1 : Measure E) - ∫ y, f y ∂P|
      ∂(latentLaw Q₀ ha P n)) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  have hmean (m : Measure E) [IsProbabilityMeasure m] : |∫ y, f y ∂m| ≤ B :=
    abs_integral_le_of_abs_le hB
  have hm : Measurable fun m : ProbabilityMeasure E => |∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂P| :=
    continuous_abs.measurable.comp ((measurable_integral_random hf).sub_const _)
  have hb (m : ProbabilityMeasure E) : ‖|∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂P|‖ ≤ 2 * B := by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [hmean (m : Measure E), hmean P])
  have hq (n : ℕ) : Measurable fun ω : ℕ → E =>
      |∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P| :=
    continuous_abs.measurable.comp
      (((hf.stronglyMeasurable.integral_kernel (κ := (polyaRule Q₀ ha).opinion n)).measurable.comp
        (measurable_samplePrefix n)).sub_const _)
  have hqb (n : ℕ) (ω : ℕ → E) :
      ‖|∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P|‖ ≤ 2 * B := by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans
      (by linarith [hmean ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)), hmean P])
  have h1 : Tendsto (fun n : ℕ => 2 * B / √(a + n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1
        (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)))
  have h2 : Tendsto (fun n : ℕ => ∫ ω, |∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) -
      ∫ y, f y ∂P| ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
    have h3 : ∫ _ω : ℕ → E, (0 : ℝ) ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := integral_zero _ _
    rw [← h3]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * B)
      (fun n => (hq n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => hqb n ω) ?_
    filter_upwards [ae_tendsto_integral_polyaRule Q₀ ha (P := P) hf hB] with ω hω
    simpa using (hω.sub_const (∫ y, f y ∂P)).abs
  have h4 := h1.add h2
  rw [zero_add] at h4
  refine squeeze_zero (fun n => integral_nonneg fun p => abs_nonneg _) (fun n => ?_) h4
  have h5 : StronglyMeasurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      |∫ y, f y ∂(p.2.1 : Measure E) - ∫ y, f y ∂P| :=
    (hm.comp measurable_snd.fst).stronglyMeasurable
  rw [integral_latentLaw Q₀ ha P n h5 fun p => hb p.2.1]
  simp only [integral_const, probReal_univ, one_smul]
  have h6 (ω : ℕ → E) : ∫ m : ProbabilityMeasure E, |∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂P|
      ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) ≤
        2 * B / √(a + n + 1) +
          |∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P| := by
    set q := (polyaRule Q₀ ha).opinion n (samplePrefix n ω) with hqdef
    have hi : Integrable (fun m : ProbabilityMeasure E =>
        |∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂q|) (stickLaw (a + n) (by positivity) q) :=
      ((integrable_of_abs_le (measurable_integral_random hf) fun m =>
        abs_integral_le_of_abs_le hB).sub (integrable_const _)).abs
    refine (integral_mono_of_nonneg (ae_of_all _ fun m => abs_nonneg _)
      (hi.add (integrable_const (|∫ y, f y ∂q - ∫ y, f y ∂P|)))
        (ae_of_all _ fun m => abs_sub_le _ _ _)).trans ?_
    have h7 := integral_add hi (integrable_const (μ := stickLaw (a + n) (by positivity) q)
      (|∫ y, f y ∂q - ∫ y, f y ∂P|))
    rw [integral_const, probReal_univ, one_smul] at h7
    exact h7.le.trans (add_le_add (integral_abs_stick_sub_le _ _ hf hB) le_rfl)
  have h8 : Integrable (fun ω => |∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) -
      ∫ y, f y ∂P|) (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound (hq n).aestronglyMeasurable (2 * B) (ae_of_all _ fun ω => hqb n ω)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun m => abs_nonneg _)
    ((integrable_const (2 * B / √(a + n + 1))).add h8) (ae_of_all _ h6)).trans ?_
  have h9 := integral_add (integrable_const (μ := Measure.infinitePi fun _ : ℕ => P)
    (2 * B / √(a + n + 1))) h8
  rw [integral_const, probReal_univ, one_smul] at h9
  exact h9.le

variable {J : ℕ} {c : E → Fin (J + 1)}

 
theorem tendsto_measure_cellVector (hc : Measurable c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => latentLaw Q₀ ha P n
      {p | ε ≤ dist (cellVector c p.2.1) fun j => P.real (c ⁻¹' {j})}) atTop (𝓝 0) := by
  set g : Fin (J + 1) → E → ℝ := fun j => (c ⁻¹' {j}).indicator fun _ => 1 with hg
  have hgm (j : Fin (J + 1)) : Measurable (g j) :=
    measurable_const.indicator (hc (measurableSet_singleton j))
  have hgb (j : Fin (J + 1)) (y : E) : |g j y| ≤ 1 := by
    rw [hg]
    by_cases hy : y ∈ c ⁻¹' {j}
    · simp only [indicator_of_mem hy, abs_one, le_refl]
    · simp only [indicator_of_notMem hy, abs_zero, zero_le_one]
  have hgi (j : Fin (J + 1)) (m : Measure E) : ∫ y, g j y ∂m = m.real (c ⁻¹' {j}) := by
    rw [hg]
    simp only
    rw [integral_indicator_const _ (hc (measurableSet_singleton j)), smul_eq_mul, mul_one]
  have h1 : Tendsto (fun n : ℕ => ∑ j : Fin (J + 1), ENNReal.ofReal
      (ε⁻¹ * ∫ p, |∫ y, g j y ∂(p.2.1 : Measure E) - ∫ y, g j y ∂P| ∂(latentLaw Q₀ ha P n)))
        atTop (𝓝 0) := by
    have h2 (j : Fin (J + 1)) := ENNReal.tendsto_ofReal
      ((tendsto_integral_abs_mean_sub Q₀ ha (P := P) (hgm j) (hgb j)).const_mul ε⁻¹)
    simp only [mul_zero, ENNReal.ofReal_zero] at h2
    simpa using tendsto_finsetSum Finset.univ fun j _ => h2 j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => ?_
  have h3 : {p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) |
      ε ≤ dist (cellVector c p.2.1) fun j => P.real (c ⁻¹' {j})} ⊆
        ⋃ j : Fin (J + 1), {p | ε ≤ |∫ y, g j y ∂(p.2.1 : Measure E) - ∫ y, g j y ∂P|} := by
    intro p hp
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hcon
    refine absurd ((dist_pi_lt_iff hε).2 fun j => ?_) (not_lt.2 hp)
    have h4 := hcon j
    rw [hgi, hgi] at h4
    exact h4
  refine (measure_mono h3).trans ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  have h5 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      |∫ y, g j y ∂(p.2.1 : Measure E) - ∫ y, g j y ∂P| :=
    continuous_abs.measurable.comp
      (((measurable_integral_random (hgm j)).comp measurable_snd.fst).sub_const _)
  have h6 : Integrable (fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      |∫ y, g j y ∂(p.2.1 : Measure E) - ∫ y, g j y ∂P|) (latentLaw Q₀ ha P n) := by
    refine Integrable.of_bound h5.aestronglyMeasurable 2 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h7 (m : Measure E) [IsProbabilityMeasure m] : |∫ y, g j y ∂m| ≤ 1 :=
      abs_integral_le_of_abs_le (hgb j)
    exact (abs_sub _ _).trans (by linarith [h7 (p.2.1 : Measure E), h7 P])
  have h8 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => abs_nonneg _) h6 ε
  rw [← ENNReal.ofReal_toReal (measure_ne_top (latentLaw Q₀ ha P n) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
  exact h8




theorem tendsto_measure_multinomialCharFun (hc : Measurable c) (v : Fin (J + 1) → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => latentLaw Q₀ ha P n
      {p | ε ≤ ‖multinomialCharFun n (cellVector c p.2.1) v -
        (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) v)) : ℂ)‖}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, N, hN⟩ := exists_multinomialCharFun_near (fun j => P.real (c ⁻¹' {j})) v hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_cellVector Q₀ ha (P := P) hc hδ) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun p hp => ?_
  by_contra hcon
  exact absurd (hN n hn (cellVector c p.2.1) (cellVector_nonneg c p.2.1) (sum_cellVector hc p.2.1)
    (not_le.1 hcon)) (not_lt.2 hp)

end HarmonicRule

end CovarianceLoss.GaussianInterval
