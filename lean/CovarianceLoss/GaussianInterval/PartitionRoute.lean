import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.DirichletCLT
import CovarianceLoss.GaussianInterval.DirichletLimit














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal NNReal Topology

universe u v

 
theorem ae_sum_gammaNormalizedLaw {J : Type*} [Fintype J] {α : J → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hs : 0 < ∑ j, α j) : ∀ᵐ w ∂(gammaNormalizedLaw α), ∑ j, w j = 1 := by
  have h1 : MeasurableSet {w : J → ℝ | ∑ j, w j = 1} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [gammaNormalizedLaw, ae_map_iff measurable_gammaNormalized.aemeasurable h1]
  filter_upwards [ae_gammaTotal_pos hα hs] with x hx
  simp only [gammaNormalized]
  rw [← Finset.sum_div]
  exact div_self hx.ne'

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {J : Type v} [DecidableEq J] (Q₀ : Measure E)
  (c : E → J) {a : ℝ}

 
noncomputable def cellParameter (a : ℝ) {n : ℕ} (x : Fin n → E) (j : J) : ℝ :=
  a * Q₀.real (c ⁻¹' {j}) + cellCount c x j

theorem cellParameter_nonneg (ha : 0 ≤ a) {n : ℕ} (x : Fin n → E) (j : J) :
    0 ≤ cellParameter Q₀ c a x j := by
  rw [cellParameter]
  positivity

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsProbabilityMeasure Q₀]
  [hc : PositiveCells Q₀ c] (ha : 0 < a)

 
noncomputable abbrev partitionRule : HarmonicRule E a :=
  ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)

theorem cellParameter_eq {n : ℕ} (x : Fin n → E) (j : J) : cellParameter Q₀ c a x j =
    (a + n) * ((partitionRule Q₀ c ha).opinion n x).real (c ⁻¹' {j}) := by
  have (y : E) : Decidable (y ∈ c ⁻¹' {j}) := decEq (c y) j
  rw [(keeps_ofCellKernel ha _ partitionKernel_ae_cell).scaled_weight ha j x,
    initialWeight_ofCellKernel, cellParameter]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun i _ => Iff.rfl)

include ha in
theorem sum_cellParameter {n : ℕ} (x : Fin n → E) :
    ∑ j, cellParameter Q₀ c a x j = a + n := by
  simp only [cellParameter_eq Q₀ c ha x]
  exact sum_scaled_weight hc.measurable _ _

variable {f : E → ℝ} {B : ℝ}

 
noncomputable def centredMean (f : E → ℝ) {n : ℕ} (x : Fin n → E) (j : J) : ℝ :=
  ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) - ∫ y, f y ∂((partitionRule Q₀ c ha).opinion n x)

theorem sum_centredMean_mul (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ} (x : Fin n → E) :
    ∑ j, centredMean Q₀ c ha f x j * cellParameter Q₀ c a x j = 0 := by
  have h1 := integral_cellMean_opinion ha (isCellKernel_partitionKernel Q₀ c) hf hB n x
  have h2 : ∫ y, cellMean (partitionKernel Q₀ c) f y ∂((partitionRule Q₀ c ha).opinion n x) =
      ∑ j, ((partitionRule Q₀ c ha).opinion n x).real (c ⁻¹' {j}) *
        ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) :=
    integral_comp_cell _ hc.measurable fun j => ∫ y, f y ∂(Q₀[|c ⁻¹' {j}])
  have h3 : ∑ j, centredMean Q₀ c ha f x j * cellParameter Q₀ c a x j =
      (a + n) * ∑ j, ((partitionRule Q₀ c ha).opinion n x).real (c ⁻¹' {j}) *
        ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) -
          (∫ y, f y ∂((partitionRule Q₀ c ha).opinion n x)) * ∑ j, cellParameter Q₀ c a x j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [centredMean, cellParameter_eq Q₀ c ha x]
    ring
  rw [h3, ← h2, h1, sum_cellParameter Q₀ c ha]
  ring

theorem sum_sq_centredMean (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ} (x : Fin n → E) :
    ∑ j, centredMean Q₀ c ha f x j ^ 2 * (cellParameter Q₀ c a x j / (a + n)) =
      Var[cellMean (partitionKernel Q₀ c) f; (partitionRule Q₀ c ha).opinion n x] := by
  have hn : a + n ≠ 0 := by positivity
  have h1 := integral_cellMean_opinion ha (isCellKernel_partitionKernel Q₀ c) hf hB n x
  rw [variance_eq_integral (measurable_cellMean hf).aemeasurable, h1]
  refine Eq.trans ?_ (integral_comp_cell ((partitionRule Q₀ c ha).opinion n x) hc.measurable
    fun j => centredMean Q₀ c ha f x j ^ 2).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellParameter_eq Q₀ c ha x]
  field_simp

omit [DecidableEq J] in
theorem abs_centredMean_le (hB : ∀ x, |f x| ≤ B) {n : ℕ} (x : Fin n → E) (j : J) :
    |centredMean Q₀ c ha f x j| ≤ 2 * B := by
  have := cond_isProbabilityMeasure (hc.ne_zero j)
  have h (μ : Measure E) [IsProbabilityMeasure μ] : |∫ y, f y ∂μ| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (h _) (h _)

variable [StandardBorelSpace E] [Nonempty E]



theorem centredErrorLaw_partitionRule (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ}
    (x : Fin n → E) : centredErrorLaw ((partitionRule Q₀ c ha).terminalLaw f) n x =
      dirichletSumLaw √n (centredMean Q₀ c ha f x) (cellParameter Q₀ c a x) := by
  have hs : 0 < ∑ j, cellParameter Q₀ c a x j := by
    rw [sum_cellParameter Q₀ c ha]
    positivity
  have h1 : Measurable fun w : J → ℝ => ∑ j, w j * ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) := by fun_prop
  rw [centredErrorLaw, (partitionRule Q₀ c ha).integral_terminalLaw ha hf hB,
    terminalLaw_partitionKernel ha hf hB x, dirichletSumLaw, Measure.map_map (by fun_prop) h1]
  refine Measure.map_congr ?_
  filter_upwards [ae_sum_gammaNormalizedLaw (cellParameter_nonneg Q₀ c ha.le x) hs] with w hw
  have h2 : ∑ j, centredMean Q₀ c ha f x j * w j =
      ∑ j, w j * ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) -
        (∫ y, f y ∂((partitionRule Q₀ c ha).opinion n x)) * ∑ j, w j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [centredMean]
    ring
  rw [h2, hw, mul_one]
  rfl



theorem exists_wassersteinTwo_partitionRule_lt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (v : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E,
      |Var[cellMean (partitionKernel Q₀ c) f; (partitionRule Q₀ c ha).opinion n x] - v| < δ →
        wassersteinTwo (centredErrorLaw ((partitionRule Q₀ c ha).terminalLaw f) n x)
          (gaussianReal 0 v) < ε := by
  by_contra hcon
  push Not at hcon
  choose n hn x hx hW using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity) k
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hnr : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn'
  have hlim := tendsto_wassersteinTwo_dirichletSumLaw (v := v) (C := 2 * B)
    (α := fun k => cellParameter Q₀ c a (x k)) (b := fun k => centredMean Q₀ c ha f (x k))
    (ρ := fun k => √(n k)) (s := fun k => a + n k)
    (fun k => cellParameter_nonneg Q₀ c ha.le (x k)) (fun k => sum_cellParameter Q₀ c ha (x k))
    (fun k => by positivity) (tendsto_atTop_add_const_left _ _ hnr)
    (by
      refine ((tendsto_natCast_div_add_atTop a).comp hn').congr fun k => ?_
      rw [Function.comp_apply, Real.sq_sqrt (Nat.cast_nonneg _), add_comm])
    (fun k => abs_centredMean_le Q₀ c ha hB (x k))
    (fun k => sum_centredMean_mul Q₀ c ha hf hB (x k))
    (by
      simp only [sum_sq_centredMean Q₀ c ha hf hB]
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
        (fun k => (hx k).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  rw [← centredErrorLaw_partitionRule Q₀ c ha hf hB] at hk
  exact absurd hk (not_lt.2 (hW k))




theorem tendsto_localTilt_partitionRule (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {P : Measure E}
    [IsProbabilityMeasure P] (hσ : 0 < Var[f; P]) (h : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
      ε ≤ wassersteinTwo (centredErrorLaw ((partitionRule Q₀ c ha).terminalLaw f) n x)
        (gaussianReal 0 Var[cellMean (partitionKernel Q₀ c) f; P].toNNReal)}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_partitionRule_lt Q₀ c ha hf hB
    Var[cellMean (partitionKernel Q₀ c) f; P].toNNReal hε
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)] at hN
  have h1 := (converges_variance_cellMean (P := P) ha (isCellKernel_partitionKernel Q₀ c) hf
    hB).tendsto_localTilt (fun n => (partitionRule Q₀ c ha).measurable_variance_opinion
      (measurable_cellMean hf) (abs_cellMean_le hB) n) hf hB hσ h hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun x hx => ?_
  by_contra h2
  exact absurd (hN n hn x (not_le.1 h2)) (not_lt.2 hx)

end HarmonicRule

end CovarianceLoss.GaussianInterval
