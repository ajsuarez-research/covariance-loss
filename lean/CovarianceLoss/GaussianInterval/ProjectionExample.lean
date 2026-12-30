import CovarianceLoss.GaussianInterval.PartitionKernel












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Deterministic

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {Q₀ : Measure E} {π : E → E}

 
theorem isCellKernel_deterministic (hπ : Measurable π) (hi : ∀ x, π (π x) = π x)
    (h : Q₀.map π = Q₀) : IsCellKernel Q₀ (Kernel.deterministic π hπ) where
  invariant := by rw [Measure.deterministic_comp_eq_map, h]
  carried x := by
    rw [Kernel.deterministic_apply, ae_dirac_eq]
    exact (by rw [Kernel.deterministic_apply, Kernel.deterministic_apply, hi] :
      Kernel.deterministic π hπ (π x) = Kernel.deterministic π hπ x)

 
theorem cellMean_deterministic (hπ : Measurable π) (f : E → ℝ) (x : E) :
    cellMean (Kernel.deterministic π hπ) f x = f (π x) := by
  rw [cellMean, Kernel.deterministic_apply, integral_dirac]

 
theorem cellVariance_deterministic (hπ : Measurable π) {f : E → ℝ} (hf : Measurable f) (x : E) :
    cellVariance (Kernel.deterministic π hπ) f x = 0 := by
  have h1 := cellMean_deterministic hπ f x
  rw [cellMean] at h1
  rw [cellVariance, variance_eq_integral hf.aemeasurable, h1, Kernel.deterministic_apply,
    integral_dirac, sub_self, zero_pow two_ne_zero]

end Deterministic



abbrev ProjState : Type := Fin 3 × Bool

namespace ProjState

 
def value (x : ProjState) : ℝ := (x.1 : ℕ) - 1

 
def proj (x : ProjState) : ProjState :=
  if x.1 = 1 then (if x.2 then 2 else 0, x.2) else x

 
def core : Finset ProjState := {(0, true), (0, false), (2, true), (2, false)}

theorem mem_core_iff (x : ProjState) : x ∈ core ↔ x.1 ≠ 1 := by
  revert x
  decide

theorem proj_mem (x : ProjState) : proj x ∈ core := by
  revert x
  decide

theorem proj_of_mem {x : ProjState} (hx : x ∈ core) : proj x = x := by
  revert x
  decide

theorem proj_proj (x : ProjState) : proj (proj x) = proj x := proj_of_mem (proj_mem x)

theorem measurable_proj : Measurable proj := measurable_of_countable _

theorem measurable_value : Measurable value := measurable_of_countable _

theorem abs_value_le (x : ProjState) : |value x| ≤ 1 := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> norm_num [value]

 
noncomputable def base : Measure ProjState := uniformOn (core : Set ProjState)

instance : IsProbabilityMeasure base :=
  isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨(0, true), by decide⟩

theorem ae_mem_core : ∀ᵐ y ∂base, y ∈ core :=
  ae_cond_mem (Finset.measurableSet core)

theorem map_proj_base : base.map proj = base := by
  have h1 : proj =ᵐ[base] id := by
    filter_upwards [ae_mem_core] with y hy
    exact proj_of_mem hy
  rw [Measure.map_congr h1, Measure.map_id]

 
noncomputable def kernel : Kernel ProjState ProjState :=
  Kernel.deterministic proj measurable_proj

noncomputable instance : IsMarkovKernel kernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.deterministic proj measurable_proj))

theorem isCellKernel : IsCellKernel base kernel :=
  isCellKernel_deterministic measurable_proj proj_proj map_proj_base

theorem integral_base (g : ProjState → ℝ) : ∫ y, g y ∂base =
    (g (0, true) + g (0, false) + g (2, true) + g (2, false)) / 4 := by
  rw [base, integral_uniformOn, core, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : (({(0, true), (0, false), (2, true), (2, false)} : Finset ProjState).card : ℝ) = 4 := by
    norm_num
  rw [h1]
  ring



theorem base_cell {z : ProjState} (hz : z ∈ core) :
    base (proj ⁻¹' {z}) = 1 / 4 ∧ base[|proj ⁻¹' {z}] = Measure.dirac z := by
  have h1 : (core : Set ProjState) ∩ proj ⁻¹' {z} = {z} := by
    ext y
    simp only [mem_inter_iff, Finset.mem_coe, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h2, h3⟩
      rwa [proj_of_mem h2] at h3
    · rintro rfl
      exact ⟨hz, proj_of_mem hz⟩
  constructor
  · rw [base, uniformOn, cond_apply (Finset.measurableSet core), h1, Measure.count_singleton,
      Measure.count_apply_finset, mul_one, one_div]
    rfl
  · rw [base, uniformOn, cond_cond_eq_cond_inter' (Finset.measurableSet core)
      (toFinite _).measurableSet (Measure.count_apply_lt_top.2 (Finset.finite_toSet _)).ne, h1]
    ext s hs
    rw [cond_apply (measurableSet_singleton z), Measure.count_singleton, inv_one, one_mul,
      Measure.dirac_apply' _ hs]
    by_cases h2 : z ∈ s
    · rw [inter_eq_left.2 (singleton_subset_iff.2 h2), Measure.count_singleton, indicator_of_mem h2]
      rfl
    · rw [singleton_inter_eq_empty.2 h2, measure_empty, indicator_of_notMem h2]

 
noncomputable def firstLaw (ε : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal ε • Measure.dirac 0 + ENNReal.ofReal (1 - 2 * ε) • Measure.dirac 1 +
    ENNReal.ofReal ε • Measure.dirac 2

 
noncomputable def law (ε : ℝ) : Measure ProjState := (firstLaw ε).prod (uniformOn univ)

variable {ε : ℝ} [hε : Fact (ε ∈ Ioo (0 : ℝ) (1 / 2))]

instance : IsProbabilityMeasure (firstLaw ε) := by
  have h1 := hε.out.1
  have h2 : 0 ≤ 1 - 2 * ε := by linarith [hε.out.2]
  refine ⟨?_⟩
  rw [firstLaw]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1.le h2, ← ENNReal.ofReal_add (by linarith) h1.le, ← ENNReal.ofReal_one]
  congr 1
  ring

instance : IsProbabilityMeasure (law ε) :=
  inferInstanceAs (IsProbabilityMeasure ((firstLaw ε).prod (uniformOn univ)))

theorem integral_firstLaw (g : Fin 3 → ℝ) :
    ∫ i, g i ∂(firstLaw ε) = ε * g 0 + (1 - 2 * ε) * g 1 + ε * g 2 := by
  have h1 := hε.out.1
  have h2 : 0 ≤ 1 - 2 * ε := by linarith [hε.out.2]
  have hi (c : ℝ) (i : Fin 3) : Integrable g (ENNReal.ofReal c • Measure.dirac i) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [firstLaw, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal h1.le, ENNReal.toReal_ofReal h2]

theorem integral_law (g : ProjState → ℝ) : ∫ y, g y ∂(law ε) =
    (ε * (g (0, true) + g (0, false)) + (1 - 2 * ε) * (g (1, true) + g (1, false)) +
      ε * (g (2, true) + g (2, false))) / 2 := by
  have h1 (i : Fin 3) : ∫ b, g (i, b) ∂(uniformOn (univ : Set Bool)) =
      (g (i, true) + g (i, false)) / 2 := by
    rw [← Finset.coe_univ, integral_uniformOn, Fintype.sum_bool, Finset.card_univ,
      Fintype.card_bool]
    push_cast
    ring
  rw [law, integral_prod _ .of_finite, integral_congr_ae (ae_of_all _ h1), integral_firstLaw]
  ring

 
theorem cellMean_value (x : ProjState) : cellMean kernel value x =
    value x + if x.1 = 1 then (if x.2 then 1 else -1) else 0 := by
  rw [kernel, cellMean_deterministic]
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> norm_num [value, proj]

 
theorem cellVariance_value (x : ProjState) : cellVariance kernel value x = 0 :=
  cellVariance_deterministic measurable_proj measurable_value x

 
theorem integral_value :
    ∫ y, value y ∂(law ε) = 0 ∧ ∫ y, cellMean kernel value y ∂(law ε) = 0 := by
  constructor
  · rw [integral_law]
    norm_num [value]
  · rw [integral_law]
    simp only [cellMean_value]
    norm_num [value]

 
theorem variance_value : Var[value; law ε] = 2 * ε := by
  rw [variance_eq_integral measurable_value.aemeasurable, integral_value.1, integral_law]
  norm_num [value]
  ring

 
theorem covariance_value : cov[cellMean kernel value, value; law ε] = Var[value; law ε] := by
  rw [variance_value, covariance, integral_value.1, integral_value.2, integral_law]
  simp only [cellMean_value]
  norm_num [value]
  ring

 
theorem variance_cellMean_value : Var[cellMean kernel value; law ε] = 1 := by
  rw [variance_eq_integral (measurable_cellMean measurable_value).aemeasurable, integral_value.2,
    integral_law]
  simp only [cellMean_value]
  norm_num [value]
  ring

 
theorem integral_sq_sub :
    ∫ y, (cellMean kernel value y - value y) ^ 2 ∂(law ε) = 1 - 2 * ε := by
  rw [integral_law]
  simp only [cellMean_value]
  norm_num [value]

theorem variances_pos : 0 < Var[value; law ε] ∧ 0 < Var[cellMean kernel value; law ε] := by
  rw [variance_value, variance_cellMean_value]
  exact ⟨by linarith [hε.out.1], one_pos⟩

 
theorem law_cell_pos {z : ProjState} (hz : z ∈ core) : law ε (proj ⁻¹' {z}) ≠ 0 := by
  have h1 := hε.out.1
  obtain ⟨i, b⟩ := z
  have h2 : ENNReal.ofReal ε / 2 ≤ law ε (proj ⁻¹' {(i, b)}) := by
    have h3 : ({i} : Set (Fin 3)) ×ˢ ({b} : Set Bool) ⊆ proj ⁻¹' {(i, b)} := by
      rintro ⟨j, c⟩ ⟨rfl, rfl⟩
      exact proj_of_mem hz
    have h4 : ENNReal.ofReal ε ≤ firstLaw ε {i} := by
      have h5 : i = 0 ∨ i = 2 := by
        have h6 := (mem_core_iff (i, b)).1 hz
        revert h6
        fin_cases i <;> simp
      rw [firstLaw]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rcases h5 with rfl | rfl
      · rw [Measure.dirac_apply_of_mem (mem_singleton _), mul_one, add_assoc]
        exact le_self_add
      · rw [Measure.dirac_apply_of_mem (mem_singleton (2 : Fin 3)), mul_one]
        exact le_add_self
    refine le_trans ?_ (measure_mono h3)
    rw [law, Measure.prod_prod, uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
      one_div, div_eq_mul_inv]
    exact mul_le_mul_left h4 _
  exact (lt_of_lt_of_le (ENNReal.div_pos (ENNReal.ofReal_pos.2 h1).ne' ENNReal.ofNat_ne_top)
    h2).ne'

variable {a : ℝ} (ha : 0 < a)

 
noncomputable def rule (ha : 0 < a) : HarmonicRule ProjState a :=
  HarmonicRule.ofCellKernel ha isCellKernel

 
theorem opinion_eq (n : ℕ) (x : Fin n → ProjState) : (rule ha).opinion n x =
    ENNReal.ofReal (a / (a + n)) • base +
      ∑ i, ENNReal.ofReal (a + n)⁻¹ • Measure.dirac (proj (x i)) :=
  rfl

 
theorem opinion_core (n : ℕ) (x : Fin n → ProjState) :
    (∀ᵐ y ∂((rule ha).opinion n x), y ∈ core) ∧
      kernel ∘ₘ (rule ha).opinion n x = (rule ha).opinion n x ∧
        ∀ y ∈ core, kernel y = Measure.dirac y := by
  refine ⟨?_, HarmonicRule.comp_ofCellKernel_opinion ha isCellKernel n x, fun y hy => ?_⟩
  · have h1 : base {y | ¬ y ∈ core} = 0 := ae_mem_core
    rw [ae_iff, opinion_eq]
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, h1, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ (toFinite _).measurableSet, indicator_of_notMem, mul_zero]
    exact fun h2 => h2 (proj_mem (x i))
  · rw [kernel, Kernel.deterministic_apply, proj_of_mem hy]

 
theorem futureLoss_value (n : ℕ) (x : Fin n → ProjState) :
    (rule ha).futureLoss value n x = 0 := by
  have h1 := HarmonicRule.futureLoss_ofCellKernel ha isCellKernel measurable_value abs_value_le n x
  refine h1.trans ?_
  rw [integral_congr_ae (ae_of_all _ cellVariance_value), integral_zero, mul_zero]




theorem projection_example :
    (∀ (n : ℕ) (x : Fin n → ProjState), kernel ∘ₘ (rule ha).opinion n x = (rule ha).opinion n x ∧
      (rule ha).futureLoss value n x = 0) ∧
    Var[value; law ε] = 2 * ε ∧
    (∀ h : ℝ, ∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => coverageProb (law ε) value ((rule ha).terminalLaw value) n h α) atTop
        (𝓝 (ENNReal.ofReal (1 - α)))) ∧
    (ConvergesInProbability (law ε) (fun n x => Var[value; (rule ha).opinion n x]) 1 ∧
      2 * ε < 1) ∧
    (ConvergesInProbability (law ε)
      (fun n x => reportedWidth ((rule ha).terminalLaw value n x) Var[value; law ε] n)
        (2 * ε)⁻¹ ∧ 1 < (2 * ε)⁻¹) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ProjState) =>
        √n * (∫ y, value y ∂((rule ha).opinion n (samplePrefix n ω)) -
          empMean value n (samplePrefix n ω))) atTop (id : ℝ → ℝ)
      (fun _ => Measure.infinitePi fun _ : ℕ => law ε)
      (gaussianReal 0 (1 - 2 * ε).toNNReal) := by
  have h1 := hε.out.1
  have h2 := hε.out.2
  have hmean : ∫ y, cellMean kernel value y ∂(law ε) = ∫ y, value y ∂(law ε) := by
    rw [integral_value.1, integral_value.2]
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcov := (HarmonicRule.cell_coverage_tfae (P := law ε) ha isCellKernel measurable_value
    abs_value_le variances_pos.1 variances_pos.2 hα).out 3 4
  refine ⟨fun n x => ⟨(opinion_core ha n x).2.1, futureLoss_value ha n x⟩, variance_value,
    hcov.1 ⟨hmean, covariance_value⟩, ⟨?_, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
  · refine (HarmonicRule.converges_variance_ofCellKernel (P := law ε) ha isCellKernel
      measurable_value abs_value_le).congr (fun n x => rfl) ?_
    rw [variance_cellMean_value, integral_congr_ae (ae_of_all _ cellVariance_value),
      integral_zero, add_zero]
  · refine (HarmonicRule.converges_reportedWidth_ofCellKernel (P := law ε) ha isCellKernel
      measurable_value abs_value_le variances_pos.1 variances_pos.2).congr (fun n x => rfl) ?_
    rw [variance_cellMean_value, variance_value, one_div]
  · rw [one_lt_inv₀ (by linarith)]
    linarith
  · have h3 : Var[fun y => cellMean kernel value y - value y; law ε] = 1 - 2 * ε := by
      rw [variance_sub_eq_integral_sq measurable_value abs_value_le
        (measurable_cellMean measurable_value) (abs_cellMean_le abs_value_le) hmean,
        integral_sq_sub]
    refine HarmonicRule.tendstoInDistribution_displacement_ofCellKernel ha isCellKernel
      measurable_value abs_value_le hmean ?_
    rw [h3]
    exact HasLaw.id

end ProjState

end CovarianceLoss.GaussianInterval
