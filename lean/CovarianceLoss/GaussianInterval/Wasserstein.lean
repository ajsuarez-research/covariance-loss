import Probability.Transport
import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.TransportDef
import CovarianceLoss.RealL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Definition

variable {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]

 
noncomputable def wassersteinTwo (μ ν : Measure E) : ℝ≥0∞ :=
  quadraticTransportSq μ ν ^ (1 / 2 : ℝ)

theorem wassersteinTwo_sq_eq_quadraticTransportSq (μ ν : Measure E) :
    wassersteinTwo μ ν ^ 2 = quadraticTransportSq μ ν := by
  rw [wassersteinTwo, ← ENNReal.rpow_mul_natCast]
  norm_num

end Definition

private theorem edist_sq_real (x y : ℝ) : edist x y ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using Agreement.Probability.edist_sq_eq_ofReal x y

private theorem volume_triangle (x y : ℝ) :
    volume {z : ℝ × ℝ | x ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < y} =
      ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) := by
  rcases le_or_gt x y with hxy | hxy
  · have hset : {z : ℝ × ℝ | x ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < y} =
        regionBetween (fun s => s) (fun _ => y) (Ico x y) := by
      ext ⟨s, t⟩
      simp only [regionBetween, mem_ofPred_eq, mem_Ico, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2.trans h3⟩, h2, h3⟩
      · rintro ⟨⟨h1, _⟩, h2, h3⟩
        exact ⟨h1, h2, h3⟩
    have hid : IntegrableOn (fun s : ℝ => s) (Ico x y) volume :=
      (continuous_id.integrableOn_Icc (a := x) (b := y)).mono_set Ico_subset_Icc_self
    have hconst : IntegrableOn (fun _ : ℝ => y) (Ico x y) volume :=
      (continuous_const.integrableOn_Icc (a := x) (b := y)).mono_set Ico_subset_Icc_self
    have hint : ∫ s in Ico x y, (y - s) = (y - x) ^ 2 / 2 := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy,
        intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const,
        integral_id, smul_eq_mul]
      ring
    rw [hset, Measure.volume_eq_prod,
      volume_regionBetween_eq_integral hid hconst measurableSet_Ico fun s hs => hs.2.le,
      max_eq_left (sub_nonneg.mpr hxy)]
    congr 1
  · have hset : {z : ℝ × ℝ | x ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < y} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      linarith [hz.1, hz.2.1, hz.2.2]
    rw [hset, measure_empty, max_eq_right (by linarith)]
    simp

private theorem ofReal_sq_sub_eq (x y : ℝ) :
    ENNReal.ofReal ((x - y) ^ 2) =
      2 * (volume {z : ℝ × ℝ | x ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < y} +
        volume {z : ℝ × ℝ | y ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < x}) := by
  rw [volume_triangle, volume_triangle, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rcases le_total x y with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

private theorem measurableSet_layer :
    MeasurableSet {w : (ℝ × ℝ) × (ℝ × ℝ) | w.1.1 ≤ w.2.1 ∧ w.2.1 < w.2.2 ∧ w.2.2 < w.1.2} := by
  have h1 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.1 := by fun_prop
  have h2 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.2 := by fun_prop
  have h3 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.1 := by fun_prop
  have h4 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.2 := by fun_prop
  exact (measurableSet_le h1 h3).inter ((measurableSet_lt h3 h4).inter (measurableSet_lt h4 h2))

private theorem lintegral_volume_layer (π : Measure (ℝ × ℝ)) [SFinite π] :
    ∫⁻ p, volume {z : ℝ × ℝ | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} ∂π =
      ∫⁻ z : ℝ × ℝ, π {p | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} := by
  have h1 := Measure.prod_apply (μ := π) (ν := (volume : Measure (ℝ × ℝ))) measurableSet_layer
  have h2 := Measure.prod_apply_symm (μ := π) (ν := (volume : Measure (ℝ × ℝ))) measurableSet_layer
  exact h1.symm.trans h2

 
private theorem lintegral_sq_sub_eq (π : Measure (ℝ × ℝ)) [SFinite π] :
    ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂π =
      2 * ((∫⁻ z : ℝ × ℝ, π {p | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2}) +
        ∫⁻ z : ℝ × ℝ, (π.map Prod.swap) {p | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2}) := by
  have hm : Measurable fun p : ℝ × ℝ =>
      volume {z : ℝ × ℝ | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} :=
    measurable_measure_prodMk_left measurableSet_layer
  have hm' : Measurable fun p : ℝ × ℝ =>
      volume {z : ℝ × ℝ | p.2 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.1} := hm.comp measurable_swap
  have hswap : ∫⁻ p, volume {z : ℝ × ℝ | p.2 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.1} ∂π =
      ∫⁻ p, volume {z : ℝ × ℝ | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} ∂(π.map Prod.swap) := by
    rw [lintegral_map hm measurable_swap]
    rfl
  simp only [ofReal_sq_sub_eq]
  rw [lintegral_const_mul (f := fun p : ℝ × ℝ =>
      volume {z : ℝ × ℝ | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} +
        volume {z : ℝ × ℝ | p.2 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.1}) _ (hm.add hm'),
    lintegral_add_left hm, hswap, lintegral_volume_layer, lintegral_volume_layer]

private theorem quantile_layer_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) 1)) {p | lawQuantile μ p ≤ s ∧ s < t ∧ t < lawQuantile ν p} ≤
      ENNReal.ofReal (μ.real (Iic s) - ν.real (Iic t)) := by
  rw [Measure.restrict_apply' measurableSet_Ioo, ← Real.volume_Ioc]
  refine measure_mono ?_
  rintro p ⟨⟨h1, _, h3⟩, hp0, hp1⟩
  refine ⟨?_, (lawQuantile_le_iff μ hp0 hp1).mp h1⟩
  by_contra hc
  exact absurd ((lawQuantile_le_iff ν hp0 hp1).mpr (not_lt.mp hc)) (not_le.mpr h3)

private theorem le_coupling_layer {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (h1 : π.map Prod.fst = μ)
    (h2 : π.map Prod.snd = ν) {s t : ℝ} (hst : s < t) :
    ENNReal.ofReal (μ.real (Iic s) - ν.real (Iic t)) ≤
      π {p | p.1 ≤ s ∧ s < t ∧ t < p.2} := by
  rw [ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
    tsub_le_iff_right, ← h1, ← h2, Measure.map_apply measurable_fst measurableSet_Iic,
    Measure.map_apply measurable_snd measurableSet_Iic]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro p hp
  rcases le_or_gt p.2 t with h | h
  · exact Or.inr h
  · exact Or.inl ⟨hp, hst, h⟩

private theorem quantile_layer_le_coupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (h1 : π.map Prod.fst = μ)
    (h2 : π.map Prod.snd = ν) (z : ℝ × ℝ) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).map fun p => (lawQuantile μ p, lawQuantile ν p))
        {p | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} ≤
      π {p | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} := by
  have hq : Measurable fun p : ℝ => (lawQuantile μ p, lawQuantile ν p) :=
    (measurable_lawQuantile_right μ).prodMk (measurable_lawQuantile_right ν)
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < p.2} :=
    (measurable_prodMk_right (y := z)) measurableSet_layer
  rw [Measure.map_apply hq hs]
  rcases lt_or_ge z.1 z.2 with hz | hz
  · exact (quantile_layer_le μ ν z.1 z.2).trans (le_coupling_layer h1 h2 hz)
  · refine (measure_mono_null ?_ (measure_empty (μ := volume.restrict (Ioo (0 : ℝ) 1)))).le.trans
      zero_le
    intro p hp
    exact absurd hp.2.1 (not_lt.mpr hz)

 
theorem lintegral_sq_lawQuantile_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (h1 : π.map Prod.fst = μ)
    (h2 : π.map Prod.snd = ν) :
    ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile μ p - lawQuantile ν p) ^ 2) ≤
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂π := by
  have hq : Measurable fun p : ℝ => (lawQuantile μ p, lawQuantile ν p) :=
    (measurable_lawQuantile_right μ).prodMk (measurable_lawQuantile_right ν)
  have hq' : Measurable fun p : ℝ => (lawQuantile ν p, lawQuantile μ p) :=
    (measurable_lawQuantile_right ν).prodMk (measurable_lawQuantile_right μ)
  have hπ : IsProbabilityMeasure π := by
    constructor
    have h := congrArg (fun m : Measure ℝ => m univ) h1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  have hcost : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ 2) := by fun_prop
  have hswap : ((volume.restrict (Ioo (0 : ℝ) 1)).map fun p =>
      (lawQuantile μ p, lawQuantile ν p)).map Prod.swap =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun p => (lawQuantile ν p, lawQuantile μ p) := by
    rw [Measure.map_map measurable_swap hq]
    rfl
  have hs1 : (π.map Prod.swap).map Prod.fst = ν := by
    rw [Measure.map_map measurable_fst measurable_swap, ← h2]
    rfl
  have hs2 : (π.map Prod.swap).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd measurable_swap, ← h1]
    rfl
  have hL : ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile μ p - lawQuantile ν p) ^ 2) =
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).map fun p => (lawQuantile μ p, lawQuantile ν p)) :=
    (lintegral_map hcost hq).symm
  rw [hL, lintegral_sq_sub_eq, lintegral_sq_sub_eq, hswap]
  gcongr 2 * (?_ + ?_)
  · exact lintegral_mono fun z => quantile_layer_le_coupling h1 h2 z
  · exact lintegral_mono fun z => quantile_layer_le_coupling hs1 hs2 z

 
theorem quadraticTransportSq_eq_lintegral_lawQuantile (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    quadraticTransportSq μ ν =
      ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lawQuantile μ p - lawQuantile ν p) ^ 2) := by
  have hq : Measurable fun p : ℝ => (lawQuantile μ p, lawQuantile ν p) :=
    (measurable_lawQuantile_right μ).prodMk (measurable_lawQuantile_right ν)
  have hcost : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ 2) := by fun_prop
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor
    simp
  simp only [quadraticTransportSq, edist_sq_real]
  refine le_antisymm ?_ (le_iInf fun π => le_iInf fun _ => le_iInf fun h1 => le_iInf fun h2 =>
    lintegral_sq_lawQuantile_sub_le h1 h2)
  refine iInf_le_of_le
    ((volume.restrict (Ioo (0 : ℝ) 1)).map fun p => (lawQuantile μ p, lawQuantile ν p))
    (iInf_le_of_le inferInstance (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_)))
  · rw [Measure.map_map measurable_fst hq]
    exact map_lawQuantile μ
  · rw [Measure.map_map measurable_snd hq]
    exact map_lawQuantile ν
  · rw [lintegral_map hcost hq]

 
theorem wassersteinTwo_eq_eLpNorm (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    wassersteinTwo μ ν = eLpNorm (fun p => lawQuantile μ p - lawQuantile ν p) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hm : Measurable fun p : ℝ => lawQuantile μ p - lawQuantile ν p :=
    (measurable_lawQuantile_right μ).sub (measurable_lawQuantile_right ν)
  rw [wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile,
    CovarianceLoss.eLpNorm_two_eq_lintegral_sq hm.aestronglyMeasurable]

end CovarianceLoss.GaussianInterval
