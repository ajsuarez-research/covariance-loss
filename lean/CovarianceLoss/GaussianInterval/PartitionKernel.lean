import CovarianceLoss.GaussianInterval.CellCoverage
import Mathlib.Probability.UniformOn












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

section Kernel

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J]



class PositiveCells (Q₀ : Measure E) (c : E → J) : Prop where
  measurable : Measurable c
  ne_zero : ∀ j, Q₀ (c ⁻¹' {j}) ≠ 0

 
noncomputable def partitionKernel (Q₀ : Measure E) (c : E → J) [hc : PositiveCells Q₀ c] :
    Kernel E E :=
  (Kernel.ofFunOfCountable fun j => Q₀[|c ⁻¹' {j}]).comap c hc.measurable

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (c : E → J) [hc : PositiveCells Q₀ c]

omit [IsProbabilityMeasure Q₀] in
theorem partitionKernel_apply (x : E) : partitionKernel Q₀ c x = Q₀[|c ⁻¹' {c x}] :=
  rfl

instance : IsMarkovKernel (partitionKernel Q₀ c) :=
  ⟨fun x => cond_isProbabilityMeasure (hc.ne_zero (c x))⟩

theorem isCellKernel_partitionKernel : IsCellKernel Q₀ (partitionKernel Q₀ c) where
  invariant := by
    ext s hs
    have h1 : ∫⁻ x, Q₀[|c ⁻¹' {c x}] s ∂Q₀ = ∑ j, Q₀[|c ⁻¹' {j}] s * Q₀ (c ⁻¹' {j}) := by
      rw [← lintegral_map (f := fun j => Q₀[|c ⁻¹' {j}] s) (measurable_of_countable _)
        hc.measurable, lintegral_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.map_apply hc.measurable (measurableSet_singleton j)]
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp only [partitionKernel_apply]
    rw [h1]
    conv_rhs => rw [← sum_meas_smul_cond_fiber hc.measurable Q₀]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  carried x := by
    rw [partitionKernel_apply]
    filter_upwards [ae_cond_mem (hc.measurable (measurableSet_singleton (c x)))] with y hy
    have h : c y = c x := hy
    rw [partitionKernel_apply, h]

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measureReal_cell_pos {P : Measure E} [IsProbabilityMeasure P] {c : E → J} {j : J}
    (h : P (c ⁻¹' {j}) ≠ 0) : 0 < P.real (c ⁻¹' {j}) :=
  ENNReal.toReal_pos h (measure_ne_top _ _)

variable {Q₀ c}

 
theorem integral_comp_cell (P : Measure E) [IsProbabilityMeasure P] {c : E → J}
    (hc : Measurable c) (g : J → ℝ) : ∫ y, g (c y) ∂P = ∑ j, P.real (c ⁻¹' {j}) * g j := by
  have h1 : Measurable g := measurable_of_countable g
  have h2 : ∫ y, g (c y) ∂P = ∫ j, g j ∂(P.map c) :=
    (integral_map hc.aemeasurable h1.aestronglyMeasurable).symm
  rw [h2, integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, map_measureReal_apply hc (measurableSet_singleton j)]

variable (P : Measure E) [IsProbabilityMeasure P] (f : E → ℝ)

omit [IsProbabilityMeasure Q₀] in
 
theorem integral_cellMean_partitionKernel : ∫ y, cellMean (partitionKernel Q₀ c) f y ∂P =
    ∑ j, P.real (c ⁻¹' {j}) * ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) :=
  integral_comp_cell P hc.measurable fun j => ∫ y, f y ∂(Q₀[|c ⁻¹' {j}])

omit [IsProbabilityMeasure Q₀] in
 
theorem integral_cellVariance_partitionKernel :
    ∫ y, cellVariance (partitionKernel Q₀ c) f y ∂P =
      ∑ j, P.real (c ⁻¹' {j}) * Var[f; Q₀[|c ⁻¹' {j}]] :=
  integral_comp_cell P hc.measurable fun j => Var[f; Q₀[|c ⁻¹' {j}]]

variable {P f} {B : ℝ}

omit [IsProbabilityMeasure Q₀] in
 
theorem variance_cellMean_partitionKernel_pos (hf : Measurable f)
    (hP : ∀ j, P (c ⁻¹' {j}) ≠ 0) {i j : J}
    (hij : ∫ y, f y ∂(Q₀[|c ⁻¹' {i}]) ≠ ∫ y, f y ∂(Q₀[|c ⁻¹' {j}])) :
    0 < Var[cellMean (partitionKernel Q₀ c) f; P] := by
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => hij ?_
  set θ := ∫ y, cellMean (partitionKernel Q₀ c) f y ∂P with hθ
  have h1 : Var[cellMean (partitionKernel Q₀ c) f; P] =
      ∑ k, P.real (c ⁻¹' {k}) * (∫ y, f y ∂(Q₀[|c ⁻¹' {k}]) - θ) ^ 2 := by
    rw [variance_eq_integral (measurable_cellMean hf).aemeasurable, ← hθ]
    exact integral_comp_cell P hc.measurable fun k => (∫ y, f y ∂(Q₀[|c ⁻¹' {k}]) - θ) ^ 2
  rw [h1] at h0
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg measureReal_nonneg (sq_nonneg (∫ y, f y ∂(Q₀[|c ⁻¹' {k}]) - θ))).1 h0.symm
  have h3 (k : J) : ∫ y, f y ∂(Q₀[|c ⁻¹' {k}]) = θ := by
    have h4 := (mul_eq_zero.1 (h2 k (Finset.mem_univ k))).resolve_left
      (measureReal_cell_pos (hP k)).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  rw [h3 i, h3 j]

omit [IsProbabilityMeasure Q₀] in
 
theorem integral_cellVariance_partitionKernel_pos (hP : ∀ j, P (c ⁻¹' {j}) ≠ 0) {j : J}
    (hj : 0 < Var[f; Q₀[|c ⁻¹' {j}]]) :
    0 < ∫ y, cellVariance (partitionKernel Q₀ c) f y ∂P := by
  rw [integral_cellVariance_partitionKernel]
  exact Finset.sum_pos' (fun k _ => mul_nonneg measureReal_nonneg (variance_nonneg _ _))
    ⟨j, Finset.mem_univ j, mul_pos (measureReal_cell_pos (hP j)) hj⟩

omit [IsProbabilityMeasure Q₀] in


theorem exists_law_cellMean_eq [Nonempty J] (hf : Measurable f) (pt : J → E)
    (hpt : ∀ j, c (pt j) = j) (hmean : ∀ j, f (pt j) = ∫ y, f y ∂(Q₀[|c ⁻¹' {j}])) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧ (∀ j, P (c ⁻¹' {j}) ≠ 0) ∧
      cellMean (partitionKernel Q₀ c) f =ᵐ[P] f := by
  have hm : Measurable pt := measurable_of_countable pt
  refine ⟨(uniformOn (univ : Set J)).map pt, inferInstance, fun j => ?_, ?_⟩
  · rw [Measure.map_apply hm (hc.measurable (measurableSet_singleton j)), Ne,
      uniformOn_eq_zero_iff finite_univ, univ_inter]
    exact Nonempty.ne_empty ⟨j, hpt j⟩
  · have h1 : MeasurableSet {x | cellMean (partitionKernel Q₀ c) f x = f x} :=
      measurableSet_eq_fun (measurable_cellMean hf) hf
    refine (ae_map_iff hm.aemeasurable h1).2 (Eventually.of_forall fun j => ?_)
    rw [hmean j, cellMean, partitionKernel_apply, hpt j]

end Kernel

section Efficient

variable {E : Type u} [MeasurableSpace E] {K : Kernel E E} {f : E → ℝ} {B : ℝ} {P : Measure E}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
 
theorem criterion_of_cellMean_ae (hf : Measurable f) (hm : cellMean K f =ᵐ[P] f) :
    ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P ∧ cov[cellMean K f, f; P] = Var[f; P] ∧
      Var[cellMean K f; P] = Var[f; P] := by
  refine ⟨integral_congr_ae hm, ?_, variance_congr hm⟩
  rw [← covariance_self hf.aemeasurable, covariance, covariance, integral_congr_ae hm]
  refine integral_congr_ae ?_
  filter_upwards [hm] with y hy
  rw [hy]

 
theorem VanishesInProbability.congr_ae {X Y : ∀ n, (Fin n → E) → ℝ≥0∞}
    (hY : VanishesInProbability P Y)
    (h : ∀ n, X n =ᵐ[Measure.pi fun _ : Fin n => P] Y n) : VanishesInProbability P X := by
  intro ε hε
  refine (hY ε hε).congr fun n => ?_
  have h0 : ∀ᵐ x ∂((Measure.infinitePi fun _ : ℕ => P).map (samplePrefix n)), X n x = Y n x := by
    rw [map_samplePrefix]
    exact h n
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      X n (samplePrefix n ω) = Y n (samplePrefix n ω) :=
    ae_of_ae_map (measurable_samplePrefix n).aemeasurable h0
  have h2 : {ω : ℕ → E | ε ≤ Y n (samplePrefix n ω)} =ᵐ[Measure.infinitePi fun _ : ℕ => P]
      {ω | ε ≤ X n (samplePrefix n ω)} := by
    filter_upwards [h1] with ω hω
    exact iff_of_eq (congrArg (fun r => ε ≤ r) hω.symm)
  exact measure_congr h2

 
theorem empMean_congr_ae {φ : E → ℝ} (h : φ =ᵐ[P] f) (n : ℕ) :
    empMean φ n =ᵐ[Measure.pi fun _ : Fin n => P] empMean f n := by
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ i, φ (x i) = f (x i) :=
    ae_all_iff.2 fun i =>
      (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae h
  filter_upwards [h1] with x hx
  rw [empMean, empMean, Finset.sum_congr rfl fun i _ => hx i]

end Efficient

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ : Measure E}
  [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a)
  (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]





theorem efficient_width_of_cellMean_ae (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hm : cellMean K f =ᵐ[P] f) :
    (∀ h : ℝ, ∀ β ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => coverageProb P f ((ofCellKernel ha hK).terminalLaw f) n h β) atTop
        (𝓝 (ENNReal.ofReal (1 - β)))) ∧
    ConvergesInProbability P (fun n x =>
      reportedWidth ((ofCellKernel ha hK).terminalLaw f n x) Var[f; P] n) 1 ∧
    (VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw ((ofCellKernel ha hK).terminalLaw f) f n x)
        (gaussianReal 0 Var[f; P].toNNReal)) ∧
    ConvergesInProbability P (fun n x => Var[f; (ofCellKernel ha hK).opinion n x])
      (Var[f; P] + ∫ y, cellVariance K f y ∂P) ∧
    ConvergesInProbability P ((ofCellKernel ha hK).futureLoss f)
      (∫ y, cellVariance K f y ∂P) := by
  obtain ⟨h1, h2, h3⟩ := criterion_of_cellMean_ae hf hm
  have hV : 0 < Var[cellMean K f; P] := h3 ▸ hσ
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcov := (cell_coverage_tfae (P := P) ha hK hf hB hσ hV hα).out 3 4
  refine ⟨hcov.1 ⟨h1, h2⟩, ?_, ?_, ?_, converges_futureLoss_ofCellKernel ha hK hf hB⟩
  · have h4 := converges_reportedWidth_ofCellKernel (P := P) ha hK hf hB hσ hV
    rwa [h3, div_self hσ.ne'] at h4
  · have h4 := vanishes_empirical_cellMean (P := P) ha hK hf hB
    rw [h3] at h4
    refine h4.congr_ae fun n => ?_
    filter_upwards [empMean_congr_ae hm n] with x hx
    rw [empiricalErrorLaw, empiricalErrorLaw, hx]
  · have h4 := converges_variance_ofCellKernel (P := P) ha hK hf hB
    rwa [h3] at h4





theorem partition_efficient_width {J : Type v} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} [hc : PositiveCells Q₀ c] (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hP : ∀ j, P (c ⁻¹' {j}) ≠ 0)
    (hm : cellMean (partitionKernel Q₀ c) f =ᵐ[P] f) {i j k : J}
    (hij : ∫ y, f y ∂(Q₀[|c ⁻¹' {i}]) ≠ ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]))
    (hk : 0 < Var[f; Q₀[|c ⁻¹' {k}]]) :
    0 < Var[f; P] ∧ 0 < ∑ l, P.real (c ⁻¹' {l}) * Var[f; Q₀[|c ⁻¹' {l}]] ∧
    ConvergesInProbability P (fun n x => reportedWidth
      ((ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).terminalLaw f n x) Var[f; P] n) 1 ∧
    ConvergesInProbability P
      (fun n x => Var[f; (ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).opinion n x])
      (Var[f; P] + ∑ l, P.real (c ⁻¹' {l}) * Var[f; Q₀[|c ⁻¹' {l}]]) ∧
    ConvergesInProbability P ((ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).futureLoss f)
      (∑ l, P.real (c ⁻¹' {l}) * Var[f; Q₀[|c ⁻¹' {l}]]) ∧
    ¬ VanishesInProbability P fun n x => ENNReal.ofReal
      (Var[f; (ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).opinion n x] - Var[f; P]) := by
  have hσ : 0 < Var[f; P] := by
    rw [← variance_congr hm]
    exact variance_cellMean_partitionKernel_pos hf hP hij
  have hD := integral_cellVariance_partitionKernel_pos (Q₀ := Q₀) (f := f) hP hk
  obtain ⟨h1, h2, -⟩ := criterion_of_cellMean_ae hf hm
  have h3 := efficient_width_of_cellMean_ae (P := P) ha (isCellKernel_partitionKernel Q₀ c)
    hf hB hσ hm
  have h4 : ¬ VanishesInProbability P fun n x => ENNReal.ofReal
      (Var[f; (ofCellKernel ha (isCellKernel_partitionKernel Q₀ c)).opinion n x] -
        Var[f; P]) := fun h5 =>
    hD.ne' (ceiling_ofCellKernel (P := P) ha (isCellKernel_partitionKernel Q₀ c) hf hB h1 h2 h5).2
  rw [integral_cellVariance_partitionKernel] at h3 hD
  exact ⟨hσ, hD, h3.2.1, h3.2.2.2.1, h3.2.2.2.2, h4⟩

end HarmonicRule

section UniformOn

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem integral_uniformOn (s : Finset E) (g : E → ℝ) :
    ∫ y, g y ∂(uniformOn (s : Set E)) = (s.card : ℝ)⁻¹ * ∑ y ∈ s, g y := by
  have h1 : IntegrableOn g s Measure.count := by
    rw [← biUnion_of_singleton (s : Set E)]
    refine (integrableOn_finite_biUnion s.finite_toSet).2 fun x _ =>
      integrableOn_singleton eNorm_ne_top ?_
    rw [Measure.count_singleton]
    exact ENNReal.one_lt_top
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset s h1,
    Measure.count_apply_finset, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp only [count_real_singleton, one_smul]

 
theorem uniformOn_univ_cond [Finite E] (s : Set E) :
    (uniformOn (univ : Set E))[|s] = uniformOn s := by
  rw [uniformOn, cond_cond_eq_cond_inter' MeasurableSet.univ (toFinite s).measurableSet
    (Measure.count_apply_lt_top.2 finite_univ).ne, univ_inter, uniformOn]

end UniformOn

section SixPoints

 
abbrev SixPoint : Type := Bool × Fin 3

 
def sixValue (x : SixPoint) : ℝ := (if x.1 then 1 else -1) * ((x.2 : ℕ) + 1)

 
noncomputable abbrev sixBase : Measure SixPoint := uniformOn univ

 
noncomputable def sixLaw : Measure SixPoint :=
  uniformOn (({(true, 1), (false, 1)} : Finset SixPoint) : Set SixPoint)

instance : IsProbabilityMeasure sixLaw :=
  isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨(true, 1), by simp⟩

instance : PositiveCells sixBase (Prod.fst : SixPoint → Bool) where
  measurable := measurable_fst
  ne_zero j := by
    rw [Ne, uniformOn_eq_zero_iff finite_univ, univ_inter]
    exact Nonempty.ne_empty ⟨(j, 0), rfl⟩

theorem integral_sixLaw (g : SixPoint → ℝ) :
    ∫ y, g y ∂sixLaw = (g (true, 1) + g (false, 1)) / 2 := by
  rw [sixLaw, integral_uniformOn, Finset.sum_pair (by decide), Finset.card_pair (by decide)]
  push_cast
  ring

theorem integral_sixKernel (g : SixPoint → ℝ) (x : SixPoint) :
    ∫ y, g y ∂(partitionKernel sixBase Prod.fst x) =
      (g (x.1, 0) + g (x.1, 1) + g (x.1, 2)) / 3 := by
  have h1 : (Prod.fst ⁻¹' {x.1} : Set SixPoint) =
      (({(x.1, 0), (x.1, 1), (x.1, 2)} : Finset SixPoint) : Set SixPoint) := by
    ext ⟨b, i⟩
    simp only [mem_preimage, mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  rw [partitionKernel_apply, uniformOn_univ_cond, h1, integral_uniformOn]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]
  push_cast
  ring

theorem cellMean_sixKernel (x : SixPoint) :
    cellMean (partitionKernel sixBase Prod.fst) sixValue x = (if x.1 then 1 else -1) * 2 := by
  rw [cellMean, integral_sixKernel]
  obtain ⟨b, i⟩ := x
  cases b <;> norm_num [sixValue]

theorem measurable_sixValue : Measurable sixValue :=
  measurable_of_countable _

theorem abs_sixValue_le (x : SixPoint) : |sixValue x| ≤ 3 := by
  obtain ⟨b, i⟩ := x
  fin_cases i <;> cases b <;> norm_num [sixValue]

theorem cellVariance_sixKernel (x : SixPoint) :
    cellVariance (partitionKernel sixBase Prod.fst) sixValue x = 2 / 3 := by
  rw [cellVariance, variance_eq_integral measurable_sixValue.aemeasurable]
  have h1 := cellMean_sixKernel x
  rw [cellMean] at h1
  rw [h1, integral_sixKernel]
  obtain ⟨b, i⟩ := x
  cases b <;> norm_num [sixValue]

theorem variance_sixLaw : Var[sixValue; sixLaw] = 4 := by
  rw [variance_eq_integral measurable_sixValue.aemeasurable, integral_sixLaw, integral_sixLaw]
  norm_num [sixValue]

theorem cellMean_sixKernel_ae :
    cellMean (partitionKernel sixBase Prod.fst) sixValue =ᵐ[sixLaw] sixValue := by
  have h1 : ∀ᵐ y ∂sixLaw, y ∈ (({(true, 1), (false, 1)} : Finset SixPoint) : Set SixPoint) :=
    ae_cond_mem (Finset.measurableSet _)
  filter_upwards [h1] with y hy
  rw [cellMean_sixKernel]
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | h2
  · norm_num [sixValue]
  · rw [Finset.mem_singleton.1 h2]
    norm_num [sixValue]




theorem sixPoint_efficient_width {a : ℝ} (ha : 0 < a) :
    (∀ h : ℝ, ∀ β ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => coverageProb sixLaw sixValue
      ((HarmonicRule.ofCellKernel ha
        (isCellKernel_partitionKernel sixBase Prod.fst)).terminalLaw sixValue) n h β) atTop
        (𝓝 (ENNReal.ofReal (1 - β)))) ∧
    ConvergesInProbability sixLaw (fun n x => reportedWidth ((HarmonicRule.ofCellKernel ha
      (isCellKernel_partitionKernel sixBase Prod.fst)).terminalLaw sixValue n x)
        Var[sixValue; sixLaw] n) 1 ∧
    ConvergesInProbability sixLaw (fun n x => Var[sixValue; (HarmonicRule.ofCellKernel ha
      (isCellKernel_partitionKernel sixBase Prod.fst)).opinion n x]) (14 / 3) ∧
    ConvergesInProbability sixLaw ((HarmonicRule.ofCellKernel ha
      (isCellKernel_partitionKernel sixBase Prod.fst)).futureLoss sixValue) (2 / 3) := by
  have h0 : 0 < Var[sixValue; sixLaw] := by
    rw [variance_sixLaw]
    norm_num
  obtain ⟨h1, h2, -, h3, h4⟩ := HarmonicRule.efficient_width_of_cellMean_ae (P := sixLaw) ha
    (isCellKernel_partitionKernel sixBase Prod.fst) measurable_sixValue abs_sixValue_le h0
      cellMean_sixKernel_ae
  have h5 : ∫ y, cellVariance (partitionKernel sixBase Prod.fst) sixValue y ∂sixLaw = 2 / 3 := by
    rw [integral_sixLaw, cellVariance_sixKernel, cellVariance_sixKernel]
    norm_num
  rw [h5] at h3 h4
  refine ⟨h1, h2, h3.congr (fun n x => rfl) ?_, h4⟩
  rw [variance_sixLaw]
  norm_num

end SixPoints

end CovarianceLoss.GaussianInterval
