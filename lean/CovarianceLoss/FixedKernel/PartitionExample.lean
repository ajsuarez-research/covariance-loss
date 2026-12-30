import CovarianceLoss.FixedKernel.EmpiricalError
import CovarianceLoss.GaussianInterval.PartitionKernel
import CovarianceLoss.SpectralCollapse.StepAsymptotics
















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology ProbabilityTheory

universe u

section Gains

 
def GainCondition (q : ℕ → ℝ) (b c : ℝ) : Prop :=
  1 / 2 < b ∧ 0 < c ∧ Tendsto (fun n : ℕ => (n : ℝ) ^ b * (1 - q n)) atTop (𝓝 c)

 
theorem gainCondition_harmonic (a : ℝ) : GainCondition (fun n => 1 - (a + n + 1)⁻¹) 1 1 := by
  refine ⟨by norm_num, one_pos, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + (a + 1))) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (a + 1)
  refine h1.congr fun n => ?_
  rw [Real.rpow_one, sub_sub_cancel, div_eq_mul_inv]
  congr 2
  ring

 
theorem tendsto_mul_tsum_sq_gain {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∑' k : ℕ,
      (1 - (1 - (a + ((n + k : ℕ) : ℝ) + 1)⁻¹)) ^ 2) atTop (𝓝 1) := by
  refine (SpectralCollapse.tendsto_mul_tsum_inv_sq ha).congr fun n => ?_
  congr 1
  refine tsum_congr fun k => ?_
  rw [sub_sub_cancel, inv_pow, Nat.cast_add, add_assoc a]

end Gains

section Partition

variable {E : Type u} [MeasurableSpace E] {ι : Type*} [MeasurableSpace ι] [Countable ι]
  [MeasurableSingletonClass ι]



noncomputable def countablePartitionKernel (q : Measure E) (c : E → ι) [hc : PositiveCells q c] :
    Kernel E E :=
  (Kernel.ofFunOfCountable fun i => q[|c ⁻¹' {i}]).comap c hc.measurable

theorem countablePartitionKernel_apply (q : Measure E) (c : E → ι) [hc : PositiveCells q c]
    (x : E) : countablePartitionKernel q c x = q[|c ⁻¹' {c x}] :=
  rfl

theorem countablePartitionKernel_eq_of_fintype {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (q : Measure E) (c : E → J) [hc : PositiveCells q c] :
    countablePartitionKernel q c = partitionKernel q c :=
  rfl

variable (q : Measure E) [IsProbabilityMeasure q] (c : E → ι) [hc : PositiveCells q c]

instance : IsMarkovKernel (countablePartitionKernel q c) :=
  ⟨fun x => cond_isProbabilityMeasure (hc.ne_zero (c x))⟩

 
theorem isCellKernel_countablePartitionKernel :
    IsCellKernel q (countablePartitionKernel q c) where
  invariant := by
    ext s hs
    have hm (i : ι) : MeasurableSet (c ⁻¹' {i}) := hc.measurable (measurableSet_singleton i)
    have h1 (x : E) : countablePartitionKernel q c x s = q[s | c ⁻¹' {c x}] := rfl
    have h2 : Measurable fun i : ι => q[s | c ⁻¹' {i}] := measurable_of_countable _
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp_rw [h1]
    rw [← lintegral_map (f := fun i : ι => q[s | c ⁻¹' {i}]) h2 hc.measurable, lintegral_countable']
    have h3 (i : ι) : q[s | c ⁻¹' {i}] * (q.map c) {i} = q (c ⁻¹' {i} ∩ s) := by
      rw [Measure.map_apply hc.measurable (measurableSet_singleton i), cond_mul_eq_inter (hm i)]
    simp_rw [h3]
    have h4 : s = ⋃ i, c ⁻¹' {i} ∩ s := by
      ext x
      simp
    conv_rhs => rw [h4]
    rw [measure_iUnion (fun i j hij => ?_) fun i => (hm i).inter hs]
    refine Set.disjoint_left.2 fun x hx hy => hij ?_
    rw [← show c x = i from hx.1, ← show c x = j from hy.1]
  carried x := by
    rw [countablePartitionKernel_apply]
    filter_upwards [ae_cond_mem (hc.measurable (measurableSet_singleton (c x)))] with y hy
    have h : c y = c x := hy
    rw [countablePartitionKernel_apply, h]

 
theorem countablePartitionKernel_comp_row (x : E) :
    countablePartitionKernel q c ∘ₘ countablePartitionKernel q c x =
      countablePartitionKernel q c x := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_congr_ae (((isCellKernel_countablePartitionKernel q c).carried x).mono fun y hy =>
      congrArg (fun μ : Measure E => μ s) hy), lintegral_const, measure_univ, mul_one]

variable {q c}



theorem variance_cellMean_countablePartitionKernel {M : Measure E} [IsProbabilityMeasure M]
    (hM : countablePartitionKernel q c ∘ₘ M = M) {f : E → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    Var[cellMean (countablePartitionKernel q c) f; M] =
      ∑' i, M.real (c ⁻¹' {i}) * (∫ y, f y ∂q[|c ⁻¹' {i}]) ^ 2 - (∫ y, f y ∂M) ^ 2 := by
  have hm := measurable_cellMean (K := countablePartitionKernel q c) hf
  have hb := abs_cellMean_le (K := countablePartitionKernel q c) hB
  rw [variance_eq_sub (memLp_two_of_abs_le hm hb), integral_cellMean hM hf hB]
  congr 1
  have h1 (x : E) : (cellMean (countablePartitionKernel q c) f ^ 2) x =
      (fun i : ι => (∫ y, f y ∂q[|c ⁻¹' {i}]) ^ 2) (c x) := rfl
  have h2 : Measurable fun i : ι => (∫ y, f y ∂q[|c ⁻¹' {i}]) ^ 2 := measurable_of_countable _
  have h3 : Integrable (fun i : ι => (∫ y, f y ∂q[|c ⁻¹' {i}]) ^ 2) (M.map c) := by
    rw [integrable_map_measure h2.aestronglyMeasurable hc.measurable.aemeasurable]
    exact ((memLp_two_of_abs_le hm hb).integrable_sq).congr (ae_of_all _ h1)
  rw [integral_congr_ae (ae_of_all M h1),
    ← integral_map hc.measurable.aemeasurable h2.aestronglyMeasurable, integral_countable h3]
  refine tsum_congr fun i => ?_
  rw [smul_eq_mul, map_measureReal_apply hc.measurable (measurableSet_singleton i)]

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E] [Nonempty E] {a : ℝ}

variable (q c) in
 
noncomputable def countablePartitionRule (ha : 0 < a) : HarmonicRule E a :=
  ofFixedKernel ha (isCellKernel_countablePartitionKernel q c).invariant
    (countablePartitionKernel_comp_row q c)



theorem ae_variance_countablePartitionRule (ha : 0 < a) {f : E → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(countablePartitionRule q c ha).workingLaw,
      Var[cellMean (countablePartitionKernel q c) f;
          ((countablePartitionRule q c ha).occupation ω : Measure E)] =
        ∑' i, ((countablePartitionRule q c ha).occupation ω : Measure E).real (c ⁻¹' {i}) *
            (∫ y, f y ∂q[|c ⁻¹' {i}]) ^ 2 -
          (∫ y, f y ∂((countablePartitionRule q c ha).occupation ω : Measure E)) ^ 2 := by
  have h : UsesKernel (countablePartitionRule q c ha) (countablePartitionKernel q c) :=
    usesKernel_ofFixedKernel ha _ _
  filter_upwards [h.ae_comp_occupation ha] with ω hω
  exact variance_cellMean_countablePartitionKernel hω hf hB

end Partition

end CovarianceLoss.FixedKernel
