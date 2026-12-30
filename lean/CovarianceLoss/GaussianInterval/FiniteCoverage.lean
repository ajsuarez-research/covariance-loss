import CovarianceLoss.GaussianInterval.BetaTail
import CovarianceLoss.GaussianInterval.UrnLimit












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u v

section Beta

theorem betaMeasure_absolutelyContinuous (a b : ℝ) : betaMeasure a b ≪ volume :=
  withDensity_absolutelyContinuous _ _

 
theorem betaMeasure_Ioc_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u y : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hy : y < u) : 0 < betaMeasure a b (Ioc y u) := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have h1 : Ioo (max y 0) u ⊆ Ioc y u := fun t ht => ⟨(le_max_left _ _).trans_lt ht.1, ht.2.le⟩
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hm]
  have h2 : Ioo (max y 0) u ⊆ Function.support (betaPDF a b) ∩ Ioo (max y 0) u := fun t ht =>
    ⟨(ENNReal.ofReal_pos.2 (betaPDFReal_pos ((le_max_right _ _).trans_lt ht.1)
      (ht.2.trans hu.2) ha hb)).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono h2)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 (max_lt hy hu.1))



theorem mem_equalTailed_map_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u α m d : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 < d) :
    m + d * u ∈ equalTailed ((betaMeasure a b).map fun z => m + d * z) α ↔
      α / 2 ≤ (betaMeasure a b).real (Iic u) ∧ (betaMeasure a b).real (Iic u) ≤ 1 - α / 2 := by
  have := isProbabilityMeasureBeta ha hb
  have hm : Measurable fun z : ℝ => m + d * z := by fun_prop
  have hprob : IsProbabilityMeasure ((betaMeasure a b).map fun z => m + d * z) := inferInstance
  have h1 : (fun z : ℝ => m + d * z) ⁻¹' {m + d * u} = {u} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, add_right_inj]
    exact mul_right_inj' hd.ne'
  have h2 : (fun z : ℝ => m + d * z) ⁻¹' Iic (m + d * u) = Iic u := by
    ext z
    simp only [mem_preimage, mem_Iic, add_le_add_iff_left]
    exact mul_le_mul_iff_right₀ hd
  rw [mem_equalTailed_iff_cdf _ hα, map_measureReal_apply hm measurableSet_Iic, h2]
  · rw [Measure.map_apply hm (measurableSet_singleton _), h1]
    exact betaMeasure_absolutelyContinuous a b Real.volume_singleton
  · intro y hy
    rw [Measure.map_apply hm measurableSet_Ioc]
    refine (betaMeasure_Ioc_pos ha hb hu (y := (y - m) / d) ?_).trans_le (measure_mono ?_)
    · rw [div_lt_iff₀ hd]
      linarith
    · intro z hz
      have h3 := (div_lt_iff₀ hd).1 hz.1
      have h4 := mul_le_mul_of_nonneg_left hz.2 hd.le
      exact ⟨by linarith, by linarith⟩

end Beta

section Count

variable {E : Type*}

theorem hitCount_snoc (A : Set E) [DecidablePred (· ∈ A)] {n : ℕ} (x : Fin n → E) (y : E) :
    hitCount A (Fin.snoc (α := fun _ => E) x y) = hitCount A x + if y ∈ A then 1 else 0 := by
  simp only [hitCount, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Count

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {J : Type v} {c : E → J}

 
noncomputable def initialWeight (R : HarmonicRule E a) (A : Set E) : ℝ :=
  (R.opinion 0 Fin.elim0).real A

 
theorem Keeps.scaled_weight (hR : R.Keeps c) (ha : 0 < a) (j : J)
    [DecidablePred (· ∈ c ⁻¹' {j})] {n : ℕ} (x : Fin n → E) :
    (a + n) * (R.opinion n x).real (c ⁻¹' {j}) =
      a * R.initialWeight (c ⁻¹' {j}) + hitCount (c ⁻¹' {j}) x := by
  classical
  induction n with
  | zero =>
    have h1 : x = Fin.elim0 := funext fun i => i.elim0
    have h2 : hitCount (c ⁻¹' {j}) (Fin.elim0 : Fin 0 → E) = 0 := by simp [hitCount]
    rw [h1, h2, initialWeight, Nat.cast_zero, add_zero, add_zero]
  | succ n ih =>
    have h1 := scaled_cell_append (s := a + n) (R.harmonicSteps n) (by positivity)
      (hR.keepsCells n) 0 (start (Fin.init (α := fun _ => E) x)) (x (Fin.last n)) j
    have h2 : (R.future n (0 + 1)) (append (start (Fin.init (α := fun _ => E) x), x (Fin.last n))) =
        R.opinion (n + 1) x :=
      congrArg (R.opinion (n + 1)) ((append_start_eq (Fin.init (α := fun _ => E) x)
        (x (Fin.last n))).trans (Fin.snoc_init_self x))
    rw [h2, R.future_zero, Nat.cast_zero, add_zero, ih] at h1
    have h3 := hitCount_snoc (c ⁻¹' {j}) (Fin.init (α := fun _ => E) x) (x (Fin.last n))
    rw [Fin.snoc_init_self] at h3
    rw [h3]
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1]
    by_cases h4 : c (x (Fin.last n)) = j <;> simp [h4]

variable [StandardBorelSpace E] [Nonempty E] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J]



theorem Keeps.terminalLaw_cell_eq (hR : R.Keeps c) (ha : 0 < a) (hc : Measurable c) (j : J)
    [DecidablePred (· ∈ c ⁻¹' {j})] (h0 : 0 < R.initialWeight (c ⁻¹' {j}))
    (h1 : R.initialWeight (c ⁻¹' {j}) < 1) {n : ℕ} (x : Fin n → E) :
    R.terminalLaw ((c ⁻¹' {j}).indicator 1) n x =
      betaMeasure (a * R.initialWeight (c ⁻¹' {j}) + hitCount (c ⁻¹' {j}) x)
        (a * (1 - R.initialWeight (c ⁻¹' {j})) + (n - hitCount (c ⁻¹' {j}) x : ℕ)) := by
  have hn : 0 < a + n := by positivity
  have h2 := hR.scaled_weight ha j x
  have h3 : (a + n) * (1 - (R.opinion n x).real (c ⁻¹' {j})) =
      a * (1 - R.initialWeight (c ⁻¹' {j})) + (n - hitCount (c ⁻¹' {j}) x : ℕ) := by
    rw [mul_sub, h2, Nat.cast_sub (hitCount_le x)]
    ring
  have h4 : 0 < (a + n) * (R.opinion n x).real (c ⁻¹' {j}) := by
    rw [h2]
    positivity
  have h5 : 0 < (a + n) * (1 - (R.opinion n x).real (c ⁻¹' {j})) := by
    rw [h3]
    have h6 := mul_pos ha (sub_pos.2 h1)
    positivity
  rw [terminalLaw_cell hR ha hc n x j (pos_of_mul_pos_right h4 hn.le)
    (sub_pos.1 (pos_of_mul_pos_right h5 hn.le)), h2, h3]



theorem Keeps.coverageProb_zero (hR : R.Keeps c) (ha : 0 < a) (hc : Measurable c) (j : J)
    (h0 : 0 < R.initialWeight (c ⁻¹' {j})) (h1 : R.initialWeight (c ⁻¹' {j}) < 1) {f : E → ℝ}
    {m d : ℝ} (hd : 0 < d) (hf : ∀ n x, R.terminalLaw f n x =
      (R.terminalLaw ((c ⁻¹' {j}).indicator 1) n x).map fun z => m + d * z)
    (P : Measure E) [IsProbabilityMeasure P] {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hP : ∫ y, f y ∂P = m + d * u) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    coverageProb P f (R.terminalLaw f) n 0 α =
      binomial n ⟨P.real (c ⁻¹' {j}), measureReal_nonneg, measureReal_le_one⟩ {k : ℕ |
        α / 2 ≤ (betaMeasure (a * R.initialWeight (c ⁻¹' {j}) + k)
          (a * (1 - R.initialWeight (c ⁻¹' {j})) + (n - k : ℕ))).real (Iic u) ∧
        (betaMeasure (a * R.initialWeight (c ⁻¹' {j}) + k)
          (a * (1 - R.initialWeight (c ⁻¹' {j})) + (n - k : ℕ))).real (Iic u) ≤ 1 - α / 2} := by
  classical
  have hA : MeasurableSet (c ⁻¹' {j}) := hc (measurableSet_singleton j)
  rw [← map_hitCount P hA n,
    Measure.map_apply (measurable_hitCount hA n) (to_countable _).measurableSet]
  simp only [coverageProb, localTilt_zero]
  congr 1
  ext x
  have h2 : 0 < a * R.initialWeight (c ⁻¹' {j}) + hitCount (c ⁻¹' {j}) x := by positivity
  have h3 : 0 < a * (1 - R.initialWeight (c ⁻¹' {j})) + (n - hitCount (c ⁻¹' {j}) x : ℕ) := by
    have h4 := mul_pos ha (sub_pos.2 h1)
    positivity
  rw [mem_ofPred_eq, hf, hR.terminalLaw_cell_eq ha hc j h0 h1 x, hP,
    mem_equalTailed_map_betaMeasure h2 h3 hu hα hd]
  rfl

section CellKernels

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K]

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
theorem keeps_ofCellKernel (ha : 0 < a) (hK : IsCellKernel Q₀ K)
    (h : ∀ x, ∀ᵐ z ∂(K x), c z = c x) : (ofCellKernel ha hK).Keeps c := fun _ _ y => h y

omit [StandardBorelSpace E] [Nonempty E] in
theorem initialWeight_ofCellKernel (ha : 0 < a) (hK : IsCellKernel Q₀ K) (A : Set E) :
    (ofCellKernel ha hK).initialWeight A = Q₀.real A := by
  rw [initialWeight, ofCellKernel_opinion, cellOpinion_apply, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Nat.cast_zero, add_zero, div_self ha.ne', ENNReal.ofReal_one,
    one_smul]

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
theorem partitionKernel_ae_cell [hc : PositiveCells Q₀ c] (x : E) :
    ∀ᵐ z ∂(partitionKernel Q₀ c x), c z = c x := by
  rw [partitionKernel_apply]
  exact ae_cond_mem (hc.measurable (measurableSet_singleton _))

end CellKernels

end HarmonicRule

end CovarianceLoss.GaussianInterval
