import CovarianceLoss.FixedPartition.Grouping
import CovarianceLoss.GaussianInterval.PartitionRoute
import Mathlib.Topology.MetricSpace.Infsep




















namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Dirichlet (gammaNormalizedLaw)
open scoped ENNReal

universe u v

section Collision

variable {E : Type*} [MeasurableSpace E] {m : E → ℝ} {C δ : ℝ}

 
theorem integral_sq_sub_prod (R : Measure E) [IsProbabilityMeasure R] (hm : Measurable m)
    (hC : ∀ x, |m x| ≤ C) : ∫ p, (m p.1 - m p.2) ^ 2 ∂(R.prod R) = 2 * Var[m; R] := by
  have h1 : Integrable (fun p : E × E => m p.1 ^ 2) (R.prod R) :=
    integrable_of_abs_le ((hm.comp measurable_fst).pow_const 2) (C := C ^ 2) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
  have h2 : Integrable (fun p : E × E => m p.2 ^ 2) (R.prod R) :=
    integrable_of_abs_le ((hm.comp measurable_snd).pow_const 2) (C := C ^ 2) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
  have h3 : Integrable (fun p : E × E => m p.1 * m p.2) (R.prod R) :=
    integrable_of_abs_le ((hm.comp measurable_fst).mul (hm.comp measurable_snd)) (C := C * C)
      fun p => by
        rw [abs_mul]
        exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC p.1))
  have h4 : ∫ p, m p.1 ^ 2 ∂(R.prod R) = ∫ y, m y ^ 2 ∂R := by
    simpa using integral_prod_mul (μ := R) (ν := R) (fun y => m y ^ 2) fun _ => (1 : ℝ)
  have h5 : ∫ p, m p.2 ^ 2 ∂(R.prod R) = ∫ y, m y ^ 2 ∂R := by
    simpa using integral_prod_mul (μ := R) (ν := R) (fun _ => (1 : ℝ)) fun y => m y ^ 2
  have h6 : ∫ p, m p.1 * m p.2 ∂(R.prod R) = (∫ y, m y ∂R) * ∫ y, m y ∂R :=
    integral_prod_mul (μ := R) (ν := R) m m
  have h7 (p : E × E) : (m p.1 - m p.2) ^ 2 = m p.1 ^ 2 + m p.2 ^ 2 - 2 * (m p.1 * m p.2) := by
    ring
  have h8 : Integrable (fun p : E × E => m p.1 ^ 2 + m p.2 ^ 2) (R.prod R) := h1.add h2
  simp only [h7]
  rw [integral_sub h8 (h3.const_mul 2), integral_add h1 h2, integral_const_mul, h4, h5, h6,
    variance_eq_sub (memLp_two_of_abs_le hm hC)]
  simp only [Pi.pow_apply]
  ring



theorem measureReal_ne_le (R : Measure E) [IsProbabilityMeasure R] (hm : Measurable m)
    (hC : ∀ x, |m x| ≤ C) (hδ : 0 < δ) (hgap : ∀ y z, m y ≠ m z → δ ≤ |m y - m z|) :
    (R.prod R).real {p | m p.1 ≠ m p.2} ≤ 2 * Var[m; R] / δ ^ 2 := by
  have h1 : Integrable (fun p : E × E => (m p.1 - m p.2) ^ 2) (R.prod R) :=
    integrable_of_abs_le (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const 2)
      (C := (C + C) ^ 2) fun p => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) 2
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := R.prod R)
    (ae_of_all _ fun p : E × E => sq_nonneg (m p.1 - m p.2)) h1 (δ ^ 2)
  rw [integral_sq_sub_prod R hm hC] at h2
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg δ)).trans h2
  rw [mem_ofPred_eq, ← sq_abs (m p.1 - m p.2)]
  exact pow_le_pow_left₀ hδ.le (hgap _ _ hp) 2



theorem exists_one_sub_measureReal_le (R : Measure E) [IsProbabilityMeasure R]
    (hm : Measurable m) :
    ∃ y, 1 - R.real {z | m z = m y} ≤ (R.prod R).real {p | m p.1 ≠ m p.2} := by
  have h1 : MeasurableSet {p : E × E | m p.1 = m p.2} :=
    measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)
  have h2 := Measure.prod_apply (μ := R) (ν := R) h1
  obtain ⟨y, hy⟩ := exists_lintegral_le (μ := R)
    (f := fun y => R (Prod.mk y ⁻¹' {p : E × E | m p.1 = m p.2})) (by
      rw [← h2]
      exact measure_ne_top _ _)
  rw [← h2] at hy
  refine ⟨y, ?_⟩
  have h3 : Prod.mk y ⁻¹' {p : E × E | m p.1 = m p.2} = {z | m z = m y} := by
    ext z
    exact eq_comm
  rw [h3] at hy
  have h4 : (R.prod R).real {p : E × E | m p.1 = m p.2} ≤ R.real {z | m z = m y} :=
    ENNReal.toReal_mono (measure_ne_top _ _) hy
  have h5 : {p : E × E | m p.1 ≠ m p.2} = {p : E × E | m p.1 = m p.2}ᶜ := rfl
  rw [h5, probReal_compl_eq_one_sub h1]
  linarith



theorem one_sub_mode_le (R : Measure E) [IsProbabilityMeasure R] (hm : Measurable m)
    (hC : ∀ x, |m x| ≤ C) (hδ : 0 < δ) (hgap : ∀ y z, m y ≠ m z → δ ≤ |m y - m z|) {b : ℝ}
    (hb : ∀ b', R.real {z | m z = b'} ≤ R.real {z | m z = b}) :
    1 - R.real {z | m z = b} ≤ (R.prod R).real {p | m p.1 ≠ m p.2} ∧
      (R.prod R).real {p | m p.1 ≠ m p.2} ≤ 2 * Var[m; R] / δ ^ 2 := by
  obtain ⟨y, hy⟩ := exists_one_sub_measureReal_le R hm
  exact ⟨by linarith [hb (m y)], measureReal_ne_le R hm hC hδ hgap⟩

 
theorem exists_mode [Nonempty E] (R : Measure E) (hfin : (range m).Finite) :
    ∃ y, ∀ b, R.real {z | m z = b} ≤ R.real {z | m z = m y} := by
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hfin.exists_maximalFor (fun b => R.real {z | m z = b}) _
    (range_nonempty m)
  refine ⟨y, fun b => ?_⟩
  by_cases hb : b ∈ range m
  · by_contra h
    exact h (hy hb (not_le.1 h).le)
  · have h1 : {z | m z = b} = ∅ := eq_empty_of_forall_notMem fun z hz => hb ⟨z, hz⟩
    rw [h1, measureReal_empty]
    exact measureReal_nonneg

omit [MeasurableSpace E] in
 
theorem exists_gap (hfin : (range m).Finite) :
    ∃ δ, 0 < δ ∧ ∀ y z, m y ≠ m z → δ ≤ |m y - m z| := by
  by_cases h : (range m).Nontrivial
  · refine ⟨(range m).infsep, hfin.infsep_pos_iff_nontrivial.2 h, fun y z hyz => ?_⟩
    rw [← Real.dist_eq]
    exact infsep_le_dist_of_mem (mem_range_self y) (mem_range_self z) hyz
  · rw [not_nontrivial_iff] at h
    exact ⟨1, one_pos, fun y z hyz => absurd (h (mem_range_self y) (mem_range_self z)) hyz⟩

end Collision

section Pushforward

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a) (hK : IsCellKernel Q₀ K) {f : E → ℝ}

 
theorem smul_map_cellMean_opinion (hf : Measurable f) (n : ℕ) (x : Fin n → E) :
    ENNReal.ofReal (a + n) • ((ofCellKernel ha hK).opinion n x).map (cellMean K f) =
      ENNReal.ofReal a • Q₀.map (cellMean K f) + ∑ i, Measure.dirac (cellMean K f (x i)) := by
  have hm := measurable_cellMean (K := K) hf
  have hn : (0 : ℝ) < a + n := by positivity
  have h1 (y : E) : (K y).map (cellMean K f) = Measure.dirac (cellMean K f y) := by
    rw [Measure.map_congr (hK.cellMean_ae f y), Measure.map_const, measure_univ, one_smul]
  ext s hs
  have h2 (y : E) : K y (cellMean K f ⁻¹' s) = Measure.dirac (cellMean K f y) s := by
    rw [← h1, Measure.map_apply hm hs]
  rw [smul_apply, Measure.map_apply hm hs, ofCellKernel_opinion, cellOpinion_apply]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, h2]
  rw [Measure.map_apply hm hs, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hn.le,
    mul_div_cancel₀ _ hn.ne', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]



theorem smul_map_cellMean_opinion_of_eq (hf : Measurable f) {n : ℕ} {x : Fin n → E} {b : ℝ}
    (hx : ∀ i, cellMean K f (x i) = b) :
    ENNReal.ofReal (a + n) • ((ofCellKernel ha hK).opinion n x).map (cellMean K f) =
      ENNReal.ofReal a • Q₀.map (cellMean K f) + (n : ℝ≥0∞) • Measure.dirac b := by
  rw [smul_map_cellMean_opinion ha hK hf]
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end Pushforward

section Partition

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] (c : E → J) [hc : PositiveCells Q₀ c] {a : ℝ} (ha : 0 < a)
  {f : E → ℝ} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
 
theorem finite_range_cellMean (f : E → ℝ) : (range (cellMean (partitionKernel Q₀ c) f)).Finite := by
  refine (finite_range fun j : J => ∫ y, f y ∂(Q₀[|c ⁻¹' {j}])).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨c x, rfl⟩

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
 
theorem sum_cellParameter_mul_pow [DecidableEq J] (a : ℝ) (f : E → ℝ) {n : ℕ} (x : Fin n → E)
    (k : ℕ) : ∑ j, cellParameter Q₀ c a x j * (∫ y, f y ∂(Q₀[|c ⁻¹' {j}])) ^ k =
      ∑ j, a * Q₀.real (c ⁻¹' {j}) * (∫ y, f y ∂(Q₀[|c ⁻¹' {j}])) ^ k +
        ∑ i, cellMean (partitionKernel Q₀ c) f (x i) ^ k := by
  simp only [cellParameter, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ fun i => c (x i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ i ∈ Finset.univ.filter fun i => c (x i) = j,
      cellMean (partitionKernel Q₀ c) f (x i) ^ k = (∫ y, f y ∂(Q₀[|c ⁻¹' {j}])) ^ k := by
    intro i hi
    rw [← (Finset.mem_filter.1 hi).2]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, cellCount]



theorem terminalLaw_eq_of_cellMean_eq (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ}
    {x x' : Fin n → E} (h : ∀ i, cellMean (partitionKernel Q₀ c) f (x i) =
      cellMean (partitionKernel Q₀ c) f (x' i)) :
    (partitionRule Q₀ c ha).terminalLaw f n x = (partitionRule Q₀ c ha).terminalLaw f n x' := by
  classical
  have hs : 0 < ∑ j, cellParameter Q₀ c a x j := by
    rw [sum_cellParameter Q₀ c ha]
    positivity
  rw [terminalLaw_partitionKernel ha hf hB x, terminalLaw_partitionKernel ha hf hB x']
  refine map_weightedSum_eq_of_powerSums (cellParameter_nonneg Q₀ c ha.le x)
    (cellParameter_nonneg Q₀ c ha.le x') hs fun k => ?_
  have h1 := sum_cellParameter_mul_pow Q₀ c a f x k
  have h2 := sum_cellParameter_mul_pow Q₀ c a f x' k
  simp only [h] at h1
  exact h1.trans h2.symm

 
noncomputable def cellValues (f : E → ℝ) : Finset ℝ :=
  Finset.univ.image fun j => ∫ y, f y ∂(Q₀[|c ⁻¹' {j}])




theorem terminalLaw_eq_grouped [DecidableEq J] (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ}
    (x : Fin n → E) : (partitionRule Q₀ c ha).terminalLaw f n x =
      (gammaNormalizedLaw fun b : cellValues Q₀ c f =>
        ∑ j with ∫ y, f y ∂(Q₀[|c ⁻¹' {j}]) = b, cellParameter Q₀ c a x j).map
          fun w : cellValues Q₀ c f → ℝ => ∑ b, w b * (b : ℝ) := by
  have hs : 0 < ∑ j, cellParameter Q₀ c a x j := by
    rw [sum_cellParameter Q₀ c ha]
    positivity
  rw [terminalLaw_partitionKernel ha hf hB x]
  have h1 := map_weightedSum_group (cellParameter_nonneg Q₀ c ha.le x) hs
    (fun j => (⟨∫ y, f y ∂(Q₀[|c ⁻¹' {j}]), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ :
      cellValues Q₀ c f)) Subtype.val
  refine h1.trans ?_
  simp only [Subtype.ext_iff]

 
def constantSample (n : ℕ) (b : ℝ) : Set (Fin n → E) :=
  {x | ∀ i, cellMean (partitionKernel Q₀ c) f (x i) = b}



theorem constantSample_subset_or_disjoint (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (b θ α : ℝ) :
    constantSample Q₀ c (f := f) n b ⊆
        {x | θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α} ∨
      Disjoint {x | θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α}
        (constantSample Q₀ c (f := f) n b) := by
  by_cases h : ∃ x ∈ constantSample Q₀ c (f := f) n b,
      θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α
  · obtain ⟨x, hx, hθ⟩ := h
    refine Or.inl fun x' hx' => ?_
    rw [mem_ofPred_eq, terminalLaw_eq_of_cellMean_eq Q₀ c ha hf hB
      fun i => (hx' i).trans (hx i).symm]
    exact hθ
  · push Not at h
    exact Or.inr (disjoint_left.2 fun x hx hx' => h x hx' hx)

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
theorem measurableSet_constantSample (hf : Measurable f) (n : ℕ) (b : ℝ) :
    MeasurableSet (constantSample Q₀ c (f := f) n b) := by
  have h1 : constantSample Q₀ c (f := f) n b =
      ⋂ i, {x | cellMean (partitionKernel Q₀ c) f (x i) = b} := by
    ext x
    simp only [constantSample, mem_ofPred_eq, mem_iInter]
  rw [h1]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((measurable_cellMean hf).comp (measurable_pi_apply i)) measurable_const

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] in
 
theorem one_sub_le_measureReal_constantSample (R : Measure E) [IsProbabilityMeasure R] (n : ℕ)
    (b : ℝ) : 1 - n * (1 - R.real {z | cellMean (partitionKernel Q₀ c) f z = b}) ≤
      (Measure.pi fun _ : Fin n => R).real (constantSample Q₀ c (f := f) n b) := by
  have h1 : constantSample Q₀ c (f := f) n b =
      univ.pi fun _ : Fin n => {z | cellMean (partitionKernel Q₀ c) f z = b} := by
    ext x
    simp only [constantSample, mem_ofPred_eq, mem_univ_pi]
  have h2 : (Measure.pi fun _ : Fin n => R).real (constantSample Q₀ c (f := f) n b) =
      R.real {z | cellMean (partitionKernel Q₀ c) f z = b} ^ n := by
    rw [h1, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, measureReal_def]
  rw [h2]
  have h4 : 0 ≤ R.real {z | cellMean (partitionKernel Q₀ c) f z = b} := measureReal_nonneg
  have h3 := one_add_mul_le_pow
    (a := R.real {z | cellMean (partitionKernel Q₀ c) f z = b} - 1) (by linarith) n
  rw [add_sub_cancel] at h3
  linarith





theorem coverage_le_or_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y z, cellMean (partitionKernel Q₀ c) f y ≠ cellMean (partitionKernel Q₀ c) f z →
      δ ≤ |cellMean (partitionKernel Q₀ c) f y - cellMean (partitionKernel Q₀ c) f z|)
    (R : Measure E) [IsProbabilityMeasure R] (n : ℕ) (θ α : ℝ) :
    (Measure.pi fun _ : Fin n => R).real
        {x | θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α} ≤
          n * (2 * Var[cellMean (partitionKernel Q₀ c) f; R] / δ ^ 2) ∨
      1 - n * (2 * Var[cellMean (partitionKernel Q₀ c) f; R] / δ ^ 2) ≤
        (Measure.pi fun _ : Fin n => R).real
          {x | θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α} := by
  have hm := measurable_cellMean (K := partitionKernel Q₀ c) hf
  obtain ⟨y, hy⟩ := exists_one_sub_measureReal_le R hm
  set b := cellMean (partitionKernel Q₀ c) f y
  have h1 : (n : ℝ) * (1 - R.real {z | cellMean (partitionKernel Q₀ c) f z = b}) ≤
      n * (2 * Var[cellMean (partitionKernel Q₀ c) f; R] / δ ^ 2) :=
    mul_le_mul_of_nonneg_left (hy.trans (measureReal_ne_le R hm (abs_cellMean_le hB) hδ hgap))
      (Nat.cast_nonneg n)
  have h2 := one_sub_le_measureReal_constantSample Q₀ c (f := f) R n b
  set S := {x : Fin n → E | θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α}
  rcases constantSample_subset_or_disjoint Q₀ c ha hf hB n b θ α with h3 | h3
  · have h4 : (Measure.pi fun _ : Fin n => R).real (constantSample Q₀ c (f := f) n b) ≤
        (Measure.pi fun _ : Fin n => R).real S := measureReal_mono h3
    exact Or.inr (by linarith)
  · have h4 := measureReal_union (μ := Measure.pi fun _ : Fin n => R) h3
      (measurableSet_constantSample Q₀ c (f := f) hf n b)
    have h5 : (Measure.pi fun _ : Fin n => R).real (S ∪ constantSample Q₀ c (f := f) n b) ≤ 1 :=
      measureReal_le_one
    exact Or.inl (by linarith)




theorem min_sub_le_abs_coverage_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y z, cellMean (partitionKernel Q₀ c) f y ≠ cellMean (partitionKernel Q₀ c) f z →
      δ ≤ |cellMean (partitionKernel Q₀ c) f y - cellMean (partitionKernel Q₀ c) f z|)
    (R : Measure E) [IsProbabilityMeasure R] (n : ℕ) (θ α : ℝ) :
    min α (1 - α) - n * (2 * Var[cellMean (partitionKernel Q₀ c) f; R] / δ ^ 2) ≤
      |(Measure.pi fun _ : Fin n => R).real
        {x | θ ∈ equalTailed ((partitionRule Q₀ c ha).terminalLaw f n x) α} - (1 - α)| := by
  rcases coverage_le_or_le Q₀ c ha hf hB hδ hgap R n θ α with h | h
  · refine le_trans ?_ (neg_le_abs _)
    linarith [min_le_right α (1 - α)]
  · refine le_trans ?_ (le_abs_self _)
    linarith [min_le_left α (1 - α)]

end Partition

end CovarianceLoss.FixedPartition
