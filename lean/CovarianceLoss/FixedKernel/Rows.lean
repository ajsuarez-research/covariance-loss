import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.GaussianInterval.CellKernel
import CovarianceLoss.KernelVariance















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {K : Kernel E E}

section Rule

 
def UsesKernel (R : HarmonicRule E a) (K : Kernel E E) : Prop :=
  ∀ n (x : Fin n → E) y, R.smoothing n (x, y) = K y

variable {R : HarmonicRule E a}

 
theorem UsesKernel.comp_opinion (h : UsesKernel R K) (n : ℕ) (x : Fin n → E) :
    K ∘ₘ R.opinion n x = R.opinion n x := by
  have h1 : (R.smoothing n).sectR x = K := by
    ext y : 1
    rw [Kernel.sectR_apply, h n x y]
  have h2 := R.invariant n x
  rwa [h1] at h2

theorem UsesKernel.isMarkovKernel (h : UsesKernel R K) : IsMarkovKernel K :=
  ⟨fun y => by
    rw [← h 0 Fin.elim0 y]
    infer_instance⟩

 
theorem UsesKernel.comp_row (h : UsesKernel R K) (ha : 0 < a) (x : E) : K ∘ₘ K x = K x := by
  have hu := R.update 0 Fin.elim0 x
  rw [h 0 Fin.elim0 x] at hu
  have h1 := h.comp_opinion (0 + 1) (Fin.snoc (α := fun _ => E) Fin.elim0 x)
  rw [hu, Measure.comp_add, Measure.comp_smul, Measure.comp_smul, h.comp_opinion] at h1
  have hc : (0 : ℝ) < (a + (0 : ℕ) + 1)⁻¹ := by positivity
  ext s hs
  have h2 := congrArg (fun μ : Measure E => μ s) h1
  have := h.isMarkovKernel
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))).1 h2
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h3

theorem cellOpinion_snoc {Q₀ : Measure E} (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    cellOpinion Q₀ K a (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (a + n + 1)⁻¹) • cellOpinion Q₀ K a n x +
        ENNReal.ofReal (a + n + 1)⁻¹ • K y := by
  have h2 : 0 ≤ 1 - (a + n + 1)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : a / (a + (n + 1 : ℕ)) = (1 - (a + n + 1)⁻¹) * (a / (a + n)) := by
    push_cast
    field_simp
    ring
  have h4 : (a + (n + 1 : ℕ))⁻¹ = (1 - (a + n + 1)⁻¹) * (a + n)⁻¹ := by
    push_cast
    field_simp
    ring
  have h5 : (a + (n + 1 : ℕ))⁻¹ = (a + n + 1)⁻¹ := by
    push_cast
    ring
  rw [cellOpinion_apply, cellOpinion_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [h3, ← add_assoc, smul_add, smul_smul, Finset.smul_sum, ← ENNReal.ofReal_mul h2]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← ENNReal.ofReal_mul h2, h4]
  · rw [h5]



theorem UsesKernel.opinion_eq (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    R.opinion n x = cellOpinion (R.opinion 0 Fin.elim0) K a n x := by
  induction n with
  | zero =>
    rw [cellOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
      add_zero, div_self ha.ne', ENNReal.ofReal_one, one_smul, Subsingleton.elim x Fin.elim0]
  | succ n ih =>
    rw [← Fin.snoc_init_self x, R.update, h, cellOpinion_snoc ha, ih]



noncomputable def ofFixedKernel {Q₀ : Measure E} [IsProbabilityMeasure Q₀] [IsMarkovKernel K]
    (ha : 0 < a) (h0 : K ∘ₘ Q₀ = Q₀) (h1 : ∀ x, K ∘ₘ K x = K x) : HarmonicRule E a where
  opinion := cellOpinion Q₀ K a
  smoothing _ := K.comap Prod.snd measurable_snd
  markov_opinion := isMarkovKernel_cellOpinion ha
  markov_smoothing _ := inferInstance
  invariant n x := by
    have h : (K.comap Prod.snd measurable_snd : Kernel ((Fin n → E) × E) E).sectR x = K := by
      ext y : 1
      rw [Kernel.sectR_apply, Kernel.comap_apply]
    rw [h, cellOpinion_apply, Measure.comp_add, Measure.comp_smul, h0]
    congr 1
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable, lintegral_finsetSum_measure,
      sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_smul_measure, ← Measure.bind_apply hs K.aemeasurable, h1, smul_apply]
  update n x y := by
    rw [Kernel.comap_apply]
    exact cellOpinion_snoc ha n x y

theorem usesKernel_ofFixedKernel {Q₀ : Measure E} [IsProbabilityMeasure Q₀] [IsMarkovKernel K]
    (ha : 0 < a) (h0 : K ∘ₘ Q₀ = Q₀) (h1 : ∀ x, K ∘ₘ K x = K x) :
    UsesKernel (ofFixedKernel ha h0 h1) K := fun _ _ _ => rfl



theorem exists_usesKernel_iff {Q₀ : Measure E} [IsProbabilityMeasure Q₀] [IsMarkovKernel K]
    (ha : 0 < a) : (∃ R : HarmonicRule E a, UsesKernel R K ∧ R.opinion 0 Fin.elim0 = Q₀) ↔
      K ∘ₘ Q₀ = Q₀ ∧ ∀ x, K ∘ₘ K x = K x := by
  constructor
  · rintro ⟨R, h, hR⟩
    refine ⟨?_, h.comp_row ha⟩
    rw [← hR]
    exact h.comp_opinion 0 Fin.elim0
  · rintro ⟨h0, h1⟩
    refine ⟨ofFixedKernel ha h0 h1, usesKernel_ofFixedKernel ha h0 h1, ?_⟩
    change cellOpinion Q₀ K a 0 Fin.elim0 = Q₀
    rw [cellOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
      add_zero, div_self ha.ne', ENNReal.ofReal_one, one_smul]

end Rule

section Rows

variable [IsMarkovKernel K] {q : Measure E} [IsProbabilityMeasure q]



theorem ae_row_apply_eq (hq : K ∘ₘ q = q) (hK : ∀ x, K ∘ₘ K x = K x) {s : Set E}
    (hs : MeasurableSet s) : ∀ᵐ x ∂q, ∀ᵐ y ∂(K x), K y s = K x s := by
  have hm : Measurable fun y => (K y).real s := (K.measurable_coe hs).ennreal_toReal
  have hb (y : E) : ‖(K y).real s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hL (p : Measure E) [IsProbabilityMeasure p] : MemLp (fun y => (K y).real s) 2 p :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hmean (x : E) : ∫ y, (K y).real s ∂(K x) = (K x).real s := by
    have h1 : ∫⁻ y, K y s ∂(K x) = K x s := by
      rw [← Measure.bind_apply hs K.aemeasurable, hK]
    rw [measureReal_def, ← h1, ← integral_toReal (K.measurable_coe hs).aemeasurable
      (ae_of_all _ fun y => measure_lt_top _ _)]
    rfl
  obtain ⟨-, hi, he, -, -⟩ := invariant_variance hq (hL q)
  have h0 : kernelLoss q K (fun y => (K y).real s) = 0 := by
    rw [he]
    simp only [hmean, sub_self]
  have hnn (x : E) : 0 ≤ featureVariance (K x) fun y => (K y).real s := by
    rw [featureVariance_eq (hL (K x))]
    exact integral_nonneg fun _ => sq_nonneg _
  have h1 := (integral_eq_zero_iff_of_nonneg hnn hi).1 h0
  filter_upwards [h1] with x hx
  rw [Pi.zero_apply, featureVariance_eq (hL (K x))] at hx
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (((hL (K x)).sub (memLp_const _)).norm.integrable_sq)).1 hx
  filter_upwards [h2] with y hy
  have h3 : (K y).real s = (K x).real s := by
    rw [← hmean x]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy))
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

omit [IsMarkovKernel K] [IsProbabilityMeasure q] in
 
theorem eq_of_forall_rat [StandardBorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ r : ℚ, μ (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) =
      ν (embeddingReal E ⁻¹' Set.Iic (r : ℝ))) : μ = ν := by
  have he := measurableEmbedding_embeddingReal E
  have h2 : μ.map (embeddingReal E) = ν.map (embeddingReal E) := by
    refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
      ?_ ?_
    · rintro s hs
      obtain ⟨r, rfl⟩ := Set.mem_iUnion.1 hs
      rw [Measure.map_apply he.measurable measurableSet_Iic,
        Measure.map_apply he.measurable measurableSet_Iic, h r]
    · rw [Measure.map_apply he.measurable MeasurableSet.univ,
        Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ,
        measure_univ]
  have h3 := congrArg (fun μ => μ.comap (embeddingReal E)) h2
  simpa only [he.comap_map] using h3



theorem ae_row_eq [StandardBorelSpace E] (hq : K ∘ₘ q = q) (hK : ∀ x, K ∘ₘ K x = K x) :
    ∀ᵐ x ∂q, ∀ᵐ y ∂(K x), K y = K x := by
  have he := measurableEmbedding_embeddingReal E
  have h1 : ∀ᵐ x ∂q, ∀ r : ℚ, ∀ᵐ y ∂(K x),
      K y (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) = K x (embeddingReal E ⁻¹' Set.Iic (r : ℝ)) :=
    ae_all_iff.2 fun r => ae_row_apply_eq hq hK (he.measurable measurableSet_Iic)
  filter_upwards [h1] with x hx
  filter_upwards [ae_all_iff.2 hx] with y hy
  exact eq_of_forall_rat hy

 
noncomputable def row (K : Kernel E E) [IsMarkovKernel K] (x : E) : ProbabilityMeasure E :=
  ⟨K x, inferInstance⟩

theorem measurable_row : Measurable (row K) := K.measurable.subtype_mk

 
theorem hasCondDistrib_row [StandardBorelSpace E] (hq : K ∘ₘ q = q)
    (hK : ∀ x, K ∘ₘ K x = K x) : HasCondDistrib id (row K) (evaluation E) q := by
  have hm : Measurable fun y : E => (row K y, y) := measurable_row.prodMk measurable_id
  refine ⟨hm.aemeasurable, ?_⟩
  change q.map (fun y => (row K y, y)) = q.map (row K) ⊗ₘ evaluation E
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hS : MeasurableSet (row K ⁻¹' A ∩ B) := (measurable_row hA).inter hB
  rw [Measure.map_apply hm (hA.prod hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA ((evaluation E).measurable_coe hB) measurable_row,
    ← lintegral_indicator (measurable_row hA)]
  have h1 : (fun y => (row K y, y)) ⁻¹' A ×ˢ B = row K ⁻¹' A ∩ B := rfl
  rw [h1]
  conv_lhs => rw [← hq, Measure.bind_apply hS K.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_row_eq hq hK] with x hx
  have h2 : ∀ᵐ y ∂(K x), row K y = row K x := by
    filter_upwards [hx] with y hy
    exact Subtype.ext hy
  by_cases h : row K x ∈ A
  · rw [Set.indicator_of_mem (Set.mem_preimage.2 h)]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [h2] with y hy
    simp [hy, h]
  · rw [Set.indicator_of_notMem fun h' => h (Set.mem_preimage.1 h')]
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h2)
    intro h3
    exact h (h3 ▸ hy.1)

variable {f g : E → ℝ} {B C : ℝ}

 
theorem integral_mul_cellMean [StandardBorelSpace E] (hq : K ∘ₘ q = q)
    (hK : ∀ x, K ∘ₘ K x = K x) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hg : Measurable g)
    (hC : ∀ y, |g y| ≤ C) :
    ∫ y, g y * cellMean K f y ∂q = ∫ y, cellMean K g y * cellMean K f y ∂q := by
  have hi : Integrable (fun y => g y * cellMean K f y) q := by
    refine integrable_of_abs_le (C := C * B) (hg.mul (measurable_cellMean hf)) fun y => ?_
    rw [abs_mul]
    exact mul_le_mul (hC y) (abs_cellMean_le hB y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
  rw [← invariant_average hq hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_row_eq hq hK] with x hx
  have h1 : ∫ y, g y * cellMean K f y ∂(K x) = ∫ y, g y * cellMean K f x ∂(K x) := by
    refine integral_congr_ae ?_
    filter_upwards [hx] with y hy
    rw [cellMean, cellMean, hy]
  rw [h1, integral_mul_const]
  rfl

omit [IsMarkovKernel K] in
 
theorem integral_cellMean (hq : K ∘ₘ q = q) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∫ y, cellMean K f y ∂q = ∫ y, f y ∂q :=
  invariant_average hq (integrable_of_abs_le hf hB)



theorem integral_sub_cellMean_sq [StandardBorelSpace E] (hq : K ∘ₘ q = q)
    (hK : ∀ x, K ∘ₘ K x = K x) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∫ y, (f y - cellMean K f y) ^ 2 ∂q = Var[f; q] - Var[cellMean K f; q] := by
  have hm := measurable_cellMean (K := K) hf
  have hb := abs_cellMean_le (K := K) hB
  have h1 : Integrable (fun y => f y ^ 2) q := (memLp_two_of_abs_le hf hB).integrable_sq
  have h2 : Integrable (fun y => cellMean K f y ^ 2) q := (memLp_two_of_abs_le hm hb).integrable_sq
  have h3 : Integrable (fun y => f y * cellMean K f y) q := by
    refine integrable_of_abs_le (C := B * B) (hf.mul hm) fun y => ?_
    rw [abs_mul]
    exact mul_le_mul (hB y) (hb y) (abs_nonneg _) ((abs_nonneg _).trans (hB y))
  have h4 : ∫ y, f y * cellMean K f y ∂q = ∫ y, cellMean K f y ^ 2 ∂q := by
    rw [integral_mul_cellMean hq hK hf hB hf hB]
    simp only [sq]
  have h5 : ∫ y, (f y - cellMean K f y) ^ 2 ∂q =
      ∫ y, f y ^ 2 ∂q - 2 * ∫ y, f y * cellMean K f y ∂q + ∫ y, cellMean K f y ^ 2 ∂q := by
    have h6 : Integrable (fun y => f y ^ 2 - 2 * (f y * cellMean K f y)) q :=
      h1.sub (h3.const_mul 2)
    rw [← integral_const_mul, ← integral_sub h1 (h3.const_mul 2), ← integral_add h6 h2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  rw [h5, h4, variance_eq_sub (memLp_two_of_abs_le hf hB), variance_eq_sub
    (memLp_two_of_abs_le hm hb), integral_cellMean hq hf hB]
  simp only [Pi.pow_apply]
  ring

end Rows

end CovarianceLoss.FixedKernel
