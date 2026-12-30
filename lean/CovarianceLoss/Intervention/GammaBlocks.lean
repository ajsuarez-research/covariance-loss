import CovarianceLoss.Intervention.GammaRandomMeasure













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

section Superposition

variable {J : Type*} [Fintype J]

theorem gammaVectorMeasure_zero : gammaVectorMeasure (0 : J → ℝ) = Measure.dirac 0 := by
  have h0 : (fun j : J => gammaMeasure0 ((0 : J → ℝ) j) 1) = fun _ => Measure.dirac 0 := by
    funext j
    rw [Pi.zero_apply, gammaMeasure0, ite_eq_left rfl]
  rw [gammaVectorMeasure, h0]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ j, (0 : ℝ) ∈ s j
  · rw [indicator_of_mem (show (0 : J → ℝ) ∈ univ.pi s from mem_univ_pi.2 h), Pi.one_apply]
    exact (Finset.prod_eq_one fun j _ => by rw [indicator_of_mem (h j), Pi.one_apply]).symm
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [indicator_of_notMem fun h1 : (0 : J → ℝ) ∈ univ.pi s => h (mem_univ_pi.1 h1)]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm



theorem map_sum_gammaVector {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} {Y : ι → Ω → J → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {α : ι → J → ℝ} (hα : ∀ i j, 0 ≤ α i j)
    (hlaw : ∀ i, μ.map (Y i) = gammaVectorMeasure (α i)) (s : Finset ι) :
    μ.map (fun ω => ∑ i ∈ s, Y i ω) = gammaVectorMeasure (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul, gammaVectorMeasure_zero]
  | insert i s hi ih =>
    have hS : Measurable fun ω => ∑ j ∈ s, Y j ω := Finset.measurable_fun_sum _ fun j _ => hY j
    have h1 : IndepFun (Y i) (fun ω => ∑ j ∈ s, Y j ω) μ := by
      have h2 := (hind.indepFun_finsetSum_of_notMem hY hi).symm
      convert h2 using 1
      funext ω
      rw [Finset.sum_apply]
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hY i).aemeasurable hS.aemeasurable).1 h1
    have h3 : (fun ω => Y i ω + ∑ j ∈ s, Y j ω) =
        (fun p : (J → ℝ) × (J → ℝ) => p.1 + p.2) ∘ fun ω => (Y i ω, ∑ j ∈ s, Y j ω) := rfl
    simp only [Finset.sum_insert hi]
    rw [h3, ← Measure.map_map (by fun_prop) ((hY i).prodMk hS), h2, hlaw i, ih]
    exact map_add_gammaVectorMeasure (hα i) fun j => by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun k _ => hα k j

end Superposition

section Normalize

variable {E : Type*} [MeasurableSpace E] [Nonempty E]

open Classical in


noncomputable def normalize (m : Measure E) : Measure E :=
  if m univ ≠ 0 ∧ m univ ≠ ∞ then (m univ)⁻¹ • m else Measure.dirac (Classical.arbitrary E)

theorem normalize_eq {m : Measure E} (h0 : m univ ≠ 0) (h1 : m univ ≠ ∞) :
    normalize m = (m univ)⁻¹ • m :=
  ite_eq_left ⟨h0, h1⟩

instance (m : Measure E) : IsProbabilityMeasure (normalize m) := by
  by_cases h : m univ ≠ 0 ∧ m univ ≠ ∞
  · rw [normalize_eq h.1 h.2]
    exact ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]⟩
  · rw [normalize, ite_eq_right h]
    infer_instance

theorem measurable_normalize : Measurable (normalize (E := E)) := by
  classical
  have hu : Measurable fun m : Measure E => m univ := Measure.measurable_coe MeasurableSet.univ
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (hu (measurableSet_singleton 0).compl).inter (hu (measurableSet_singleton ∞).compl)
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [smul_apply, smul_eq_mul]
    exact hu.inv.mul (Measure.measurable_coe hA)

 
noncomputable def normalizedMeasure (m : Measure E) : ProbabilityMeasure E :=
  ⟨normalize m, inferInstance⟩

theorem coe_normalizedMeasure {m : Measure E} (h0 : m univ ≠ 0) (h1 : m univ ≠ ∞) :
    (normalizedMeasure m : Measure E) = (m univ)⁻¹ • m :=
  normalize_eq h0 h1

theorem measurable_normalizedMeasure : Measurable (normalizedMeasure (E := E)) :=
  measurable_normalize.subtype_mk

theorem integral_normalizedMeasure {m : Measure E} (h0 : m univ ≠ 0) (h1 : m univ ≠ ∞)
    (f : E → ℝ) : ∫ y, f y ∂(normalizedMeasure m : Measure E) = (∫ y, f y ∂m) / m.real univ := by
  rw [coe_normalizedMeasure h0 h1, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_inv_mul, Measure.real]

theorem real_normalizedMeasure {m : Measure E} (h0 : m univ ≠ 0) (h1 : m univ ≠ ∞) (A : Set E) :
    (normalizedMeasure m : Measure E).real A = m.real A / m.real univ := by
  rw [coe_normalizedMeasure h0 h1, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    div_eq_inv_mul, Measure.real, Measure.real]

end Normalize

section Blocks

variable {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]

 
noncomputable def blockSum (x : ι → ℝ × ProbabilityMeasure E) : Measure E :=
  ∑ i, scaledMeasure (x i)

theorem blockSum_apply (x : ι → ℝ × ProbabilityMeasure E) (A : Set E) :
    blockSum x A = ∑ i, scaledMeasure (x i) A := by
  rw [blockSum, FunLike.coe_sum, Finset.sum_apply]

theorem measurable_blockSum : Measurable (blockSum (E := E) (ι := ι)) :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp only [blockSum_apply]
    exact Finset.measurable_fun_sum _ fun i _ => (Measure.measurable_coe hA).comp
      (measurable_scaledMeasure.comp (measurable_pi_apply i))

instance (x : ι → ℝ × ProbabilityMeasure E) : IsFiniteMeasure (blockSum x) := by
  rw [blockSum]
  infer_instance

theorem real_blockSum {x : ι → ℝ × ProbabilityMeasure E} (hx : ∀ i, 0 < (x i).1) (A : Set E) :
    (blockSum x).real A = ∑ i, (x i).1 * ((x i).2 : Measure E).real A := by
  rw [Measure.real, blockSum_apply, ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaledMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hx i).le, Measure.real]

theorem real_blockSum_univ {x : ι → ℝ × ProbabilityMeasure E} (hx : ∀ i, 0 < (x i).1) :
    (blockSum x).real univ = ∑ i, (x i).1 := by
  rw [real_blockSum hx]
  exact Finset.sum_congr rfl fun i _ => by rw [probReal_univ, mul_one]

theorem blockSum_univ_pos [Nonempty ι] {x : ι → ℝ × ProbabilityMeasure E}
    (hx : ∀ i, 0 < (x i).1) : 0 < (blockSum x).real univ := by
  rw [real_blockSum_univ hx]
  exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

theorem blockSum_univ_ne_zero [Nonempty ι] {x : ι → ℝ × ProbabilityMeasure E}
    (hx : ∀ i, 0 < (x i).1) : blockSum x univ ≠ 0 := fun h => by
  have h1 := blockSum_univ_pos hx
  rw [Measure.real, h, ENNReal.toReal_zero] at h1
  exact lt_irrefl 0 h1

theorem integral_blockSum {x : ι → ℝ × ProbabilityMeasure E} (hx : ∀ i, 0 < (x i).1) {h : E → ℝ}
    {C : ℝ} (hh : Measurable h) (hC : ∀ y, |h y| ≤ C) :
    ∫ y, h y ∂(blockSum x) = ∑ i, gammaIntegral h (x i) := by
  rw [blockSum, integral_finsetSum_measure fun i _ =>
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ hC)]
  exact Finset.sum_congr rfl fun i _ => integral_scaledMeasure (hx i).le h



theorem integral_normalized_blockSum_le_iff [Nonempty E] [Nonempty ι]
    {x : ι → ℝ × ProbabilityMeasure E} (hx : ∀ i, 0 < (x i).1) {f : E → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (y : ℝ) :
    ∫ z, f z ∂(normalizedMeasure (blockSum x) : Measure E) ≤ y ↔
      ∑ i, gammaIntegral (fun z => f z - y) (x i) ≤ 0 := by
  have hpos := blockSum_univ_pos hx
  have hfi (p : Measure E) [IsProbabilityMeasure p] : Integrable f p :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 (i : ι) : gammaIntegral (fun z => f z - y) (x i) = gammaIntegral f (x i) - y * (x i).1 :=
    by
      rw [gammaIntegral, gammaIntegral, integral_sub (hfi _) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      ring
  rw [integral_normalizedMeasure (blockSum_univ_ne_zero hx) (measure_ne_top _ _),
    div_le_iff₀ hpos, integral_blockSum hx hf hB, real_blockSum_univ hx]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonpos]

variable {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {n : ℕ} (hn : 0 < n)

theorem div_natCast_pos (hs : 0 < s) (hn : 0 < n) : 0 < s / n :=
  div_pos hs (by exact_mod_cast hn)

 
noncomputable def blockLaw : Measure (Fin n → ℝ × ProbabilityMeasure E) :=
  Measure.pi fun _ => gammaRandomLaw (s / n) (div_natCast_pos hs hn) q

theorem isProbabilityMeasure_blockLaw : IsProbabilityMeasure (blockLaw hs q hn) := by
  have := isProbabilityMeasure_gammaRandomLaw (div_natCast_pos hs hn) q
  rw [blockLaw]
  infer_instance

theorem ae_pos_blockLaw : ∀ᵐ x ∂(blockLaw hs q hn), ∀ i, 0 < (x i).1 := by
  have := isProbabilityMeasure_gammaRandomLaw (div_natCast_pos hs hn) q
  refine ae_all_iff.2 fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin n => gammaRandomLaw (s / n) (div_natCast_pos hs hn) q)
    i).quasiMeasurePreserving.ae (ae_fst_pos_gammaRandomLaw (div_natCast_pos hs hn) q)



theorem map_cells_blockLaw {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {c : E → J} (hc : Measurable c) :
    (blockLaw hs q hn).map (fun x => ∑ i, (x i).1 • cellVector c (x i).2) =
      gammaVectorMeasure fun j => s * q.real (c ⁻¹' {j}) := by
  have hr := div_natCast_pos hs hn
  have := isProbabilityMeasure_gammaRandomLaw hr q
  have := isProbabilityMeasure_blockLaw hs q hn
  have hm : Measurable fun p : ℝ × ProbabilityMeasure E => p.1 • cellVector c p.2 :=
    measurable_fst.smul ((measurable_cellVector hc).comp measurable_snd)
  have h1 := map_sum_gammaVector (μ := blockLaw hs q hn)
    (Y := fun (i : Fin n) x => (x i).1 • cellVector c (x i).2)
    (fun i => hm.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun _ (p : ℝ × ProbabilityMeasure E) => p.1 • cellVector c p.2)
      fun _ => hm.aemeasurable)
    (α := fun _ j => s / n * q.real (c ⁻¹' {j}))
    (fun _ j => mul_nonneg hr.le measureReal_nonneg) (fun i => by
      rw [← map_cells_gammaRandomLaw hr q hc,
        ← (measurePreserving_eval (fun _ : Fin n => gammaRandomLaw (s / n) hr q) i).map_eq,
        Measure.map_map hm (measurable_pi_apply i)]
      rfl) Finset.univ
  rw [h1]
  congr 1
  funext j
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply, nsmul_eq_mul]
  field_simp



theorem map_normalizedMeasure_blockLaw [StandardBorelSpace E] [Nonempty E] :
    (blockLaw hs q hn).map (fun x => normalizedMeasure (blockSum x)) = stickLaw s hs q := by
  have := isProbabilityMeasure_blockLaw hs q hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN : Measurable fun x : Fin n → ℝ × ProbabilityMeasure E => normalizedMeasure (blockSum x) :=
    measurable_normalizedMeasure.comp measurable_blockSum
  refine law_eq_of_partitions fun I c hc => ?_
  have hm : Measurable fun p : ℝ × ProbabilityMeasure E => p.1 • cellVector c p.2 :=
    measurable_fst.smul ((measurable_cellVector hc).comp measurable_snd)
  have hsum : Measurable fun x : Fin n → ℝ × ProbabilityMeasure E =>
      ∑ i, (x i).1 • cellVector c (x i).2 :=
    Finset.measurable_fun_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  rw [map_cellVector_stickLaw hs q hc, Measure.map_map (measurable_cellVector hc) hN,
    gammaNormalizedLaw, ← map_cells_blockLaw hs q hn hc,
    Measure.map_map measurable_gammaNormalized hsum]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_blockLaw hs q hn] with x hx
  funext j
  have h1 (k : I → Bool) : (∑ i, (x i).1 • cellVector c (x i).2) k =
      (blockSum x).real (c ⁻¹' {k}) := by
    rw [real_blockSum hx, Finset.sum_apply]
    rfl
  have h2 : gammaTotal (∑ i, (x i).1 • cellVector c (x i).2) = (blockSum x).real univ := by
    rw [gammaTotal]
    simp only [h1]
    rw [sum_measureReal_preimage_singleton _ fun j _ => hc (measurableSet_singleton j)]
    simp
  change (normalizedMeasure (blockSum x) : Measure E).real (c ⁻¹' {j}) = _ / _
  rw [real_normalizedMeasure (blockSum_univ_ne_zero hx) (measure_ne_top _ _), h2]
  exact congrArg (· / _) (h1 j).symm

end Blocks

end CovarianceLoss.Intervention
