import CovarianceLoss.Ferguson.Distribution
import CovarianceLoss.GaussianInterval.StickPartition




























open MeasureTheory ProbabilityTheory Set Function
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval
open scoped ENNReal

namespace CovarianceLoss.Ferguson

variable {E : Type*} [MeasurableSpace E] {α : Measure E} {μ : Measure (ProbabilityMeasure E)}






def IsDirichletProcess (α : Measure E) (μ : Measure (ProbabilityMeasure E)) : Prop :=
  ∀ (k : ℕ) (B : Fin k → Set E), (∀ i, MeasurableSet (B i)) → Pairwise (Disjoint on B) →
    ⋃ i, B i = univ →
      μ.map (fun (P : ProbabilityMeasure E) (i : Fin k) => (P : Measure E).real (B i)) =
        gammaNormalizedLaw fun i => α.real (B i)

 
theorem measurable_weights {k : ℕ} {B : Fin k → Set E} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable fun (P : ProbabilityMeasure E) (i : Fin k) => (P : Measure E).real (B i) :=
  measurable_pi_iff.2 fun i => measurable_cell (hB i)

 
theorem IsDirichletProcess.isProbabilityMeasure (h : IsDirichletProcess α μ) :
    IsProbabilityMeasure μ := by
  have hB : ∀ _ : Fin 1, MeasurableSet (univ : Set E) := fun _ => MeasurableSet.univ
  have h1 := h 1 (fun _ => univ) hB Subsingleton.pairwise (iUnion_const _)
  have := isProbabilityMeasure_gammaNormalizedLaw (α := fun _ : Fin 1 => α.real univ)
    fun _ => measureReal_nonneg
  have h2 := congrArg (fun ν : Measure (Fin 1 → ℝ) => ν univ) h1
  simp only [measure_univ] at h2
  rw [Measure.map_apply (measurable_weights hB) MeasurableSet.univ, preimage_univ] at h2
  exact ⟨h2⟩

 
theorem IsDirichletProcess.map_cellVector {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (h : IsDirichletProcess α μ) {c : E → J} (hc : Measurable c) :
    μ.map (cellVector c) = gammaNormalizedLaw fun j => α.real (c ⁻¹' {j}) := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hB : ∀ i, MeasurableSet (c ⁻¹' {e i}) := fun i => hc (measurableSet_singleton _)
  have hu : ⋃ i, c ⁻¹' {e i} = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨e.symm (c x), (e.apply_symm_apply _).symm⟩
  have h1 := h _ (fun i => c ⁻¹' {e i}) hB
    (fun i j hij => (disjoint_singleton.2 (e.injective.ne hij)).preimage c) hu
  have h2 := (map_gammaNormalizedLaw_comp_symm e (α := fun j => α.real (c ⁻¹' {j}))
    fun _ => measureReal_nonneg).2
  have h3 : cellVector c = (fun (w : Fin (Fintype.card J) → ℝ) j => w (e.symm j)) ∘
      fun (P : ProbabilityMeasure E) i => (P : Measure E).real (c ⁻¹' {e i}) := by
    funext P j
    simp only [comp_apply, Equiv.apply_symm_apply]
    rfl
  have hm : Measurable fun (w : Fin (Fintype.card J) → ℝ) j => w (e.symm j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [h3, ← Measure.map_map hm (measurable_weights hB), h1]
  exact h2

 
theorem exists_label_of_partition {k : ℕ} {B : Fin k → Set E} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Disjoint on B)) (hu : ⋃ i, B i = univ) :
    ∃ c : E → Fin k, Measurable c ∧ ∀ i, c ⁻¹' {i} = B i := by
  have hex : ∀ x, ∃ i, x ∈ B i := fun x => mem_iUnion.1 (hu ▸ mem_univ x)
  choose c hc using hex
  have hpre : ∀ i, c ⁻¹' {i} = B i := by
    intro i
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx' : c x = i := hx
      exact hx' ▸ hc x
    · by_contra hne
      exact disjoint_left.1 (hd hne) (hc x) hx
  refine ⟨c, measurable_to_countable' fun i => ?_, hpre⟩
  rw [hpre]
  exact hB i

 
theorem isDirichletProcess_of_cellVector
    (h : ∀ (k : ℕ) (c : E → Fin k), Measurable c →
      μ.map (cellVector c) = gammaNormalizedLaw fun j => α.real (c ⁻¹' {j})) :
    IsDirichletProcess α μ := by
  intro k B hB hd hu
  obtain ⟨c, hm, hpre⟩ := exists_label_of_partition hB hd hu
  have h1 := h k c hm
  have h2 : cellVector c =
      fun (P : ProbabilityMeasure E) (i : Fin k) => (P : Measure E).real (B i) := by
    funext P i
    change (P : Measure E).real (c ⁻¹' {i}) = _
    rw [hpre]
  rw [h2] at h1
  simp only [hpre] at h1
  exact h1



theorem isDirichletProcess_stickLaw {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    IsDirichletProcess (ENNReal.ofReal s • q) (stickLaw s hs q) := by
  refine isDirichletProcess_of_cellVector fun k c hc => ?_
  rw [map_cellVector_stickLaw hs q hc]
  congr 1
  funext j
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hs.le]



theorem IsDirichletProcess.eq [StandardBorelSpace E] [Nonempty E]
    {ν : Measure (ProbabilityMeasure E)} (hμ : IsDirichletProcess α μ)
    (hν : IsDirichletProcess α ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  exact law_eq_of_partitions fun I c hc => by rw [hμ.map_cellVector hc, hν.map_cellVector hc]

 
theorem real_univ_pos (α : Measure E) [IsFiniteMeasure α] [NeZero α] : 0 < α.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (NeZero.ne α)) (measure_ne_top α univ)

 
theorem ofReal_smul_normalized (α : Measure E) [IsFiniteMeasure α] [NeZero α] :
    ENNReal.ofReal (α.real univ) • ((α univ)⁻¹ • α) = α := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top α univ), smul_smul,
    ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (NeZero.ne α)) (measure_ne_top α univ),
    one_smul]



theorem isDirichletProcess_iff [StandardBorelSpace E] [Nonempty E] (α : Measure E)
    [IsFiniteMeasure α] [NeZero α] :
    IsDirichletProcess α μ ↔ μ = stickLaw (α.real univ) (real_univ_pos α) ((α univ)⁻¹ • α) := by
  have h := isDirichletProcess_stickLaw (real_univ_pos α) ((α univ)⁻¹ • α)
  rw [ofReal_smul_normalized] at h
  exact ⟨fun hμ => hμ.eq h, fun hμ => hμ ▸ h⟩

variable {A : Set E}

 
theorem IsDirichletProcess.map_pair (h : IsDirichletProcess α μ) (hA : MeasurableSet A) :
    μ.map (fun P : ProbabilityMeasure E => ![(P : Measure E).real A, (P : Measure E).real Aᶜ]) =
      gammaNormalizedLaw ![α.real A, α.real Aᶜ] := by
  have hB : ∀ i, MeasurableSet ((![A, Aᶜ] : Fin 2 → Set E) i) := by
    intro i
    fin_cases i
    exacts [hA, hA.compl]
  have hd : Pairwise (Disjoint on (![A, Aᶜ] : Fin 2 → Set E)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij
  have hu : ⋃ i, (![A, Aᶜ] : Fin 2 → Set E) i = univ := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_compl_iff, mem_univ, iff_true]
    exact em _
  have h1 := h 2 ![A, Aᶜ] hB hd hu
  have h2 : (fun (P : ProbabilityMeasure E) (i : Fin 2) =>
      (P : Measure E).real ((![A, Aᶜ] : Fin 2 → Set E) i)) =
        fun P : ProbabilityMeasure E => ![(P : Measure E).real A, (P : Measure E).real Aᶜ] := by
    funext P i
    fin_cases i <;> rfl
  have h3 : (fun i : Fin 2 => α.real ((![A, Aᶜ] : Fin 2 → Set E) i)) =
      ![α.real A, α.real Aᶜ] := by
    funext i
    fin_cases i <;> rfl
  rwa [h2, h3] at h1

section Proposition1

variable [IsFiniteMeasure α] [NeZero α]

 
theorem real_add_real_compl_pos (hA : MeasurableSet A) : 0 < α.real A + α.real Aᶜ := by
  rw [measureReal_compl hA, add_sub_cancel]
  exact real_univ_pos α




theorem IsDirichletProcess.map_real (h : IsDirichletProcess α μ) (hA : MeasurableSet A) :
    μ.map (fun P : ProbabilityMeasure E => (P : Measure E).real A) =
      betaMeasure0 (α.real A) (α.real Aᶜ) := by
  have hm : Measurable fun P : ProbabilityMeasure E =>
      ![(P : Measure E).real A, (P : Measure E).real Aᶜ] := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    exacts [measurable_cell hA, measurable_cell hA.compl]
  have h1 := congrArg (Measure.map fun w : Fin 2 → ℝ => w 0) (h.map_pair hA)
  rw [Measure.map_map (measurable_pi_apply 0) hm,
    map_eval_gammaNormalizedLaw_pair measureReal_nonneg measureReal_nonneg
      (real_add_real_compl_pos hA)] at h1
  exact h1



theorem IsDirichletProcess.ae_eq_zero (h : IsDirichletProcess α μ) (hA : MeasurableSet A)
    (h0 : α.real A = 0) : ∀ᵐ P : ProbabilityMeasure E ∂μ, (P : Measure E).real A = 0 := by
  have h1 := h.map_real hA
  rw [h0, betaMeasure0, ite_eq_left rfl] at h1
  have h2 : ∀ᵐ x ∂μ.map (fun P : ProbabilityMeasure E => (P : Measure E).real A), x = 0 := by
    rw [h1, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  exact (ae_map_iff (measurable_cell hA).aemeasurable (measurableSet_singleton 0)).1 h2



theorem IsDirichletProcess.ae_pos (h : IsDirichletProcess α μ) (hA : MeasurableSet A)
    (h0 : 0 < α.real A) : ∀ᵐ P : ProbabilityMeasure E ∂μ, 0 < (P : Measure E).real A := by
  have h1 := h.map_real hA
  have h2 : ∀ᵐ x ∂μ.map (fun P : ProbabilityMeasure E => (P : Measure E).real A), 0 < x := by
    rw [h1, betaMeasure0, ite_eq_right h0.ne']
    split_ifs
    · rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 one_pos
    · rw [ae_iff]
      have h3 : {x : ℝ | ¬0 < x} = Iic 0 := by
        ext x
        exact not_lt
      rw [h3]
      exact betaMeasure_Iic_eq_zero' _ _
  exact (ae_map_iff (measurable_cell hA).aemeasurable measurableSet_Ioi).1 h2

 
theorem IsDirichletProcess.integral_real (h : IsDirichletProcess α μ) (hA : MeasurableSet A) :
    ∫ P : ProbabilityMeasure E, (P : Measure E).real A ∂μ = α.real A / α.real univ := by
  have hm : Measurable fun P : ProbabilityMeasure E =>
      ![(P : Measure E).real A, (P : Measure E).real Aᶜ] := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    exacts [measurable_cell hA, measurable_cell hA.compl]
  have hα : ∀ i, 0 ≤ (![α.real A, α.real Aᶜ] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    exacts [measureReal_nonneg, measureReal_nonneg]
  have hs : ∑ i, (![α.real A, α.real Aᶜ] : Fin 2 → ℝ) i = α.real univ := by
    rw [Fin.sum_univ_two]
    change α.real A + α.real Aᶜ = _
    rw [measureReal_compl hA, add_sub_cancel]
  have h1 := integral_eval_gammaNormalizedLaw hα (by rw [hs]; exact real_univ_pos α) 0
  rw [hs, ← h.map_pair hA,
    integral_map hm.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable] at h1
  exact h1

end Proposition1

end CovarianceLoss.Ferguson
