import CovarianceLoss.JointPath.Trajectory


























namespace CovarianceLoss.JointPath

open MeasureTheory ProbabilityTheory Finset Preorder

section Extension

variable {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)]

 
def segmentStep (k : ℕ) (z : ((i : Iic k) → T i) × T (k + 1)) : (i : Iic (k + 1)) → T i :=
  IicProdIoc k (k + 1) (z.1, MeasurableEquiv.piSingleton k z.2)

theorem measurable_segmentStep (k : ℕ) : Measurable (segmentStep (T := T) k) :=
  measurable_IicProdIoc.comp
    (measurable_fst.prodMk ((MeasurableEquiv.piSingleton k).measurable.comp measurable_snd))

theorem frestrictLe_succ (k : ℕ) (ω : (n : ℕ) → T n) :
    frestrictLe (k + 1) ω = segmentStep k (frestrictLe k ω, ω (k + 1)) := by
  funext i
  obtain ⟨i, hi⟩ := i
  by_cases h : i ≤ k
  · simp [segmentStep, IicProdIoc, h]
  · obtain rfl : i = k + 1 := by
      have := mem_Iic.1 hi
      omega
    simp [segmentStep, IicProdIoc, MeasurableEquiv.piSingleton]

variable (p : Measure (T 0)) (κ : (k : ℕ) → Kernel ((i : Iic k) → T i) (T (k + 1)))



def IsExtension (P : Measure ((n : ℕ) → T n)) : Prop :=
  P.map (fun ω => ω 0) = p ∧ ∀ k, HasCondDistrib (fun ω => ω (k + 1)) (frestrictLe k) (κ k) P

variable {p κ} {P P' : Measure ((n : ℕ) → T n)}

theorem isExtension_trajMeasure [IsProbabilityMeasure p] [∀ k, IsMarkovKernel (κ k)] :
    IsExtension p κ (Kernel.trajMeasure p κ) :=
  ⟨initial_marginal p κ, fun k =>
    ⟨((measurable_frestrictLe k).prodMk (measurable_pi_apply _)).aemeasurable,
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩⟩

 
theorem IsExtension.map_frestrictLe_zero (h : IsExtension p κ P) :
    P.map (frestrictLe 0) =
      p.map (MeasurableEquiv.piUnique fun i : Iic (0 : ℕ) => T i).symm := by
  let e := MeasurableEquiv.piUnique fun i : Iic (0 : ℕ) => T i
  have he : (fun ω : (n : ℕ) → T n => ω 0) = e ∘ frestrictLe 0 := rfl
  rw [← h.1, he, ← Measure.map_map e.measurable (measurable_frestrictLe 0), e.map_symm_map]



theorem IsExtension.map_frestrictLe_succ (h : IsExtension p κ P) (k : ℕ) :
    P.map (frestrictLe (k + 1)) = (P.map (frestrictLe k) ⊗ₘ κ k).map (segmentStep k) := by
  have he : (frestrictLe (k + 1) : ((n : ℕ) → T n) → _) =
      segmentStep k ∘ fun ω => (frestrictLe k ω, ω (k + 1)) := funext (frestrictLe_succ k)
  rw [he, ← Measure.map_map (measurable_segmentStep k)
    ((measurable_frestrictLe k).prodMk (measurable_pi_apply _)), (h.2 k).map_eq]

theorem IsExtension.map_frestrictLe_eq (h : IsExtension p κ P) (h' : IsExtension p κ P') (n : ℕ) :
    P.map (frestrictLe n) = P'.map (frestrictLe n) := by
  induction n with
  | zero => rw [h.map_frestrictLe_zero, h'.map_frestrictLe_zero]
  | succ k ih => rw [h.map_frestrictLe_succ, h'.map_frestrictLe_succ, ih]

 
theorem IsExtension.eq [IsFiniteMeasure P'] (h : IsExtension p κ P) (h' : IsExtension p κ P') :
    P = P' := by
  let μ := fun I : Finset ℕ => P'.map I.restrict
  have hμ : IsProjectiveMeasureFamily μ := by
    intro I J hJI
    change P'.map J.restrict = (P'.map I.restrict).map (restrict₂ hJI)
    rw [Measure.map_map (measurable_restrict₂ hJI) (measurable_restrict I)]
    rfl
  have hf (I : Finset ℕ) : IsFiniteMeasure (μ I) := by unfold μ; infer_instance
  have hl : IsProjectiveLimit P' μ := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hl
  exact (isProjectiveLimit_nat_iff hμ P).2 fun n => h.map_frestrictLe_eq h' n

theorem isExtension_iff [IsProbabilityMeasure p] [∀ k, IsMarkovKernel (κ k)] :
    IsExtension p κ P ↔ P = Kernel.trajMeasure p κ :=
  ⟨fun h => h.eq isExtension_trajMeasure, fun h => h ▸ isExtension_trajMeasure⟩



theorem IsExtension.map_frestrictLe [IsProbabilityMeasure p] [∀ k, IsMarkovKernel (κ k)]
    (h : IsExtension p κ P) (n : ℕ) :
    P.map (frestrictLe n) = Kernel.partialTraj κ 0 n ∘ₘ
      p.map (MeasurableEquiv.piUnique fun i : Iic (0 : ℕ) => T i).symm := by
  rw [isExtension_iff.1 h, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe n),
    Kernel.traj_map_frestrictLe]

variable (p κ)

 
theorem exists_isExtension [IsProbabilityMeasure p] [∀ k, IsMarkovKernel (κ k)] :
    ∃ P : Measure ((n : ℕ) → T n), IsProbabilityMeasure P ∧ IsExtension p κ P :=
  ⟨Kernel.trajMeasure p κ, inferInstance, isExtension_trajMeasure⟩

 
theorem existsUnique_isExtension [IsProbabilityMeasure p] [∀ k, IsMarkovKernel (κ k)] :
    ∃! P : Measure ((n : ℕ) → T n), IsExtension p κ P :=
  ⟨Kernel.trajMeasure p κ, isExtension_trajMeasure, fun _ h => isExtension_iff.1 h⟩

end Extension

section MonotoneClass

variable {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)] {α : Type*} [MeasurableSpace α]




theorem measurable_of_measurable_cylinders {μ : α → Measure ((n : ℕ) → T n)}
    [∀ a, IsProbabilityMeasure (μ a)]
    (h : ∀ (I : Finset ℕ) (S : Set ((i : I) → T i)), MeasurableSet S →
      Measurable fun a => μ a (cylinder I S)) : Measurable μ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun s hs => ?_
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
  exact h I S hS

 
theorem measurable_of_measurable_segments {μ : α → Measure ((n : ℕ) → T n)}
    [∀ a, IsProbabilityMeasure (μ a)]
    (h : ∀ (n : ℕ) (S : Set ((i : Iic n) → T i)), MeasurableSet S →
      Measurable fun a => μ a (frestrictLe n ⁻¹' S)) : Measurable μ := by
  refine measurable_of_measurable_cylinders fun I S hS => ?_
  have hI : I ⊆ Iic (I.sup id) := I.subset_Iic_sup_id
  have he : cylinder I S = frestrictLe (I.sup id) ⁻¹' (restrict₂ hI ⁻¹' S) := by
    ext ω
    rfl
  rw [he]
  exact h _ _ ((measurable_restrict₂ hI) hS)

end MonotoneClass

end CovarianceLoss.JointPath
