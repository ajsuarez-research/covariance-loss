import CovarianceLoss.Ferguson.DirichletProcess
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.UrnState


























open MeasureTheory ProbabilityTheory Set Function
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval
open scoped ENNReal

namespace CovarianceLoss.Ferguson

variable {E : Type*} [MeasurableSpace E] {n : ℕ}

 
def weightsPair {m : ℕ} (A : Fin m → Set E) (C : Fin n → Set E)
    (z : ProbabilityMeasure E × (Fin n → E)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (fun i => (z.1 : Measure E).real (A i), fun j => (z.1 : Measure E).real (C j))

theorem measurable_weightsPair {m : ℕ} {A : Fin m → Set E} {C : Fin n → Set E}
    (hA : ∀ i, MeasurableSet (A i)) (hC : ∀ j, MeasurableSet (C j)) :
    Measurable (weightsPair A C) :=
  ((measurable_weights hA).comp measurable_fst).prodMk ((measurable_weights hC).comp measurable_fst)





def IsSample (ν : Measure (ProbabilityMeasure E × (Fin n → E))) : Prop :=
  ∀ (m : ℕ) (A : Fin (m + 1) → Set E) (C : Fin n → Set E), (∀ i, MeasurableSet (A i)) →
    (∀ j, MeasurableSet (C j)) →
      ν[(Prod.snd ⁻¹' Set.pi univ C).indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (weightsPair A C) inferInstance] =ᵐ[ν]
        fun z => ∏ j, (z.1 : Measure E).real (C j)

variable {ν : Measure (ProbabilityMeasure E × (Fin n → E))}

 
theorem measurable_prod_weights {C : Fin n → Set E} (hC : ∀ j, MeasurableSet (C j)) :
    Measurable fun P : ProbabilityMeasure E => ∏ j, (P : Measure E).real (C j) :=
  Finset.measurable_prod _ fun j _ => measurable_cell (hC j)




theorem IsSample.real_prod [IsFiniteMeasure ν] (hν : IsSample ν) {m : ℕ}
    {A : Fin (m + 1) → Set E} {C : Fin n → Set E} (hA : ∀ i, MeasurableSet (A i))
    (hC : ∀ j, MeasurableSet (C j)) {T : Set (Fin (m + 1) → ℝ)} (hT : MeasurableSet T) :
    ν.real (((fun (P : ProbabilityMeasure E) i => (P : Measure E).real (A i)) ⁻¹' T) ×ˢ
        Set.pi univ C) =
      ∫ P in (fun (P : ProbabilityMeasure E) i => (P : Measure E).real (A i)) ⁻¹' T,
        ∏ j, (P : Measure E).real (C j) ∂ν.map Prod.fst := by
  have hle : MeasurableSpace.comap (weightsPair A C) inferInstance ≤
      (inferInstance : MeasurableSpace (ProbabilityMeasure E × (Fin n → E))) :=
    (measurable_weightsPair hA hC).comap_le
  have hS : MeasurableSet
      (Prod.snd ⁻¹' Set.pi univ C : Set (ProbabilityMeasure E × (Fin n → E))) :=
    measurable_snd (MeasurableSet.univ_pi hC)
  have hf : Integrable ((Prod.snd ⁻¹' Set.pi univ C).indicator
      fun _ : ProbabilityMeasure E × (Fin n → E) => (1 : ℝ)) ν := (integrable_const 1).indicator hS
  have hW : MeasurableSet
      ((fun (P : ProbabilityMeasure E) i => (P : Measure E).real (A i)) ⁻¹' T) :=
    measurable_weights hA hT
  have hs : MeasurableSet[MeasurableSpace.comap (weightsPair A C) inferInstance]
      (Prod.fst ⁻¹' ((fun (P : ProbabilityMeasure E) i => (P : Measure E).real (A i)) ⁻¹' T) :
        Set (ProbabilityMeasure E × (Fin n → E))) :=
    ⟨Prod.fst ⁻¹' T, measurable_fst hT, rfl⟩
  have h1 := setIntegral_condExp hle hf hs
  rw [setIntegral_congr_ae (hle _ hs) ((hν m A C hA hC).mono fun z hz _ => hz),
    setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, ← prod_eq] at h1
  rw [setIntegral_map hW (measurable_prod_weights hC).aestronglyMeasurable
    measurable_fst.aemeasurable]
  exact h1.symm

section Kernel

variable [StandardBorelSpace E] [Nonempty E]

 
noncomputable def iidKernel (E : Type*) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (n : ℕ) : Kernel (ProbabilityMeasure E) (Fin n → E) :=
  (drawSequence E).map (samplePrefix n)

theorem iidKernel_apply (P : ProbabilityMeasure E) :
    iidKernel E n P = Measure.pi fun _ : Fin n => (P : Measure E) := by
  rw [iidKernel, Kernel.map_apply _ (measurable_samplePrefix n), drawSequence_apply,
    map_samplePrefix]

instance isMarkovKernel_iidKernel : IsMarkovKernel (iidKernel E n) :=
  Kernel.IsMarkovKernel.map _ (measurable_samplePrefix n)




theorem isSample_compProd (μ : Measure (ProbabilityMeasure E)) [IsFiniteMeasure μ] :
    IsSample (μ ⊗ₘ iidKernel E n) := by
  intro m A C hA hC
  have hle : MeasurableSpace.comap (weightsPair A C) inferInstance ≤
      (inferInstance : MeasurableSpace (ProbabilityMeasure E × (Fin n → E))) :=
    (measurable_weightsPair hA hC).comap_le
  have hS : MeasurableSet
      (Prod.snd ⁻¹' Set.pi univ C : Set (ProbabilityMeasure E × (Fin n → E))) :=
    measurable_snd (MeasurableSet.univ_pi hC)
  have hf : Integrable ((Prod.snd ⁻¹' Set.pi univ C).indicator
      fun _ : ProbabilityMeasure E × (Fin n → E) => (1 : ℝ)) (μ ⊗ₘ iidKernel E n) :=
    (integrable_const 1).indicator hS
  have hψ : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin n → ℝ) => ∏ j, p.2 j :=
    Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).comp measurable_snd
  have hφm : Measurable[MeasurableSpace.comap (weightsPair A C) inferInstance]
      fun z : ProbabilityMeasure E × (Fin n → E) => ∏ j, (z.1 : Measure E).real (C j) :=
    hψ.comp (comap_measurable (weightsPair A C))
  have hφb : ∀ z : ProbabilityMeasure E × (Fin n → E),
      ‖∏ j, (z.1 : Measure E).real (C j)‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => measureReal_nonneg)]
    exact Finset.prod_le_one₀ (fun j _ => measureReal_nonneg) fun j _ => measureReal_le_one
  have hφi : Integrable
      (fun z : ProbabilityMeasure E × (Fin n → E) => ∏ j, (z.1 : Measure E).real (C j))
      (μ ⊗ₘ iidKernel E n) :=
    (integrable_const (1 : ℝ)).mono' ((hφm.mono hle le_rfl).aestronglyMeasurable)
      (ae_of_all _ hφb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf (fun s _ _ => hφi.integrableOn)
    (fun s hs _ => ?_) hφm.aestronglyMeasurable).symm
  obtain ⟨T, hT, rfl⟩ := hs
  have hT' : MeasurableSet
      ((fun P : ProbabilityMeasure E => ((fun i => (P : Measure E).real (A i)),
        fun j => (P : Measure E).real (C j))) ⁻¹' T) :=
    ((measurable_weights hA).prodMk (measurable_weights hC)) hT
  have hpre : weightsPair A C ⁻¹' T = Prod.fst ⁻¹'
      ((fun P : ProbabilityMeasure E => ((fun i => (P : Measure E).real (A i)),
        fun j => (P : Measure E).real (C j))) ⁻¹' T) := rfl
  have hbox : ∀ P : ProbabilityMeasure E,
      (iidKernel E n P) (Set.pi univ C) = ∏ j, (P : Measure E) (C j) := by
    intro P
    rw [iidKernel_apply, Measure.pi_pi]
  have hme : Measurable fun P : ProbabilityMeasure E => ∏ j, (P : Measure E) (C j) :=
    Finset.measurable_prod _ fun j _ =>
      (Measure.measurable_coe (hC j)).comp measurable_subtypeVal
  have h1 : ((μ ⊗ₘ iidKernel E n).real
      (((fun P : ProbabilityMeasure E => ((fun i => (P : Measure E).real (A i)),
        fun j => (P : Measure E).real (C j))) ⁻¹' T) ×ˢ Set.pi univ C)) =
      ∫ P in (fun P : ProbabilityMeasure E => ((fun i => (P : Measure E).real (A i)),
        fun j => (P : Measure E).real (C j))) ⁻¹' T, ∏ j, (P : Measure E).real (C j) ∂μ := by
    rw [measureReal_def, Measure.compProd_apply_prod hT' (MeasurableSet.univ_pi hC)]
    simp only [hbox]
    rw [← integral_toReal hme.aemeasurable
      (ae_of_all _ fun P => ENNReal.prod_lt_top fun j _ => measure_lt_top _ _)]
    simp only [ENNReal.toReal_prod, measureReal_def]
  have h5 : (μ ⊗ₘ iidKernel E n).map Prod.fst = μ := Measure.fst_compProd μ (iidKernel E n)
  have h6 := setIntegral_map (μ := μ ⊗ₘ iidKernel E n) hT'
    (measurable_prod_weights hC).aestronglyMeasurable measurable_fst.aemeasurable
  rw [h5] at h6
  rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, hpre, ← prod_eq, h1]
  exact h6.symm

end Kernel

 
theorem exists_weights_of_cellVector {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c) {T : Set (J → ℝ)}
    (hT : MeasurableSet T) :
    ∃ (m : ℕ) (A : Fin (m + 1) → Set E) (T' : Set (Fin (m + 1) → ℝ)),
      (∀ i, MeasurableSet (A i)) ∧ MeasurableSet T' ∧
        cellVector c ⁻¹' T =
          (fun (P : ProbabilityMeasure E) i => (P : Measure E).real (A i)) ⁻¹' T' := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let A : Fin (Fintype.card J + 1) → Set E := fun i =>
    if h : (i : ℕ) < Fintype.card J then c ⁻¹' {e.symm ⟨i, h⟩} else univ
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    by_cases h : (i : ℕ) < Fintype.card J
    · simp only [A, h, ↓reduceDIte]
      exact hc (measurableSet_singleton _)
    · simp only [A, h, ↓reduceDIte]
      exact MeasurableSet.univ
  have hAe : ∀ j, A (e j).castSucc = c ⁻¹' {j} := by
    intro j
    have h : ((e j).castSucc : ℕ) < Fintype.card J := (e j).isLt
    simp only [A, h, ↓reduceDIte]
    congr 2
    exact e.symm_apply_apply j
  have hr : Measurable fun (w : Fin (Fintype.card J + 1) → ℝ) (j : J) => w (e j).castSucc :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  refine ⟨Fintype.card J, A, (fun (w : Fin (Fintype.card J + 1) → ℝ) (j : J) =>
    w (e j).castSucc) ⁻¹' T, hA, hr hT, ?_⟩
  ext P
  simp only [mem_preimage]
  have h : cellVector c P = fun j : J => (P : Measure E).real (A (e j).castSucc) := by
    funext j
    rw [hAe]
    rfl
  rw [h]

section Uniqueness

variable [StandardBorelSpace E] [Nonempty E]



theorem IsSample.eq_of_map_fst_eq {ν' : Measure (ProbabilityMeasure E × (Fin n → E))}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (hν : IsSample ν) (hν' : IsSample ν')
    (h : ν.map Prod.fst = ν'.map Prod.fst) : ν = ν' := by
  have key : ∀ C : Fin n → Set E, (∀ j, MeasurableSet (C j)) →
      ∀ S : Set (ProbabilityMeasure E), MeasurableSet S →
        ν (S ×ˢ Set.pi univ C) = ν' (S ×ˢ Set.pi univ C) := by
    intro C hC S hS
    have hb : MeasurableSet
        (Prod.snd ⁻¹' Set.pi univ C : Set (ProbabilityMeasure E × (Fin n → E))) :=
      measurable_snd (MeasurableSet.univ_pi hC)
    have h1 : (ν.restrict (Prod.snd ⁻¹' Set.pi univ C)).map Prod.fst =
        (ν'.restrict (Prod.snd ⁻¹' Set.pi univ C)).map Prod.fst := by
      refine law_eq_of_partitions fun I c hc => Measure.ext fun T hT => ?_
      obtain ⟨m, A, T', hA, hT', hpre⟩ := exists_weights_of_cellVector hc hT
      have hm := measurable_cellVector hc
      rw [Measure.map_apply hm hT, Measure.map_apply hm hT,
        Measure.map_apply measurable_fst (hm hT), Measure.map_apply measurable_fst (hm hT),
        Measure.restrict_apply (measurable_fst (hm hT)),
        Measure.restrict_apply (measurable_fst (hm hT)), ← prod_eq, hpre]
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
      have h2 := hν.real_prod hA hC hT'
      have h3 := hν'.real_prod hA hC hT'
      rw [h] at h2
      exact h2.trans h3.symm
    have h2 := congrArg (fun ρ : Measure (ProbabilityMeasure E) => ρ S) h1
    rwa [Measure.map_apply measurable_fst hS, Measure.map_apply measurable_fst hS,
      Measure.restrict_apply (measurable_fst hS), Measure.restrict_apply (measurable_fst hS),
      ← prod_eq] at h2
  refine Measure.ext_prod fun {S B} hS hB => ?_
  have h1 : (ν.restrict (Prod.fst ⁻¹' S)).map Prod.snd =
      (ν'.restrict (Prod.fst ⁻¹' S)).map Prod.snd := by
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨C, hC, rfl⟩
      have hC' : ∀ j, MeasurableSet (C j) := fun j => hC j (mem_univ j)
      have hb := MeasurableSet.univ_pi hC'
      rw [Measure.map_apply measurable_snd hb, Measure.map_apply measurable_snd hb,
        Measure.restrict_apply (measurable_snd hb), Measure.restrict_apply (measurable_snd hb),
        inter_comm, ← prod_eq]
      exact key C hC' S hS
    · rw [Measure.map_apply measurable_snd MeasurableSet.univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, ← Measure.map_apply measurable_fst hS,
        ← Measure.map_apply measurable_fst hS, h]
  have h2 := congrArg (fun ρ : Measure (Fin n → E) => ρ B) h1
  rwa [Measure.map_apply measurable_snd hB, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB), Measure.restrict_apply (measurable_snd hB),
    inter_comm, ← prod_eq] at h2



theorem isSample_iff [IsFiniteMeasure ν] :
    IsSample ν ↔ ν = ν.map Prod.fst ⊗ₘ iidKernel E n := by
  refine ⟨fun hν => ?_, fun hν => hν ▸ isSample_compProd _⟩
  refine hν.eq_of_map_fst_eq (isSample_compProd _) ?_
  rw [← Measure.fst, ← Measure.fst, Measure.fst_compProd]

end Uniqueness

section Dirichlet

variable {α : Measure E}



theorem isProbabilityMeasure_of_map_fst (hα : IsDirichletProcess α (ν.map Prod.fst)) :
    IsProbabilityMeasure ν := by
  have h := hα.isProbabilityMeasure.measure_univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact ⟨h⟩

variable [IsFiniteMeasure α] [NeZero α]



theorem IsSample.real_mem {ν : Measure (ProbabilityMeasure E × (Fin 1 → E))}
    (hα : IsDirichletProcess α (ν.map Prod.fst)) (hν : IsSample ν) {A : Set E}
    (hA : MeasurableSet A) : ν.real {z | z.2 0 ∈ A} = α.real A / α.real univ := by
  have := isProbabilityMeasure_of_map_fst hα
  have h1 := hν.real_prod (m := 0) (A := fun _ => A) (C := fun _ => A) (fun _ => hA)
    (fun _ => hA) MeasurableSet.univ
  rw [preimage_univ, setIntegral_univ] at h1
  have h2 : (univ : Set (ProbabilityMeasure E)) ×ˢ Set.pi univ (fun _ : Fin 1 => A) =
      {z : ProbabilityMeasure E × (Fin 1 → E) | z.2 0 ∈ A} := by
    ext z
    simp only [mem_prod, mem_univ, true_and, mem_pi, forall_const, Fin.forall_fin_one]
    rfl
  rw [h2] at h1
  simp only [Fin.prod_univ_one] at h1
  rw [h1, hα.integral_real hA]

variable [StandardBorelSpace E] [Nonempty E]





theorem IsSample.posterior (hα : IsDirichletProcess α (ν.map Prod.fst)) (hν : IsSample ν) :
    ∃ κ : Kernel (Fin n → E) (ProbabilityMeasure E), IsMarkovKernel κ ∧
      ν.map Prod.swap = ν.map Prod.snd ⊗ₘ κ ∧
        ∀ x, IsDirichletProcess (α + ∑ i, Measure.dirac (x i)) (κ x) := by
  have := isProbabilityMeasure_of_map_fst hα
  have ha := real_univ_pos α
  have hμ := (isDirichletProcess_iff α).1 hα
  have hν' : ν = stickLaw (α.real univ) ha ((α univ)⁻¹ • α) ⊗ₘ iidKernel E n := by
    rw [← hμ]
    exact isSample_iff.1 hν
  have hpos : 0 < α.real univ + n := by positivity
  refine ⟨stickKernel (α.real univ + n) hpos
    ((HarmonicRule.polyaRule ((α univ)⁻¹ • α) ha).opinion n), inferInstance, ?_, fun x => ?_⟩
  · have h1 := HarmonicRule.drawSequence_posterior ((α univ)⁻¹ • α) ha n
    have h2 : (fun p : ProbabilityMeasure E × (ℕ → E) => (samplePrefix n p.2, p.1)) =
        Prod.swap ∘ Prod.map id (samplePrefix n) := rfl
    have h3 : ν.map Prod.swap = (HarmonicRule.polyaRule ((α univ)⁻¹ • α) ha).workingLaw.map
        (samplePrefix n) ⊗ₘ stickKernel (α.real univ + n) hpos
          ((HarmonicRule.polyaRule ((α univ)⁻¹ • α) ha).opinion n) := by
      rw [← h1, h2, ← Measure.map_map measurable_swap
        (measurable_id.prodMap (measurable_samplePrefix n)),
        ← Measure.compProd_map (measurable_samplePrefix n)]
      exact congrArg (Measure.map Prod.swap) hν'
    have h4 : ν.map Prod.snd = (HarmonicRule.polyaRule ((α univ)⁻¹ • α) ha).workingLaw.map
        (samplePrefix n) := by
      have h5 : (Prod.snd : ProbabilityMeasure E × (Fin n → E) → Fin n → E) =
          Prod.fst ∘ Prod.swap := rfl
      rw [h5, ← Measure.map_map measurable_fst measurable_swap, h3, ← Measure.fst,
        Measure.fst_compProd]
    rw [h4]
    exact h3
  · rw [stickKernel_apply]
    have h1 := isDirichletProcess_stickLaw hpos
      ((HarmonicRule.polyaRule ((α univ)⁻¹ • α) ha).opinion n x)
    rwa [HarmonicRule.smul_opinion_polyaRule, ofReal_smul_normalized] at h1




theorem IsSample.ae_posterior (hα : IsDirichletProcess α (ν.map Prod.fst)) (hν : IsSample ν)
    {κ' : Kernel (Fin n → E) (ProbabilityMeasure E)} [IsFiniteKernel κ']
    (h : ν.map Prod.swap = ν.map Prod.snd ⊗ₘ κ') :
    ∀ᵐ x ∂ν.map Prod.snd, IsDirichletProcess (α + ∑ i, Measure.dirac (x i)) (κ' x) := by
  have := probabilityMeasure_standardBorel E
  have := isProbabilityMeasure_of_map_fst hα
  obtain ⟨κ, hκ, h1, h2⟩ := hν.posterior hα
  filter_upwards [Kernel.ae_eq_of_compProd_eq (h.symm.trans h1)] with x hx
  rw [hx]
  exact h2 x

end Dirichlet

end CovarianceLoss.Ferguson
