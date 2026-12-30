import CovarianceLoss.JointPath.Trajectory
























open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.JointPath

universe u v

section Density

variable {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]



def IsKernelDensity (μ : Kernel S (T × U)) (ν : Kernel (S × T) U) : Prop :=
  ∀ s A B, MeasurableSet A → MeasurableSet B →
    μ s (A ×ˢ B) = ∫⁻ t in A, ν (s, t) B ∂(μ.fst s)

 
noncomputable def slice (μ : Kernel S (T × U)) (s : S) (B : Set U) : Measure T :=
  ((μ s).restrict (Prod.snd ⁻¹' B)).map Prod.fst

theorem slice_apply (μ : Kernel S (T × U)) (s : S) {A : Set T} (hA : MeasurableSet A)
    (B : Set U) : slice μ s B A = μ s (A ×ˢ B) := by
  rw [slice, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
    Set.prod_eq]

 
theorem slice_univ (μ : Kernel S (T × U)) (s : S) : slice μ s Set.univ = μ.fst s := by
  rw [slice, Set.preimage_univ, Measure.restrict_univ, Kernel.fst_apply]

 
theorem isKernelDensity_iff {μ : Kernel S (T × U)} [IsFiniteKernel μ] {ν : Kernel (S × T) U}
    [IsSFiniteKernel ν] : IsKernelDensity μ ν ↔ μ.fst ⊗ₖ ν = μ := by
  constructor
  · intro h
    ext s : 1
    refine (Measure.ext_prod fun {A B} hA hB => ?_).symm
    rw [Kernel.compProd_apply_prod hA hB]
    exact h s A B hA hB
  · intro h s A B hA hB
    rw [← Kernel.compProd_apply_prod hA hB, h]

 
theorem IsKernelDensity.compProd_sectR {μ : Kernel S (T × U)} [IsFiniteKernel μ]
    {ν : Kernel (S × T) U} [IsSFiniteKernel ν] (h : IsKernelDensity μ ν) (s : S) :
    μ.fst s ⊗ₘ ν.sectR s = μ s := by
  rw [← Kernel.compProd_apply_eq_compProd_sectR, isKernelDensity_iff.mp h]

 
theorem IsKernelDensity.withDensity {μ : Kernel S (T × U)} {ν : Kernel (S × T) U}
    (h : IsKernelDensity μ ν) (s : S) {B : Set U} (hB : MeasurableSet B) :
    (μ.fst s).withDensity (fun t => ν (s, t) B) = slice μ s B := by
  ext A hA
  rw [withDensity_apply _ hA, slice_apply μ s hA, h s A B hA hB]



theorem IsKernelDensity.ae_eq_rnDeriv {μ : Kernel S (T × U)} [IsFiniteKernel μ]
    {ν : Kernel (S × T) U} (h : IsKernelDensity μ ν) (s : S) {B : Set U} (hB : MeasurableSet B) :
    ∀ᵐ t ∂(μ.fst s), ν (s, t) B = (slice μ s B).rnDeriv (μ.fst s) t := by
  rw [← h.withDensity s hB]
  exact (Measure.rnDeriv_withDensity _
    ((ν.measurable_coe hB).comp measurable_prodMk_left)).symm



theorem IsKernelDensity.ae_eq [StandardBorelSpace U] {μ : Kernel S (T × U)} [IsFiniteKernel μ]
    {ν ν' : Kernel (S × T) U} [IsFiniteKernel ν] [IsFiniteKernel ν']
    (h : IsKernelDensity μ ν) (h' : IsKernelDensity μ ν') (s : S) :
    ∀ᵐ t ∂(μ.fst s), ν (s, t) = ν' (s, t) := by
  rcases isEmpty_or_nonempty U with hU | hU
  · exact ae_of_all _ fun t => by
      rw [Measure.eq_zero_of_isEmpty (ν (s, t)), Measure.eq_zero_of_isEmpty (ν' (s, t))]
  · filter_upwards [Kernel.apply_eq_measure_condKernel_of_compProd_eq (isKernelDensity_iff.mp h) s,
      Kernel.apply_eq_measure_condKernel_of_compProd_eq (isKernelDensity_iff.mp h') s]
      with t h1 h2
    rw [h1, h2]

 
theorem isKernelDensity_condKernel [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace.CountableOrCountablyGenerated S T] (μ : Kernel S (T × U))
    [IsFiniteKernel μ] : IsKernelDensity μ μ.condKernel :=
  isKernelDensity_iff.mpr (μ.disintegrate _)





theorem exists_isKernelDensity [StandardBorelSpace T] [StandardBorelSpace U]
    (μ : Kernel S (T × U)) [IsMarkovKernel μ] :
    ∃ ν : Kernel (S × T) U, IsMarkovKernel ν ∧ IsKernelDensity μ ν := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have hS : IsEmpty S := ⟨fun s => by
      have h1 : μ s Set.univ = 1 := measure_univ
      rw [Measure.eq_zero_of_isEmpty (μ s)] at h1
      simp at h1⟩
    exact ⟨0, ⟨fun z => (hS.false z.1).elim⟩, fun s => (hS.false s).elim⟩
  · exact ⟨μ.condKernel, inferInstance, isKernelDensity_condKernel μ⟩

end Density

section Chain

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]
  [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  (ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)) [∀ k, IsMarkovKernel (ρ k)]



theorem step_apply (k : ℕ) (z : Prefix H E S k) :
    step ρ k z = (ρ k).condKernel (summary k z).1 :=
  rfl



theorem compProd_condKernel (k : ℕ) (h : History H E k) :
    (ρ k).fst h ⊗ₘ (ρ k).condKernel.sectR h = ρ k h :=
  (isKernelDensity_condKernel (ρ k)).compProd_sectR h



theorem ae_eq_condKernel (k : ℕ) {ν : Kernel (History H E k × S) (E × S)} [IsFiniteKernel ν]
    (hν : IsKernelDensity (ρ k) ν) (h : History H E k) :
    ∀ᵐ m ∂((ρ k).fst h), ν (h, m) = (ρ k).condKernel (h, m) :=
  hν.ae_eq (isKernelDensity_condKernel (ρ k)) h

end Chain

end CovarianceLoss.JointPath
