import CovarianceLoss.FixedKernel.Exchangeability
import CovarianceLoss.FixedKernel.RowDirichlet
import CovarianceLoss.GeneralGains.RegularConditional
import CovarianceLoss.SymmetricMixture.FixedPartition





















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u v

section Image

variable {E : Type u} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {S : Type v} [MeasurableSpace S] {ρ : E → S}





theorem IsUrnLaw.map_of_dirac (h : IsUrnLaw q K a P) (ha : 0 < a) (hρ : Measurable ρ)
    (hd : ∀ n, ∀ᵐ x ∂(P.map (samplePrefix n)), ∀ i : Fin n,
      (K (x i)).map ρ = Measure.dirac (ρ (x i))) :
    IsUrnLaw (q.map ρ) (Kernel.id : Kernel S S) a (P.map fun ω i => ρ (ω i)) := by
  intro n
  have hQ := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha
  have hQ' := isMarkovKernel_cellOpinion (Q₀ := q.map ρ) (K := (Kernel.id : Kernel S S)) ha
  have hω : Measurable fun (ω : ℕ → E) (i : ℕ) => ρ (ω i) :=
    Measurable.of_eval fun i => hρ.comp (measurable_pi_apply i)
  have hx : Measurable fun (x : Fin n → E) (i : Fin n) => ρ (x i) :=
    Measurable.of_eval fun i => hρ.comp (measurable_pi_apply i)
  have h1 := (h n).comp_left hρ
  have h2 : HasCondDistrib (ρ ∘ fun ω : ℕ → E => ω n) (samplePrefix n)
      ((cellOpinion (q.map ρ) (Kernel.id : Kernel S S) a n).comap
        (fun (x : Fin n → E) (i : Fin n) => ρ (x i)) hx) P := by
    refine ⟨h1.aemeasurable, ?_⟩
    rw [h1.map_eq]
    refine Measure.compProd_congr ?_
    filter_upwards [hd n] with x hx'
    rw [Kernel.map_apply _ hρ, Kernel.comap_apply, cellOpinion_apply, cellOpinion_apply]
    refine Measure.ext fun B hB => ?_
    have h3 (i : Fin n) : K (x i) (ρ ⁻¹' B) = Measure.dirac (ρ (x i)) B := by
      rw [← Measure.map_apply hρ hB, hx' i]
    rw [Measure.map_apply hρ hB]
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, Kernel.id_apply,
      Measure.map_apply hρ hB, h3]
  have h4 := h2.comp_right
  refine ⟨((measurable_samplePrefix n).prodMk (measurable_pi_apply n)).aemeasurable, ?_⟩
  rw [Measure.map_map ((measurable_samplePrefix n).prodMk (measurable_pi_apply n)) hω,
    Measure.map_map (measurable_samplePrefix n) hω]
  exact h4.map_eq

end Image

section Rows

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {q : Measure E}
  [IsProbabilityMeasure q] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {P : Measure (ℕ → E)}
  [IsProbabilityMeasure P]







theorem IsUrnLaw.rows (h : IsUrnLaw q K a P) (ha : 0 < a) (hq : K ∘ₘ q = q)
    (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) :
    IsUrnLaw (q.map (row K))
      (Kernel.id : Kernel (ProbabilityMeasure E) (ProbabilityMeasure E)) a
      (P.map fun ω i => row K (ω i)) := by
  refine h.map_of_dirac ha measurable_row fun n => ?_
  have hlaw (i : ℕ) : P.map (fun ω => ω i) = q := by
    have hs : Measurable fun (ω : ℕ → E) (k : ℕ) => ω (Equiv.swap 0 i k) :=
      Measurable.of_eval fun k => measurable_pi_apply _
    have e1 := h.map_reindex ha hq hK (Equiv.swap 0 i).injective
    have e2 : (fun ω : ℕ → E => ω i) = (fun ω => ω 0) ∘ fun ω k => ω (Equiv.swap 0 i k) := by
      funext ω
      change ω i = ω (Equiv.swap 0 i 0)
      rw [Equiv.swap_apply_left]
    rw [e2, ← Measure.map_map (measurable_pi_apply 0) hs, e1, h.map_zero ha]
  have hrow : ∀ᵐ x ∂q, ∀ᵐ y ∂K x, K y = K x := by
    obtain ⟨K', hM, hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
    have h1 := ae_row_eq hq' hK'
    have h2 : ∀ᵐ x ∂q, ∀ᵐ y ∂K x, K' y = K y := by
      have h3 : ∀ᵐ y ∂(K ∘ₘ q), K' y = K y := by
        rw [hq]
        exact hKK
      exact Measure.ae_ae_of_ae_comp h3
    filter_upwards [h1, h2, hKK] with x hx1 hx2 hx3
    rw [hx3] at hx1
    filter_upwards [hx1, hx2] with y hy1 hy2
    rw [← hy2, hy1]
  refine ae_all_iff.2 fun i => ?_
  have hi : Measurable fun z : Fin n → E => z i := measurable_pi_apply i
  refine ae_of_ae_map (f := fun z : Fin n → E => z i)
    (p := fun x => (K x).map (row K) = Measure.dirac (row K x)) hi.aemeasurable ?_
  rw [Measure.map_map hi (measurable_samplePrefix n),
    show (fun z : Fin n → E => z i) ∘ samplePrefix n = fun ω : ℕ → E => ω i from rfl, hlaw i]
  filter_upwards [hrow] with x hx
  exact map_row_eq_dirac hx




theorem IsUrnLaw.rows_of_isRegularConditional (h : IsUrnLaw q K a P) (ha : 0 < a)
    (hK : GeneralGains.IsRegularConditional q K) :
    IsUrnLaw (q.map (row K))
      (Kernel.id : Kernel (ProbabilityMeasure E) (ProbabilityMeasure E)) a
      (P.map fun ω i => row K (ω i)) :=
  h.rows ha (GeneralGains.isRegularConditional_iff.1 hK).1
    (GeneralGains.isRegularConditional_iff.1 hK).2

end Rows

end CovarianceLoss.FixedKernel

namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J} {a : ℝ}
  {R : HarmonicRule E a}

namespace SmoothsWithinCells




theorem isUrnLaw_rows_of_zero (h : SmoothsWithinCells R cell 0) (hcell : Measurable cell)
    (ha : 0 < a) [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] :
    IsUrnLaw ((R.opinion 0 (Fin.elim0 : Fin 0 → E)).map
        (row (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell)))
      (Kernel.id : Kernel (ProbabilityMeasure E) (ProbabilityMeasure E)) a
      (R.workingLaw.map fun ω i =>
        row (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell) (ω i)) :=
  (h.isUrnLaw_of_zero hcell ha).rows ha
    ((h.usesKernel_of_zero hcell ha).comp_opinion 0 Fin.elim0)
    (ae_of_all _ ((h.usesKernel_of_zero hcell ha).comp_row ha))




theorem isUrnLaw_labels_of_zero (h : SmoothsWithinCells R cell 0) (hcell : Measurable cell)
    (ha : 0 < a) [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] :
    IsUrnLaw ((R.opinion 0 (Fin.elim0 : Fin 0 → E)).map cell) (Kernel.id : Kernel J J) a
      (R.workingLaw.map fun ω i => cell (ω i)) := by
  refine (h.isUrnLaw_of_zero hcell ha).map_of_dirac ha hcell fun n => ae_of_all _ fun x i => ?_
  have hA : MeasurableSet (cell ⁻¹' {cell (x i)}) := hcell (measurableSet_singleton _)
  have h1 : cell =ᵐ[partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell (x i)]
      fun _ => cell (x i) := by
    rw [partitionKernel_apply]
    filter_upwards [ae_cond_mem hA] with y hy
    exact hy
  rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]

end SmoothsWithinCells

end CovarianceLoss.ContinuationLimit
