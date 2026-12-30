import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure


















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

variable {E : Type u} {J : Type v} [DecidableEq J]

 
def visits (l : ℕ → J) (j : J) (n : ℕ) : ℕ := Nat.count (fun i => l i = j) n

@[simp] theorem visits_zero (l : ℕ → J) (j : J) : visits l j 0 = 0 := Nat.count_zero _

theorem visits_succ (l : ℕ → J) (j : J) (n : ℕ) :
    visits l j (n + 1) = visits l j n + if l n = j then 1 else 0 := Nat.count_succ _ n

 
def realize (l : ℕ → J) (y : J → ℕ → E) (i : ℕ) : E := y (l i) (visits l (l i) i)

 
theorem injective_address (l : ℕ → J) :
    Function.Injective fun i : ℕ => ((l i, visits l (l i) i) : J × ℕ) := by
  intro i k h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h1] at h2
  exact Nat.count_injective (p := fun n => l n = l i) rfl h1.symm h2

variable [MeasurableSpace E]

omit [DecidableEq J] in
theorem measurable_stream_apply (j : J) (m : ℕ) : Measurable fun y : J → ℕ → E => y j m :=
  (measurable_pi_apply m).comp (measurable_pi_apply j)

theorem measurable_realize_right (l : ℕ → J) : Measurable (realize (E := E) l) :=
  Measurable.of_eval fun _ => measurable_stream_apply _ _

variable [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Countable J] in
theorem measurable_visits (j : J) (n : ℕ) : Measurable fun l : ℕ → J => visits l j n := by
  induction n with
  | zero => simp only [visits_zero, measurable_const]
  | succ n ih =>
    simp only [visits_succ]
    have h1 : MeasurableSet ((fun l : ℕ → J => l n) ⁻¹' {j}) :=
      measurable_pi_apply n (measurableSet_singleton j)
    exact ih.add (Measurable.ite h1 measurable_const measurable_const)

theorem measurable_realize :
    Measurable fun q : (ℕ → J) × (J → ℕ → E) => realize q.1 q.2 := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun q : (ℕ → J) × (J → ℕ → E) => ((q.1 i, visits q.1 (q.1 i) i), q.2) := by
    refine Measurable.prodMk (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst) ?_)
      measurable_snd
    have h2 : Measurable fun p : (ℕ → J) × J => visits p.1 p.2 i :=
      measurable_from_prod_countable_left fun j => measurable_visits j i
    exact h2.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have h3 : Measurable fun p : (J × ℕ) × (J → ℕ → E) => p.2 p.1.1 p.1.2 :=
    measurable_from_prod_countable_right fun q => measurable_stream_apply q.1 q.2
  exact h3.comp h1

section Laws

variable (κ : J → Measure E) [∀ j, IsProbabilityMeasure (κ j)]

 
noncomputable def streamLaw : Measure (J → ℕ → E) :=
  Measure.infinitePi fun j => Measure.infinitePi fun _ : ℕ => κ j

instance : IsProbabilityMeasure (streamLaw κ) := by
  unfold streamLaw
  infer_instance

omit [DecidableEq J] [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem iIndepFun_streams :
    iIndepFun (fun (p : J × ℕ) (y : J → ℕ → E) => y p.1 p.2) (streamLaw κ) :=
  iIndepFun_uncurry_infinitePi' (X := fun _ _ => id) (fun j _ => κ j) fun _ _ => measurable_id

omit [DecidableEq J] [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem map_stream (j : J) :
    (streamLaw κ).map (fun y => y j) = Measure.infinitePi fun _ : ℕ => κ j :=
  Measure.infinitePi_map_eval _ j

omit [DecidableEq J] [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem map_stream_apply (j : J) (m : ℕ) : (streamLaw κ).map (fun y => y j m) = κ j := by
  have h1 : (fun y : J → ℕ → E => y j m) = (fun z : ℕ → E => z m) ∘ fun y => y j := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply m) (measurable_pi_apply j), map_stream,
    Measure.infinitePi_map_eval]

omit [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] in


theorem map_realize_of_labels (l : ℕ → J) :
    (streamLaw κ).map (realize l) = Measure.infinitePi fun i => κ (l i) := by
  have h1 := (iIndepFun_streams κ).precomp (injective_address l)
  have h2 := h1.map_fun_eq_infinitePi_map (fun i => measurable_stream_apply (E := E) (l i)
    (visits l (l i) i))
  simp only [map_stream_apply] at h2
  exact h2

variable (ν : Measure J) [IsProbabilityMeasure ν]

omit [DecidableEq J] in
theorem lintegral_prod_labels (s : Finset ℕ) (f : ℕ → J → ℝ≥0∞) :
    ∫⁻ l, ∏ i ∈ s, f i (l i) ∂(Measure.infinitePi fun _ : ℕ => ν) =
      ∏ i ∈ s, ∫⁻ j, f i j ∂ν := by
  have h1 : iIndepFun (fun (i : ℕ) (l : ℕ → J) => f i (l i)) (Measure.infinitePi fun _ : ℕ => ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := f) fun i => measurable_of_countable _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ h1 fun i =>
    (measurable_of_countable (f i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_map (f := f i) (measurable_of_countable _) (measurable_pi_apply i),
    Measure.infinitePi_map_eval]



theorem map_realize : ((Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ)).map
    (fun q => realize q.1 q.2) =
      Measure.infinitePi fun _ : ℕ => ν.bind κ := by
  have hκ : Measurable κ := measurable_of_countable κ
  have hprob : IsProbabilityMeasure (ν.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (ae_of_all _ inferInstance)
  refine (Measure.eq_infinitePi _ fun s t ht => ?_)
  have hpi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i hi => ht i hi
  rw [Measure.map_apply measurable_realize hpi, Measure.prod_apply (measurable_realize hpi)]
  have h1 (l : ℕ → J) : streamLaw κ (Prod.mk l ⁻¹'
      ((fun q : (ℕ → J) × (J → ℕ → E) => realize q.1 q.2) ⁻¹' Set.pi (s : Set ℕ) t)) =
        ∏ i ∈ s, κ (l i) (t i) := by
    have h2 : Prod.mk l ⁻¹' ((fun q : (ℕ → J) × (J → ℕ → E) => realize q.1 q.2) ⁻¹'
        Set.pi (s : Set ℕ) t) = realize l ⁻¹' Set.pi (s : Set ℕ) t := rfl
    rw [h2, ← Measure.map_apply (measurable_realize_right l) hpi, map_realize_of_labels,
      Measure.infinitePi_pi _ ht]
  simp only [h1]
  rw [lintegral_prod_labels ν s fun i j => κ j (t i)]
  exact Finset.prod_congr rfl fun i hi => (Measure.bind_apply (ht i hi) hκ.aemeasurable).symm

end Laws

section Cells

variable [Fintype J] {cell : E → J} (hcell : Measurable cell) (P : Measure E)
  [IsProbabilityMeasure P] {ν : Measure J} (hν : ∀ j, ν {j} = P (cell ⁻¹' {j}))

include hcell hν

omit [DecidableEq J] [Countable J] in
 
theorem bind_cond_eq : ν.bind (fun j => P[|cell ⁻¹' {j}]) = P := by
  ext s hs
  have h1 : Measurable fun j => P[|cell ⁻¹' {j}] := measurable_of_countable _
  rw [Measure.bind_apply hs h1.aemeasurable, lintegral_fintype]
  conv_rhs => rw [← sum_meas_smul_cond_fiber hcell P]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hν, mul_comm]




theorem map_realize_cells [IsProbabilityMeasure ν]
    [∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}]] :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw fun j => P[|cell ⁻¹' {j}])).map
      (fun q => realize q.1 q.2) = Measure.infinitePi fun _ : ℕ => P := by
  rw [map_realize]
  simp only [bind_cond_eq hcell P hν]

end Cells

end CovarianceLoss.CellStreams
