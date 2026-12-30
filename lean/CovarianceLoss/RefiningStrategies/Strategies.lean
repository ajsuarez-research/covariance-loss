import CovarianceLoss.GeneralGains.KernelRuleCases
import CovarianceLoss.RefiningStrategies.MixingSteps
import CovarianceLoss.RefiningStrategies.PathLaws


























namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Intervention CovarianceLoss.FixedKernel CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {ν : Measure E} {K : ℕ → Kernel E E}
  {q : ∀ n, (Fin n → E) → ℝ} {Q : ∀ n, Kernel (Fin n → E) E}



structure IsStrategy (ν : Measure E) (K : ℕ → Kernel E E) (q : ∀ n, (Fin n → E) → ℝ)
    (Q : ∀ n, Kernel (Fin n → E) E) : Prop where
  nonneg : ∀ n x, 0 ≤ q n x
  le_one : ∀ n x, q n x ≤ 1
  zero : ∀ x, Q 0 x = ν
  succ : ∀ n x y, Q (n + 1) (prefixStep n (x, y)) =
    ENNReal.ofReal (q n x) • Q n x + ENNReal.ofReal (1 - q n x) • K n y

section Existence

 
noncomputable def strategy (ν : Measure E) (K : ℕ → Kernel E E) {q : ∀ n, (Fin n → E) → ℝ}
    (hq : ∀ n, Measurable (q n)) : ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ ν
  | n + 1 =>
    { toFun := fun x =>
        ENNReal.ofReal (q n fun i => x i.castSucc) • strategy ν K hq n (fun i => x i.castSucc) +
          ENNReal.ofReal (1 - q n fun i => x i.castSucc) • K n (x (Fin.last n))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        simp only [add_apply, smul_apply, smul_eq_mul]
        have h1 : Measurable fun x : Fin (n + 1) → E => fun i : Fin n => x i.castSucc :=
          Measurable.of_eval fun i => measurable_pi_apply _
        exact (((hq n).comp h1).ennreal_ofReal.mul (((strategy ν K hq n).measurable_coe hs).comp
          h1)).add ((((hq n).comp h1).const_sub 1).ennreal_ofReal.mul
            (((K n).measurable_coe hs).comp (measurable_pi_apply _))) }

 
theorem isStrategy_strategy (ν : Measure E) (K : ℕ → Kernel E E) (hq : ∀ n, Measurable (q n))
    (h0 : ∀ n x, 0 ≤ q n x) (h1 : ∀ n x, q n x ≤ 1) : IsStrategy ν K q (strategy ν K hq) where
  nonneg := h0
  le_one := h1
  zero x := by rw [strategy, Kernel.const_apply]
  succ n x y := by
    have h2 : (fun i : Fin n => prefixStep n (x, y) i.castSucc) = x :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => E) y x i
    have h3 : prefixStep n (x, y) (Fin.last n) = y := Fin.snoc_last (α := fun _ => E) y x
    rw [strategy]
    change ENNReal.ofReal (q n fun i => prefixStep n (x, y) i.castSucc) •
      strategy ν K hq n (fun i => prefixStep n (x, y) i.castSucc) +
        ENNReal.ofReal (1 - q n fun i => prefixStep n (x, y) i.castSucc) •
          K n (prefixStep n (x, y) (Fin.last n)) = _
    rw [h2, h3]

end Existence

omit [MeasurableSpace E] in
theorem prefixStep_init (n : ℕ) (x : Fin (n + 1) → E) :
    prefixStep n (fun i => x i.castSucc, x (Fin.last n)) = x :=
  Fin.snoc_init_self (α := fun _ => E) x

namespace IsStrategy

 
theorem mixingSteps (h : IsStrategy ν K q Q) (ω : ℕ → E) :
    MixingSteps (fun n => q n (samplePrefix n ω)) (fun n => K n (ω n))
      fun n => Q n (samplePrefix n ω) where
  nonneg n := h.nonneg n _
  le_one n := h.le_one n _
  succ n := by
    rw [samplePrefix_succ]
    exact h.succ n (samplePrefix n ω) (ω n)



theorem induction (h : IsStrategy ν K q Q) {p : ℕ → Measure E → Prop} (h0 : p 0 ν)
    (hstep : ∀ n x y, p n (Q n x) → p (n + 1) (ENNReal.ofReal (q n x) • Q n x +
      ENNReal.ofReal (1 - q n x) • K n y)) : ∀ n x, p n (Q n x)
  | 0, x => by rwa [h.zero]
  | n + 1, x => by
    rw [← prefixStep_init n x, h.succ]
    exact hstep n _ _ (h.induction h0 hstep n _)

theorem ofReal_add_ofReal (h : IsStrategy ν K q Q) (n : ℕ) (x : Fin n → E) :
    ENNReal.ofReal (q n x) + ENNReal.ofReal (1 - q n x) = 1 := by
  rw [← ENNReal.ofReal_add (h.nonneg n x) (sub_nonneg.2 (h.le_one n x)), add_sub_cancel,
    ENNReal.ofReal_one]

theorem isMarkovKernel [IsProbabilityMeasure ν] [∀ n, IsMarkovKernel (K n)]
    (h : IsStrategy ν K q Q) (n : ℕ) : IsMarkovKernel (Q n) := by
  refine ⟨h.induction (p := fun _ m => IsProbabilityMeasure m) inferInstance
    (fun n x y _ => ⟨?_⟩) n⟩
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, h.ofReal_add_ofReal]

 
theorem absolutelyContinuous (h : IsStrategy ν K q Q) (hK : ∀ n y, K n y ≪ ν) (n : ℕ)
    (x : Fin n → E) : Q n x ≪ ν :=
  h.induction (p := fun _ m => m ≪ ν) .rfl (fun n _ y h1 => (h1.smul_left _).add_left
    ((hK n y).smul_left _)) n x

 
theorem comp_eq (h : IsStrategy ν K q Q) (hK : NestedKernels ν K) (n : ℕ) (x : Fin n → E) (m : ℕ)
    (hnm : n ≤ m) : K m ∘ₘ Q n x = Q n x := by
  refine h.induction (p := fun n l => ∀ m, n ≤ m → K m ∘ₘ l = l) (fun m _ => hK.invariant m)
    (fun n x y h1 m hm => ?_) n x m hnm
  rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul, h1 m (Nat.le_of_succ_le hm),
    hK.absorbs n m (Nat.lt_of_succ_le hm)]

variable [IsProbabilityMeasure ν] [∀ n, IsMarkovKernel (K n)] {P : Measure (ℕ → E)}
  [IsProbabilityMeasure P]

 
theorem isStationaryAt (h : IsStrategy ν K q Q) (hK : NestedKernels ν K) (n : ℕ) (x : Fin n → E) :
    IsStationaryAt Q n x := by
  have := h.isMarkovKernel
  ext A hA
  have h1 : Measurable fun y => K n y A := (K n).measurable_coe hA
  have h2 : ∫⁻ y, K n y A ∂Q n x = Q n x A := by
    rw [← Measure.bind_apply hA (K n).aemeasurable, h.comp_eq hK n x n le_rfl]
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [nextOpinion, Kernel.comap_apply, h.succ, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ h1, h2, ← add_mul, h.ofReal_add_ofReal, one_mul]



theorem isCid [MeasurableSpace.CountablyGenerated E] (h : IsStrategy ν K q Q)
    (hK : NestedKernels ν K) (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) :
    IsCid P := by
  have := h.isMarkovKernel
  exact isCid_iff_adjacent.2 fun n =>
    (adjacent_iff_stationary hP n).2 (ae_of_all _ (h.isStationaryAt hK n))




theorem mutuallySingular_polya [StandardBorelSpace E] [Nonempty E] (h : IsStrategy ν K q Q)
    (hK : ∀ n y, K n y ≪ ν) (hν : ∀ z, ν {z} = 0) {a : ℝ} (ha : 0 < a)
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) :
    P ⟂ₘ (polyaRule ν ha).workingLaw := by
  have := h.isMarkovKernel
  have : NullSingletonClass ν := ⟨hν⟩
  exact RefiningStrategies.mutuallySingular_polya ha hP (h.absolutelyContinuous hK)

end IsStrategy

section Partition

variable {J : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [IsProbabilityMeasure ν] (𝒜 : RefiningPartition ν J)

omit [IsProbabilityMeasure ν] in
theorem kernel_absolutelyContinuous (i : ℕ) (y : E) : 𝒜.kernel i y ≪ ν := by
  rw [𝒜.kernel_apply]
  exact cond_absolutelyContinuous




theorem exists_strategy_refiningPartition [StandardBorelSpace E] (hq : ∀ n, Measurable (q n))
    (h0 : ∀ n x, 0 ≤ q n x) (h1 : ∀ n x, q n x ≤ 1) :
    ∃ P : Measure (ℕ → E), IsProbabilityMeasure P ∧
      IsStrategy ν 𝒜.kernel q (strategy ν 𝒜.kernel hq) ∧
      (∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (strategy ν 𝒜.kernel hq n) P) ∧
        IsCid P := by
  have h := isStrategy_strategy ν 𝒜.kernel hq h0 h1
  have := h.isMarkovKernel
  obtain ⟨P, hP, h2⟩ := GeneralGains.exists_hasCondDistrib (strategy ν 𝒜.kernel hq)
  exact ⟨P, hP, h, h2, h.isCid 𝒜.nestedKernels h2⟩



theorem isStrategy_rule {a : ℝ} (ha : 0 < a) :
    IsStrategy ν 𝒜.kernel (fun n _ => (n + a) / (n + 1 + a)) (𝒜.rule ha).opinion where
  nonneg n _ := by positivity
  le_one n _ := by
    rw [div_le_one (by positivity)]
    linarith
  zero x := by
    change nestedOpinion ν 𝒜.kernel a 0 x = ν
    rw [nestedOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
      add_zero, div_self ha.ne', ENNReal.ofReal_one, one_smul]
  succ n x y := by
    have h1 : (n + a) / (n + 1 + a) = 1 - (a + n + 1)⁻¹ := by
      have : (0 : ℝ) < a + n + 1 := by positivity
      have : (0 : ℝ) < n + 1 + a := by positivity
      field_simp
      ring
    have h2 := (𝒜.rule ha).update n x y
    rw [𝒜.rule_smoothing] at h2
    rw [h1, sub_sub_cancel]
    exact h2

end Partition

end CovarianceLoss.RefiningStrategies
