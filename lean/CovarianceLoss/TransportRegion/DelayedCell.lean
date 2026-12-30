import CovarianceLoss.GaussianInterval.FreezeRule
















namespace CovarianceLoss.TransportRegion

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} {K : Kernel E E} {a : ℝ}

 
noncomputable def generatedOpinion (Q₀ : Measure E) (S : ∀ m, Kernel ((Fin m → E) × E) E)
    (a : ℝ) : ∀ m, Kernel (Fin m → E) E
  | 0 => Kernel.const _ Q₀
  | m + 1 =>
    { toFun := fun x =>
        ENNReal.ofReal (1 - (a + m + 1)⁻¹) • generatedOpinion Q₀ S a m (initHistory m x) +
          ENNReal.ofReal (a + m + 1)⁻¹ • S m (initHistory m x, x (Fin.last m))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact ((((generatedOpinion Q₀ S a m).measurable_coe hs).comp
          (measurable_initHistory m)).const_mul _).add
            ((((S m).measurable_coe hs).comp ((measurable_initHistory m).prodMk
              (measurable_pi_apply (Fin.last m)))).const_mul _) }

section Generated

variable (S : ∀ m, Kernel ((Fin m → E) × E) E)

theorem generatedOpinion_zero (x : Fin 0 → E) : generatedOpinion Q₀ S a 0 x = Q₀ := rfl

theorem generatedOpinion_succ (m : ℕ) (x : Fin (m + 1) → E) :
    generatedOpinion Q₀ S a (m + 1) x =
      ENNReal.ofReal (1 - (a + m + 1)⁻¹) • generatedOpinion Q₀ S a m (initHistory m x) +
        ENNReal.ofReal (a + m + 1)⁻¹ • S m (initHistory m x, x (Fin.last m)) :=
  rfl

theorem generatedOpinion_snoc (m : ℕ) (x : Fin m → E) (y : E) :
    generatedOpinion Q₀ S a (m + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (a + m + 1)⁻¹) • generatedOpinion Q₀ S a m x +
        ENNReal.ofReal (a + m + 1)⁻¹ • S m (x, y) := by
  rw [generatedOpinion_succ, initHistory_snoc, Fin.snoc_last]

theorem gain_mem (ha : 0 ≤ a) (m : ℕ) : 0 ≤ (a + m + 1)⁻¹ ∧ (a + m + 1)⁻¹ ≤ 1 := by
  have h : (1 : ℝ) ≤ a + m + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩

variable [IsProbabilityMeasure Q₀] [∀ m, IsMarkovKernel (S m)]

theorem isMarkovKernel_generatedOpinion (ha : 0 ≤ a) :
    ∀ m, IsMarkovKernel (generatedOpinion Q₀ S a m)
  | 0 => by
    change IsMarkovKernel (Kernel.const _ Q₀)
    infer_instance
  | m + 1 => by
    have := isMarkovKernel_generatedOpinion ha m
    obtain ⟨h0, h1⟩ := gain_mem ha m
    refine ⟨fun x => ⟨?_⟩⟩
    rw [generatedOpinion_succ]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 h1) h0, sub_add_cancel, ENNReal.ofReal_one]

 
noncomputable def ofSmoothing (ha : 0 ≤ a) (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (S : ∀ m, Kernel ((Fin m → E) × E) E) [∀ m, IsMarkovKernel (S m)]
    (hinv : ∀ m x, (S m).sectR x ∘ₘ generatedOpinion Q₀ S a m x = generatedOpinion Q₀ S a m x) :
    HarmonicRule E a where
  opinion := generatedOpinion Q₀ S a
  smoothing := S
  markov_opinion := isMarkovKernel_generatedOpinion S ha
  markov_smoothing := inferInstance
  invariant := hinv
  update m x y := generatedOpinion_snoc S m x y

end Generated

 
noncomputable def delayedSmoothing (Q₀ : Measure E) (K : Kernel E E) (n m : ℕ) :
    Kernel ((Fin m → E) × E) E :=
  if m < n then Kernel.const _ Q₀ else K.comap Prod.snd measurable_snd

theorem delayedSmoothing_of_lt {n m : ℕ} (h : m < n) :
    delayedSmoothing Q₀ K n m = Kernel.const _ Q₀ :=
  ite_eq_left h

theorem delayedSmoothing_of_le {n m : ℕ} (h : n ≤ m) :
    delayedSmoothing Q₀ K n m = K.comap Prod.snd measurable_snd :=
  ite_eq_right (not_lt.2 h)

instance isMarkovKernel_delayedSmoothing [IsProbabilityMeasure Q₀] [IsMarkovKernel K] (n m : ℕ) :
    IsMarkovKernel (delayedSmoothing Q₀ K n m) := by
  unfold delayedSmoothing
  split_ifs <;> infer_instance

theorem sectR_delayedSmoothing_of_le {n m : ℕ} (h : n ≤ m) (x : Fin m → E) :
    (delayedSmoothing Q₀ K n m).sectR x = K := by
  ext y : 1
  rw [Kernel.sectR_apply, delayedSmoothing_of_le h, Kernel.comap_apply]

theorem sectR_delayedSmoothing_of_lt {n m : ℕ} (h : m < n) (x : Fin m → E) :
    (delayedSmoothing Q₀ K n m).sectR x = Kernel.const E Q₀ := by
  ext y : 1
  rw [Kernel.sectR_apply, delayedSmoothing_of_lt h, Kernel.const_apply, Kernel.const_apply]

variable [IsProbabilityMeasure Q₀] [IsMarkovKernel K]

omit [IsProbabilityMeasure Q₀] [IsMarkovKernel K] in
 
theorem generatedOpinion_delayed_of_le (ha : 0 ≤ a) (n : ℕ) :
    ∀ m, m ≤ n → ∀ x : Fin m → E,
      generatedOpinion Q₀ (delayedSmoothing Q₀ K n) a m x = Q₀
  | 0, _, _ => rfl
  | m + 1, h, x => by
    obtain ⟨h0, h1⟩ := gain_mem ha m
    rw [generatedOpinion_succ, generatedOpinion_delayed_of_le ha n m (Nat.le_of_succ_le h),
      delayedSmoothing_of_lt (Nat.lt_of_succ_le h), Kernel.const_apply,
      HarmonicRule.ofReal_smul_add_ofReal_smul h0 h1]

omit [IsProbabilityMeasure Q₀] in
 
theorem comp_generatedOpinion_delayed (ha : 0 ≤ a) (hK : IsCellKernel Q₀ K) (n : ℕ) :
    ∀ m, n ≤ m → ∀ x : Fin m → E,
      K ∘ₘ generatedOpinion Q₀ (delayedSmoothing Q₀ K n) a m x =
        generatedOpinion Q₀ (delayedSmoothing Q₀ K n) a m x := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro x
    rw [generatedOpinion_delayed_of_le ha n n le_rfl]
    exact hK.invariant
  | succ m hm ih =>
    intro x
    rw [generatedOpinion_succ, delayedSmoothing_of_le hm, Kernel.comap_apply, Measure.comp_add,
      Measure.comp_smul, Measure.comp_smul, ih, hK.comp_apply_self]



noncomputable def delayedCell (ha : 0 < a) (hK : IsCellKernel Q₀ K) (n : ℕ) : HarmonicRule E a :=
  ofSmoothing ha.le Q₀ (delayedSmoothing Q₀ K n) fun m x => by
    rcases lt_or_ge m n with h | h
    · rw [sectR_delayedSmoothing_of_lt h, generatedOpinion_delayed_of_le ha.le n m h.le,
        Measure.const_comp, measure_univ, one_smul]
    · rw [sectR_delayedSmoothing_of_le h]
      exact comp_generatedOpinion_delayed ha.le hK n m h x

variable (ha : 0 < a) (hK : IsCellKernel Q₀ K) (n : ℕ)

 
theorem delayedCell_opinion (x : Fin n → E) : (delayedCell ha hK n).opinion n x = Q₀ :=
  generatedOpinion_delayed_of_le ha.le n n le_rfl x

theorem delayedCell_opinion_of_le {m : ℕ} (h : m ≤ n) (x : Fin m → E) :
    (delayedCell ha hK n).opinion m x = Q₀ :=
  generatedOpinion_delayed_of_le ha.le n m h x

 
theorem delayedCell_smoothing_of_lt {m : ℕ} (h : m < n) (x : Fin m → E) (y : E) :
    (delayedCell ha hK n).smoothing m (x, y) = (delayedCell ha hK n).opinion m x := by
  rw [delayedCell_opinion_of_le ha hK n h.le]
  change delayedSmoothing Q₀ K n m (x, y) = Q₀
  rw [delayedSmoothing_of_lt h, Kernel.const_apply]

 
theorem delayedCell_smoothing_of_le {m : ℕ} (h : n ≤ m) (x : Fin m → E) (y : E) :
    (delayedCell ha hK n).smoothing m (x, y) = K y := by
  change delayedSmoothing Q₀ K n m (x, y) = K y
  rw [delayedSmoothing_of_le h, Kernel.comap_apply]

 
theorem delayedCell_futureSmoothing (k : ℕ) (z : History (Fin n → E) E k) :
    ((delayedCell ha hK n).futureSmoothing n k).sectR z = K := by
  ext y : 1
  rw [Kernel.sectR_apply]
  exact delayedCell_smoothing_of_le ha hK n (Nat.le_add_right n k) _ y

 
theorem comp_delayedCell_future (k : ℕ) (z : History (Fin n → E) E k) :
    K ∘ₘ (delayedCell ha hK n).future n k z = (delayedCell ha hK n).future n k z := by
  have h := ((delayedCell ha hK n).harmonicSteps n).invariant k z
  rwa [delayedCell_futureSmoothing] at h

end CovarianceLoss.TransportRegion
