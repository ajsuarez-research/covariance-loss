import CovarianceLoss.GaussianInterval.CeilingConditions








namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E]

instance sigmaFinite_localTilt (P : Measure E) [IsProbabilityMeasure P] (g : E → ℝ) (n : ℕ)
    (h : ℝ) : SigmaFinite (localTilt P g n h) := by
  rw [localTilt, scoreTilt]
  infer_instance

instance nullSingletonClass_localTilt (P : Measure E) [NullSingletonClass P] (g : E → ℝ) (n : ℕ)
    (h : ℝ) : NullSingletonClass (localTilt P g n h) := by
  rw [localTilt, scoreTilt]
  infer_instance

 
theorem measure_pi_eq_eq_zero [MeasurableEq E] (μ : Measure E) [SigmaFinite μ]
    [NullSingletonClass μ] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin n => μ) {x | x i = x j} = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hs : MeasurableSet {p : E × (Fin n → E) | p.1 = p.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).measure_preimage
      hs.nullMeasurableSet
    refine h1.trans ((Measure.measure_prod_null hs).2 (ae_of_all _ fun t => ?_))
    refine measure_mono_null (fun y hy => ?_) (Measure.pi_hyperplane (fun _ : Fin n => μ) k t)
    exact (show t = y k from hy).symm

 
theorem ae_injective_pi [MeasurableEq E] (μ : Measure E) [SigmaFinite μ] [NullSingletonClass μ]
    (n : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), Function.Injective x := by
  have h : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun x h => absurd hij h
    · have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), x i ≠ x j := by
        rw [ae_iff]
        simpa only [ne_eq, not_not] using measure_pi_eq_eq_zero μ hij
      filter_upwards [h1] with x hx _ using hx
  filter_upwards [h] with x hx i j hxy
  by_contra hij
  exact hx i j hij hxy

 
theorem ae_injective_samplePrefix [MeasurableEq E] (P : Measure E) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ n, Function.Injective (samplePrefix n ω) := by
  refine ae_all_iff.2 fun n => ?_
  have h := ae_injective_pi P n
  rw [← map_samplePrefix P n] at h
  exact ae_of_ae_map (measurable_samplePrefix n).aemeasurable h

 
theorem ConvergesInProbability.congr_ae {P : Measure E} {X Y : ∀ n, (Fin n → E) → ℝ} {c : ℝ}
    (h : ConvergesInProbability P X c)
    (hXY : ∀ n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      X n (samplePrefix n ω) = Y n (samplePrefix n ω)) : ConvergesInProbability P Y c := by
  intro ε hε
  refine (h ε hε).congr fun n => measure_congr ?_
  filter_upwards [hXY n] with ω hω
  rw [hω]

end CovarianceLoss.GaussianInterval
