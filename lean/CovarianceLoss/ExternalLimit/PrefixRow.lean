import CovarianceLoss.GaussianInterval.PrefixMartingale











namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped Topology RealInnerProductSpace

section Row

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  [StandardBorelSpace E] [Nonempty E] {g : ∀ n, (Fin n → E) → E → ℝ} {C : ℝ}




theorem martingaleRow_centredSum
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2)
    (hC : ∀ n x y, ‖g n x y‖ ≤ C) (K : ℕ) :
    MartingaleRow (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) (centredSum P g)
      (fun k ω => nextVariance P g k (samplePrefix k ω)) (2 * C) K where
  start := (boundedMartingale_centredSum hg hC).start
  adapted k _ := (boundedMartingale_centredSum hg hC).adapted k
  adapted_variance k _ :=
    (stronglyMeasurable_nextVariance hg k).comp_measurable (comap_measurable (samplePrefix k))
  bound k _ := by
    filter_upwards [(boundedMartingale_centredSum hg hC).bound k] with ω hω
    rwa [Real.norm_eq_abs] at hω
  centred k _ := (boundedMartingale_centredSum hg hC).centred k
  variance k _ := by
    have h1 : (fun ω => (centredSum P g (k + 1) ω - centredSum P g k ω) ^ 2) = fun ω =>
        (g k (samplePrefix k ω) (ω k) - nextMean P g k (samplePrefix k ω)) ^ 2 :=
      funext fun ω => by rw [centredSum_succ_sub]
    rw [h1]
    refine (condExp_prefix_next P (g := fun x y => (g k x y - nextMean P g k x) ^ 2)
      (C := (2 * C) ^ 2) ((stronglyMeasurable_sub_nextMean hg k).pow 2) fun x y => ?_).trans
      (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_nextMean_le hC k x y) 2
    · simp only [nextVariance, Real.norm_eq_abs, sq_abs]

end Row

section Finite

variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {F : Type*} [NormedAddCommGroup F] {n : ℕ}

theorem stronglyMeasurable_comp_samplePrefix (f : (Fin n → E) → F) :
    StronglyMeasurable fun ω : ℕ → E => f (samplePrefix n ω) :=
  (StronglyMeasurable.of_discrete (f := f)).comp_measurable (measurable_samplePrefix n)

theorem stronglyMeasurable_comp_prefix_next (f : (Fin n → E) → E → F) :
    StronglyMeasurable fun ω : ℕ → E => f (samplePrefix n ω) (ω n) :=
  (StronglyMeasurable.of_discrete (f := fun z : (Fin n → E) × E => f z.1 z.2)).comp_measurable
    ((measurable_samplePrefix n).prodMk (measurable_pi_apply n))

 
theorem integrable_comp_samplePrefix (f : (Fin n → E) → F) :
    Integrable (fun ω => f (samplePrefix n ω)) (Measure.infinitePi fun _ : ℕ => P) :=
  (Integrable.of_finite (μ := (Measure.infinitePi fun _ : ℕ => P).map (samplePrefix n))
    (f := f)).comp_measurable (measurable_samplePrefix n)

 
theorem integrable_comp_prefix_next (f : (Fin n → E) → E → F) :
    Integrable (fun ω => f (samplePrefix n ω) (ω n)) (Measure.infinitePi fun _ : ℕ => P) :=
  (Integrable.of_finite
    (μ := (Measure.infinitePi fun _ : ℕ => P).map fun ω => (samplePrefix n ω, ω n))
    (f := fun z : (Fin n → E) × E => f z.1 z.2)).comp_measurable
    ((measurable_samplePrefix n).prodMk (measurable_pi_apply n))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]



theorem integral_sq_add_next_le (a : (Fin n → E) → H) (b : (Fin n → E) → E → H) {β : ℝ}
    (hb0 : ∀ x, ∫ y, b x y ∂P = 0) (hb : ∀ x y, ‖b x y‖ ≤ β) :
    ∫ ω, ‖a (samplePrefix n ω) + b (samplePrefix n ω) (ω n)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∫ ω, ‖a (samplePrefix n ω)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) + β ^ 2 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x y, ‖‖a x + b x y‖ ^ 2‖ ≤ C := by
    obtain ⟨C, hC⟩ :=
      (Set.finite_range fun z : (Fin n → E) × E => ‖‖a z.1 + b z.1 z.2‖ ^ 2‖).bddAbove
    exact ⟨C, fun x y => hC ⟨(x, y), rfl⟩⟩
  rw [integral_prefix_next P (g := fun x y => ‖a x + b x y‖ ^ 2) StronglyMeasurable.of_discrete hC]
  have h1 (x : Fin n → E) : ∫ y, ‖a x + b x y‖ ^ 2 ∂P ≤ ‖a x‖ ^ 2 + β ^ 2 := by
    have e : ∀ y, ‖a x + b x y‖ ^ 2 = ‖a x‖ ^ 2 + 2 * ⟪a x, b x y⟫ + ‖b x y‖ ^ 2 :=
      fun y => norm_add_sq_real _ _
    simp only [e]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const, integral_const_mul,
      integral_inner Integrable.of_finite, hb0, inner_zero_right]
    have h2 : ∫ y, ‖b x y‖ ^ 2 ∂P ≤ β ^ 2 := by
      calc ∫ y, ‖b x y‖ ^ 2 ∂P ≤ ∫ _, β ^ 2 ∂P :=
            integral_mono Integrable.of_finite (integrable_const _)
              fun y => pow_le_pow_left₀ (norm_nonneg _) (hb x y) 2
        _ = β ^ 2 := by simp
    simp only [probReal_univ, one_smul, mul_zero, add_zero]
    linarith
  calc ∫ ω, ∫ y, ‖a (samplePrefix n ω) + b (samplePrefix n ω) y‖ ^ 2 ∂P
        ∂(Measure.infinitePi fun _ : ℕ => P)
      ≤ ∫ ω, (‖a (samplePrefix n ω)‖ ^ 2 + β ^ 2) ∂(Measure.infinitePi fun _ : ℕ => P) :=
        integral_mono (integrable_comp_samplePrefix fun x => ∫ y, ‖a x + b x y‖ ^ 2 ∂P)
          (integrable_comp_samplePrefix fun x => ‖a x‖ ^ 2 + β ^ 2) fun ω => h1 _
    _ = ∫ ω, ‖a (samplePrefix n ω)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) + β ^ 2 := by
        rw [integral_add (integrable_comp_samplePrefix fun x => ‖a x‖ ^ 2) (integrable_const _)]
        simp

end Finite

end CovarianceLoss.ExternalLimit
