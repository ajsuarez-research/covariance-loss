import CovarianceLoss.Interior.StoppedLikelihood
















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
  {ν μ : Measure (ℕ → E)} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {α β : ∀ m, Kernel (Fin m → E) E} [∀ m, IsMarkovKernel (α m)] [∀ m, IsMarkovKernel (β m)] {n : ℕ}



theorem integral_eq_integral_ratio_mul (hα : DrawsFrom ν α n) (hβ : DrawsFrom μ β n)
    (h0 : ν.map (samplePrefix n) = μ.map (samplePrefix n)) (k : ℕ)
    (hpos : ∀ᵐ ω ∂μ, ∀ m, n ≤ m → m < n + k → ∀ y, 0 < massVec (β m (samplePrefix m ω)) y) :
    ∀ F : (Fin (n + k) → E) → ℝ, ∫ ω, F (samplePrefix (n + k) ω) ∂ν =
      ∫ ω, likelihoodRatio α β n (n + k) ω * F (samplePrefix (n + k) ω) ∂μ := by
  simp only [likelihoodRatio_eq_factorProduct]
  induction k with
  | zero =>
    intro F
    simp only [factorProduct, one_mul]
    have h2 (μ : Measure (ℕ → E)) := integral_map (μ := μ)
      (measurable_samplePrefix n).aemeasurable (f := F)
      (measurable_of_countable F).aestronglyMeasurable
    exact (h2 ν).symm.trans ((congrArg (fun μ => ∫ z, F z ∂μ) h0).trans (h2 μ))
  | succ k ih =>
    intro F
    refine (hα.integral_snoc k F).trans ((ih (hpos.mono fun ω h m hm hk => h m hm (by omega))
      fun z => ∫ y, F (Fin.snoc (α := fun _ => E) z y) ∂(α (n + k) z)).trans ?_)
    refine Eq.trans ?_ (hβ.integral_snoc k fun z =>
      factorProduct (stepRatio α β) n (k + 1) z * F z).symm
    refine integral_congr_ae (hpos.mono fun ω hω => ?_)
    simp only [factorProduct_snoc, mul_assoc, integral_const_mul]
    congr 1
    exact (integral_ratio_mul _ _ (hω _ (Nat.le_add_right n k) (by omega)) _).symm

variable {V : ∀ m, (Fin m → E) → ℝ} {ρ : ℝ}

 
theorem integral_sq_ratio_mul_exp_le (q r : Measure E) [IsProbabilityMeasure q]
    [IsProbabilityMeasure r] (hr : ∀ y, 0 < massVec r y) {v : ℝ} (hv : chiSquare q r ≤ v) :
    ∫ y, (massVec q y / massVec r y) ^ 2 * Real.exp (-v) ∂r ≤ 1 := by
  rw [integral_mul_const, integral_sq_ratio q r hr]
  calc (1 + chiSquare q r) * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp v]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

 
theorem integral_sq_ratio_mul_exp_sum_le (hβ : DrawsFrom μ β n) (k : ℕ)
    (h : ∀ᵐ ω ∂μ, ∀ m, n ≤ m → m < n + k → (∀ y, 0 < massVec (β m (samplePrefix m ω)) y) ∧
      chiSquare (α m (samplePrefix m ω)) (β m (samplePrefix m ω)) ≤ V m (samplePrefix m ω) / ρ) :
    ∫ ω, likelihoodRatio α β n (n + k) ω ^ 2 *
      Real.exp (-(1 / ρ * ∑ i ∈ Ico n (n + k), V i (samplePrefix i ω))) ∂μ ≤ 1 := by
  set ℓ : ∀ m, (Fin m → E) → E → ℝ := fun m z y =>
    stepRatio α β m z y ^ 2 * Real.exp (-(V m z / ρ)) with hℓ
  have hprod (k : ℕ) (ω : ℕ → E) : likelihoodRatio α β n (n + k) ω ^ 2 *
      Real.exp (-(1 / ρ * ∑ i ∈ Ico n (n + k), V i (samplePrefix i ω))) =
        factorProduct ℓ n k (samplePrefix (n + k) ω) := by
    rw [factorProduct_samplePrefix]
    simp only [hℓ]
    rw [prod_mul_distrib, prod_pow, ← Real.exp_sum, sum_neg_distrib, mul_sum]
    congr 3
    exact sum_congr rfl fun i _ => by ring
  simp only [hprod]
  induction k with
  | zero => simp [factorProduct]
  | succ k ih =>
    have h1 := hβ.integral_snoc k (factorProduct ℓ n (k + 1))
    refine h1.trans_le (le_trans ?_ (ih (h.mono fun ω h m hm hk => h m hm (by omega))))
    simp only [factorProduct_snoc, integral_const_mul]
    refine integral_mono_ae
      (integrable_samplePrefix fun z => factorProduct ℓ n k z * ∫ y, ℓ (n + k) z y ∂(β (n + k) z))
      (integrable_samplePrefix (factorProduct ℓ n k)) (h.mono fun ω hω => ?_)
    have h2 := hω (n + k) (Nat.le_add_right n k) (by omega)
    refine mul_le_of_le_one_right ?_ (integral_sq_ratio_mul_exp_le _ _ h2.1 h2.2)
    rw [← hprod]
    positivity



theorem integral_le_exp_mul_sqrt_add (hα : DrawsFrom ν α n) (hβ : DrawsFrom μ β n)
    (h0 : ν.map (samplePrefix n) = μ.map (samplePrefix n)) (hρ : 0 < ρ)
    (hV0 : ∀ m z, 0 ≤ V m z) (k : ℕ)
    (h : ∀ᵐ ω ∂μ, ∀ m, n ≤ m → m < n + k → (∀ y, 0 < massVec (β m (samplePrefix m ω)) y) ∧
      chiSquare (α m (samplePrefix m ω)) (β m (samplePrefix m ω)) ≤ V m (samplePrefix m ω) / ρ)
    {F : (Fin (n + k) → E) → ℝ} {b M : ℝ} (hb : 0 ≤ b) (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b)
    (hM : 0 < M) :
    ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
      Real.exp (M / (2 * ρ)) * √(b * ∫ ω, F (samplePrefix (n + k) ω) ∂μ) +
        b * ((∫ ω, ∑ i ∈ Ico n (n + k), V i (samplePrefix i ω) ∂ν) / M) := by
  classical
   
  set S : (ℕ → E) → ℝ := fun ω => ∑ i ∈ Ico n (n + k), V i (samplePrefix i ω) with hS
  set s : (Fin (n + k) → E) → ℝ := fun z =>
    ∑ j : Fin k, V (n + j) fun i => z (Fin.castLE (Nat.add_le_add_left j.2.le n) i) with hs
  have hsS (ω : ℕ → E) : s (samplePrefix (n + k) ω) = S ω := by
    simp only [hS]
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range fun j => V (n + j) (samplePrefix (n + j) ω)]
    rfl
  have hS0 (ω : ℕ → E) : 0 ≤ S ω := sum_nonneg fun i _ => hV0 _ _
  have hSi : Integrable S ν := (integrable_samplePrefix (ν := ν) s).congr (ae_of_all _ hsS)
  set A : Set (Fin (n + k) → E) := {z | s z ≤ M} with hA
  set Λ : (Fin (n + k) → E) → ℝ := factorProduct (stepRatio α β) n k with hΛ
  have hΛL (ω : ℕ → E) : Λ (samplePrefix (n + k) ω) = likelihoodRatio α β n (n + k) ω :=
    (likelihoodRatio_eq_factorProduct k ω).symm
  have hB : MeasurableSet {ω : ℕ → E | M ≤ S ω} := by
    have h1 : {ω : ℕ → E | M ≤ S ω} = samplePrefix (n + k) ⁻¹' {z | M ≤ s z} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hsS]
    rw [h1]
    exact measurable_samplePrefix _ (Set.toFinite _).measurableSet
   
  have h1 : ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
      ∫ ω, A.indicator F (samplePrefix (n + k) ω) ∂ν + b * ν.real {ω | M ≤ S ω} := by
    have h2 : ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
        ∫ ω, (A.indicator F (samplePrefix (n + k) ω) +
          {ω | M ≤ S ω}.indicator (fun _ => b) ω) ∂ν := by
      refine integral_mono (integrable_samplePrefix (ν := ν) F)
        ((integrable_samplePrefix (ν := ν) (A.indicator F)).add ((integrable_const b).indicator hB))
        fun ω => ?_
      by_cases hω : samplePrefix (n + k) ω ∈ A
      · simp only [Set.indicator_of_mem hω]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hb) ω)
      · have h3 : ω ∈ {ω | M ≤ S ω} := by
          rw [hA, Set.mem_ofPred_eq, hsS, not_le] at hω
          exact hω.le
        simp only [Set.indicator_of_notMem hω, Set.indicator_of_mem h3, zero_add]
        exact hFb _
    rw [integral_add (integrable_samplePrefix (ν := ν) (A.indicator F))
      ((integrable_const b).indicator hB), integral_indicator_const _ hB, smul_eq_mul,
      mul_comm (ν.real _)] at h2
    exact h2
   
  have h2 : ν.real {ω | M ≤ S ω} ≤ (∫ ω, S ω ∂ν) / M := by
    rw [le_div_iff₀ hM, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS0) hSi M
  refine h1.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left h2 hb))
   
  rw [integral_eq_integral_ratio_mul hα hβ h0 k (h.mono fun ω hω m hm hk => (hω m hm hk).1)
    (A.indicator F)]
  have h3 : ∫ ω, likelihoodRatio α β n (n + k) ω * A.indicator F (samplePrefix (n + k) ω) ∂μ ≤
      Real.exp (M / (2 * ρ)) * ∫ ω, Λ (samplePrefix (n + k) ω) *
        Real.exp (-(s (samplePrefix (n + k) ω) / (2 * ρ))) * F (samplePrefix (n + k) ω) ∂μ := by
    rw [← integral_const_mul]
    simp only [← hΛL]
    refine integral_mono (integrable_samplePrefix fun z => Λ z * A.indicator F z)
      (integrable_samplePrefix fun z => Real.exp (M / (2 * ρ)) *
        (Λ z * Real.exp (-(s z / (2 * ρ))) * F z)) fun ω => ?_
    have hΛ0 : 0 ≤ Λ (samplePrefix (n + k) ω) := by
      rw [hΛL]
      exact likelihoodRatio_nonneg _ _
    by_cases hω : samplePrefix (n + k) ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      have h4 : 1 ≤ Real.exp (M / (2 * ρ)) *
          Real.exp (-(s (samplePrefix (n + k) ω) / (2 * ρ))) := by
        rw [← Real.exp_add, Real.one_le_exp_iff, ← sub_eq_add_neg, ← sub_div]
        exact div_nonneg (sub_nonneg.2 hω) (by positivity)
      calc Λ (samplePrefix (n + k) ω) * F (samplePrefix (n + k) ω)
          ≤ (Real.exp (M / (2 * ρ)) * Real.exp (-(s (samplePrefix (n + k) ω) / (2 * ρ)))) *
              (Λ (samplePrefix (n + k) ω) * F (samplePrefix (n + k) ω)) :=
            le_mul_of_one_le_left (mul_nonneg hΛ0 (hF0 _)) h4
        _ = _ := by ring
    · simp only [Set.indicator_of_notMem hω, mul_zero]
      have := hF0 (samplePrefix (n + k) ω)
      positivity
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (ContinuationLimit.integral_mul_le_sqrt_mul_sqrt
    (memLp_samplePrefix (fun z => Λ z * Real.exp (-(s z / (2 * ρ)))) 2)
    (memLp_samplePrefix F 2)).trans ?_
  have h4 : ∫ ω, (Λ (samplePrefix (n + k) ω) *
      Real.exp (-(s (samplePrefix (n + k) ω) / (2 * ρ)))) ^ 2 ∂μ ≤ 1 := by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_)))
      (integral_sq_ratio_mul_exp_sum_le (α := α) (V := V) (ρ := ρ) hβ k h)
    simp only [hΛL, hsS, mul_pow]
    rw [← Real.exp_natCast_mul]
    congr 2
    simp only [hS]
    field_simp
    push_cast
    ring
  have h5 : ∫ ω, F (samplePrefix (n + k) ω) ^ 2 ∂μ ≤ b * ∫ ω, F (samplePrefix (n + k) ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_samplePrefix fun z => F z ^ 2)
      (integrable_samplePrefix fun z => b * F z) fun ω => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hFb _) (hF0 _)
  calc _ ≤ √1 * √(b * ∫ ω, F (samplePrefix (n + k) ω) ∂μ) :=
        mul_le_mul (Real.sqrt_le_sqrt h4) (Real.sqrt_le_sqrt h5) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_one, one_mul]

end CovarianceLoss.PrintedSteps
