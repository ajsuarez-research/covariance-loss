import Mathlib.Probability.Process.HittingTime
import CovarianceLoss.ContinuationLimit.WithinCellRemainder
import CovarianceLoss.Interior.WindowMoments

















namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section OneStep

variable {E : Type*} [MeasurableSpace E] [Fintype E]

 
noncomputable def chiSquare (q r : Measure E) : ℝ :=
  ∑ y, (massVec q y - massVec r y) ^ 2 / massVec r y

theorem chiSquare_nonneg (q r : Measure E) : 0 ≤ chiSquare q r :=
  sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (massVec_nonneg r y)

 
theorem chiSquare_le {q r : Measure E} {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ y, ρ ≤ massVec r y) :
    chiSquare q r ≤ ‖massVec q - massVec r‖ ^ 2 / ρ := by
  rw [EuclideanSpace.norm_sq_eq, sum_div]
  refine sum_le_sum fun y _ => ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hρ (hr y)

variable [MeasurableSingletonClass E]

 
theorem integral_ratio_mul (q r : Measure E) [IsFiniteMeasure q] [IsFiniteMeasure r]
    (hr : ∀ y, 0 < massVec r y) (g : E → ℝ) :
    ∫ y, massVec q y / massVec r y * g y ∂r = ∫ y, g y ∂q := by
  rw [integral_eq_sum_massVec, integral_eq_sum_massVec]
  refine sum_congr rfl fun y _ => ?_
  have := (hr y).ne'
  simp only [smul_eq_mul]
  field_simp

 
theorem integral_sq_ratio (q r : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    (hr : ∀ y, 0 < massVec r y) :
    ∫ y, (massVec q y / massVec r y) ^ 2 ∂r = 1 + chiSquare q r := by
  rw [integral_eq_sum_massVec, chiSquare]
  have h1 (y : E) : massVec r y • (massVec q y / massVec r y) ^ 2 =
      massVec r y + 2 * (massVec q y - massVec r y) +
        (massVec q y - massVec r y) ^ 2 / massVec r y := by
    have := (hr y).ne'
    rw [smul_eq_mul]
    field_simp
    ring
  simp only [h1]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_massVec, sum_massVec]
  ring

end OneStep

section Exit

variable {E : Type*} {V : ∀ m, (Fin m → E) → ℝ} {n m : ℕ} {r : ℝ}

 
noncomputable def exitTime (V : ∀ m, (Fin m → E) → ℝ) (n : ℕ) (r : ℝ) (ω : ℕ → E) : WithTop ℕ :=
  Function.hittingAfter (fun i => V i (samplePrefix i ω)) (Set.Ioi r) n

theorem exitTime_le_iff {ω : ℕ → E} :
    exitTime V n r ω ≤ WithTop.some m ↔ ∃ i, n ≤ i ∧ i ≤ m ∧ r < V i (samplePrefix i ω) := by
  rw [exitTime, Function.hittingAfter_le_iff]
  simp only [Set.mem_Icc, Set.mem_Ioi, and_assoc]

theorem lt_exitTime_iff {ω : ℕ → E} :
    WithTop.some m < exitTime V n r ω ↔ ∀ i, n ≤ i → i ≤ m → V i (samplePrefix i ω) ≤ r := by
  rw [← not_le, exitTime_le_iff]
  simp only [not_exists, not_and, not_lt]

 
theorem isStoppingTime_exitTime [MeasurableSpace E] (hV : ∀ m, Measurable (V m)) (n : ℕ) (r : ℝ) :
    IsStoppingTime (prefixFiltration E) (exitTime V n r) :=
  Adapted.isStoppingTime_hittingAfter (f := prefixFiltration E)
    (u := fun i ω => V i (samplePrefix i ω))
    (fun i => (hV i).comp (comap_measurable (samplePrefix i))) measurableSet_Ioi

 
def insideUntil (V : ∀ m, (Fin m → E) → ℝ) (n : ℕ) (r : ℝ) (m : ℕ) : Set (Fin m → E) :=
  {z | ∀ i, n ≤ i → ∀ h : i ≤ m, V i (fun j => z (Fin.castLE h j)) ≤ r}

theorem samplePrefix_mem_insideUntil {ω : ℕ → E} :
    samplePrefix m ω ∈ insideUntil V n r m ↔ WithTop.some m < exitTime V n r ω := by
  rw [lt_exitTime_iff]
  rfl

theorem le_of_mem_insideUntil (hm : n ≤ m) {z : Fin m → E} (hz : z ∈ insideUntil V n r m) :
    V m z ≤ r :=
  hz m hm le_rfl

end Exit

section Product

variable {E : Type*} {ℓ : ∀ m, (Fin m → E) → E → ℝ} {n : ℕ}



def factorProduct (ℓ : ∀ m, (Fin m → E) → E → ℝ) (n : ℕ) : ∀ k, (Fin (n + k) → E) → ℝ
  | 0, _ => 1
  | k + 1, z => factorProduct ℓ n k (Fin.init (n := n + k) (α := fun _ => E) z) *
      ℓ (n + k) (Fin.init (n := n + k) (α := fun _ => E) z) (z (Fin.last (n + k)))

theorem factorProduct_samplePrefix (k : ℕ) (ω : ℕ → E) :
    factorProduct ℓ n k (samplePrefix (n + k) ω) =
      ∏ i ∈ Ico n (n + k), ℓ i (samplePrefix i ω) (ω i) := by
  induction k with
  | zero => simp [factorProduct]
  | succ k ih =>
    refine Eq.trans ?_ (prod_Ico_succ_top (Nat.le_add_right n k) _).symm
    rw [← ih]
    rfl

theorem factorProduct_snoc (k : ℕ) (z : Fin (n + k) → E) (y : E) :
    factorProduct ℓ n (k + 1) (Fin.snoc (α := fun _ => E) z y) =
      factorProduct ℓ n k z * ℓ (n + k) z y := by
  have h : (Fin.snoc (α := fun _ => E) z y : Fin (n + k + 1) → E) (Fin.last (n + k)) = y :=
    Fin.snoc_last _ _
  simp only [factorProduct, Fin.init_snoc]
  rw [h]

end Product

section Draws

variable {E : Type*} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
  {ν ρ : Measure (ℕ → E)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  {α β : ∀ m, Kernel (Fin m → E) E} [∀ m, IsMarkovKernel (α m)] [∀ m, IsMarkovKernel (β m)] {n : ℕ}

omit [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] in
theorem exists_abs_bound {X : Type*} [Finite X] (g : X → ℝ) : ∃ C, ∀ z, |g z| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun z => |g z|).bddAbove
  exact ⟨C, fun z => hC ⟨z, rfl⟩⟩

omit [IsProbabilityMeasure ν] in
 
theorem memLp_samplePrefix [IsFiniteMeasure ν] {m : ℕ} (g : (Fin m → E) → ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω => g (samplePrefix m ω)) p ν := by
  obtain ⟨C, hC⟩ := exists_abs_bound g
  exact MemLp.of_bound ((measurable_of_countable g).comp
    (measurable_samplePrefix m)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)

omit [IsProbabilityMeasure ν] in
theorem integrable_samplePrefix [IsFiniteMeasure ν] {m : ℕ} (g : (Fin m → E) → ℝ) :
    Integrable (fun ω => g (samplePrefix m ω)) ν :=
  (memLp_samplePrefix g 1).integrable le_rfl

 
theorem DrawsFrom.integral_snoc (h : DrawsFrom ν α n) (k : ℕ) (g : (Fin (n + k + 1) → E) → ℝ) :
    ∫ ω, g (samplePrefix (n + k + 1) ω) ∂ν =
      ∫ ω, ∫ y, g (Fin.snoc (α := fun _ => E) (samplePrefix (n + k) ω) y)
        ∂(α (n + k) (samplePrefix (n + k) ω)) ∂ν := by
  obtain ⟨C, hC⟩ := exists_abs_bound g
  exact h.integral_succ (Nat.le_add_right n k) (measurable_of_countable g).stronglyMeasurable hC



theorem integral_sq_factorProduct_le (h : DrawsFrom ρ β n) {ℓ : ∀ m, (Fin m → E) → E → ℝ} {χ : ℝ}
    (hχ : 0 ≤ χ) (hℓ : ∀ m, n ≤ m → ∀ z, ∫ y, ℓ m z y ^ 2 ∂(β m z) ≤ 1 + χ) (k : ℕ) :
    ∫ ω, factorProduct ℓ n k (samplePrefix (n + k) ω) ^ 2 ∂ρ ≤ (1 + χ) ^ k := by
  induction k with
  | zero => simp [factorProduct]
  | succ k ih =>
    have h1 := h.integral_snoc k fun z => factorProduct ℓ n (k + 1) z ^ 2
    have h2 (ω : ℕ → E) : ∫ y, factorProduct ℓ n (k + 1)
        (Fin.snoc (α := fun _ => E) (samplePrefix (n + k) ω) y) ^ 2
          ∂(β (n + k) (samplePrefix (n + k) ω)) =
        factorProduct ℓ n k (samplePrefix (n + k) ω) ^ 2 *
          ∫ y, ℓ (n + k) (samplePrefix (n + k) ω) y ^ 2 ∂(β (n + k) (samplePrefix (n + k) ω)) := by
      simp only [factorProduct_snoc, mul_pow, integral_const_mul]
    refine (h1.trans (integral_congr_ae (ae_of_all _ h2))).trans_le ?_
    have h3 : ∫ ω, factorProduct ℓ n k (samplePrefix (n + k) ω) ^ 2 *
        ∫ y, ℓ (n + k) (samplePrefix (n + k) ω) y ^ 2 ∂(β (n + k) (samplePrefix (n + k) ω)) ∂ρ ≤
        ∫ ω, factorProduct ℓ n k (samplePrefix (n + k) ω) ^ 2 * (1 + χ) ∂ρ :=
      integral_mono
        (integrable_samplePrefix fun z => factorProduct ℓ n k z ^ 2 *
          ∫ y, ℓ (n + k) z y ^ 2 ∂(β (n + k) z))
        (integrable_samplePrefix fun z => factorProduct ℓ n k z ^ 2 * (1 + χ))
        fun ω => mul_le_mul_of_nonneg_left (hℓ _ (Nat.le_add_right n k) _) (sq_nonneg _)
    refine h3.trans ?_
    rw [integral_mul_const, pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by linarith)

end Draws

section Likelihood

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def stepRatio (α β : ∀ m, Kernel (Fin m → E) E) (m : ℕ) (z : Fin m → E) (y : E) : ℝ :=
  massVec (α m z) y / massVec (β m z) y

 
noncomputable def likelihoodRatio (α β : ∀ m, Kernel (Fin m → E) E) (n j : ℕ) (ω : ℕ → E) : ℝ :=
  ∏ i ∈ Ico n j, stepRatio α β i (samplePrefix i ω) (ω i)

variable {α β : ∀ m, Kernel (Fin m → E) E} {n : ℕ}

theorem likelihoodRatio_self (ω : ℕ → E) : likelihoodRatio α β n n ω = 1 := by
  rw [likelihoodRatio, Ico_self, prod_empty]

theorem stepRatio_nonneg (m : ℕ) (z : Fin m → E) (y : E) : 0 ≤ stepRatio α β m z y :=
  div_nonneg (massVec_nonneg _ _) (massVec_nonneg _ _)

theorem likelihoodRatio_nonneg (j : ℕ) (ω : ℕ → E) : 0 ≤ likelihoodRatio α β n j ω :=
  prod_nonneg fun _ _ => stepRatio_nonneg _ _ _

 
theorem inv_likelihoodRatio (j : ℕ) (ω : ℕ → E) :
    (likelihoodRatio α β n j ω)⁻¹ = likelihoodRatio β α n j ω := by
  simp only [likelihoodRatio, stepRatio, ← prod_inv_distrib, inv_div]

theorem likelihoodRatio_eq_factorProduct (k : ℕ) (ω : ℕ → E) :
    likelihoodRatio α β n (n + k) ω =
      factorProduct (stepRatio α β) n k (samplePrefix (n + k) ω) :=
  (factorProduct_samplePrefix k ω).symm

open Classical in
 
noncomputable def stoppedStep (α β : ∀ m, Kernel (Fin m → E) E) (V : ∀ m, (Fin m → E) → ℝ) (n : ℕ)
    (r : ℝ) (m : ℕ) (z : Fin m → E) (y : E) : ℝ :=
  if z ∈ insideUntil V n r m then stepRatio α β m z y else 1

 
theorem stoppedProcess_likelihoodRatio {V : ∀ m, (Fin m → E) → ℝ} {r : ℝ} (k : ℕ) (ω : ℕ → E) :
    stoppedProcess (likelihoodRatio α β n) (exitTime V n r) (n + k) ω =
      factorProduct (stoppedStep α β V n r) n k (samplePrefix (n + k) ω) := by
  classical
  rw [factorProduct_samplePrefix]
  simp only [stoppedStep, samplePrefix_mem_insideUntil]
  rw [← prod_filter, stoppedProcess, likelihoodRatio]
  refine prod_congr ?_ fun _ _ => rfl
  ext i
  have hu (t : ℕ) : (WithTop.some t).untopA = t := rfl
  rcases le_total (WithTop.some (n + k)) (exitTime V n r ω) with h | h
  · rw [min_eq_left h, hu]
    simp only [mem_Ico, mem_filter]
    exact ⟨fun hi => ⟨hi, (WithTop.coe_lt_coe.2 hi.2).trans_le h⟩, fun hi => hi.1⟩
  · rw [min_eq_right h]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    rw [← ht] at h ⊢
    rw [hu]
    simp only [mem_Ico, mem_filter, WithTop.coe_lt_coe]
    have h2 := WithTop.coe_le_coe.1 h
    omega

variable [Fintype E] [MeasurableSingletonClass E]
  {ν ρ : Measure (ℕ → E)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [∀ m, IsMarkovKernel (α m)] [∀ m, IsMarkovKernel (β m)]

 
theorem integral_eq_integral_likelihoodRatio_mul (hα : DrawsFrom ν α n) (hβ : DrawsFrom ρ β n)
    (h0 : ν.map (samplePrefix n) = ρ.map (samplePrefix n))
    (hpos : ∀ m, n ≤ m → ∀ z y, 0 < massVec (β m z) y) (k : ℕ) :
    ∀ F : (Fin (n + k) → E) → ℝ, ∫ ω, F (samplePrefix (n + k) ω) ∂ν =
      ∫ ω, likelihoodRatio α β n (n + k) ω * F (samplePrefix (n + k) ω) ∂ρ := by
  simp only [likelihoodRatio_eq_factorProduct]
  induction k with
  | zero =>
    intro F
    simp only [factorProduct, one_mul]
    have h2 (μ : Measure (ℕ → E)) := integral_map (μ := μ)
      (measurable_samplePrefix n).aemeasurable (f := F)
      (measurable_of_countable F).aestronglyMeasurable
    exact (h2 ν).symm.trans ((congrArg (fun μ => ∫ z, F z ∂μ) h0).trans (h2 ρ))
  | succ k ih =>
    intro F
    refine (hα.integral_snoc k F).trans ((ih fun z => ∫ y, F (Fin.snoc (α := fun _ => E) z y)
      ∂(α (n + k) z)).trans ?_)
    refine Eq.trans ?_ (hβ.integral_snoc k fun z =>
      factorProduct (stepRatio α β) n (k + 1) z * F z).symm
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [factorProduct_snoc, mul_assoc, integral_const_mul]
    congr 1
    exact (integral_ratio_mul _ _ (hpos _ (Nat.le_add_right n k) _) _).symm

 
theorem integral_sq_stoppedProcess_le (hβ : DrawsFrom ρ β n)
    (hpos : ∀ m, n ≤ m → ∀ z y, 0 < massVec (β m z) y) {V : ∀ m, (Fin m → E) → ℝ} {r χ : ℝ}
    (hχ : 0 ≤ χ) (hstep : ∀ m, n ≤ m → ∀ z, V m z ≤ r → chiSquare (α m z) (β m z) ≤ χ) (k : ℕ) :
    ∫ ω, stoppedProcess (likelihoodRatio α β n) (exitTime V n r) (n + k) ω ^ 2 ∂ρ ≤
      (1 + χ) ^ k := by
  classical
  simp only [stoppedProcess_likelihoodRatio]
  refine integral_sq_factorProduct_le hβ hχ (fun m hm z => ?_) k
  by_cases hz : z ∈ insideUntil V n r m
  · simp only [stoppedStep, hz, ite_true, stepRatio]
    rw [integral_sq_ratio _ _ (hpos m hm z)]
    linarith [hstep m hm z (le_of_mem_insideUntil hm hz)]
  · simp only [stoppedStep, hz, ite_false, one_pow, integral_const, probReal_univ, one_smul]
    linarith



theorem integral_le_sqrt_mul_sqrt_add_exit (hα : DrawsFrom ν α n) (hβ : DrawsFrom ρ β n)
    (h0 : ν.map (samplePrefix n) = ρ.map (samplePrefix n))
    (hpos : ∀ m, n ≤ m → ∀ z y, 0 < massVec (β m z) y) {V : ∀ m, (Fin m → E) → ℝ} {r χ : ℝ}
    (hχ : 0 ≤ χ) (hstep : ∀ m, n ≤ m → ∀ z, V m z ≤ r → chiSquare (α m z) (β m z) ≤ χ) (k : ℕ)
    {F : (Fin (n + k) → E) → ℝ} {b : ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b) :
    ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
      √((1 + χ) ^ k) * √(b * ∫ ω, F (samplePrefix (n + k) ω) ∂ρ) +
        b * ν.real {ω | exitTime V n r ω ≤ WithTop.some (n + k)} := by
  classical
  set A : Set (Fin (n + k) → E) := insideUntil V n r (n + k) with hA
  set L : (Fin (n + k) → E) → ℝ := factorProduct (stoppedStep α β V n r) n k with hL
  have hL2 (ω : ℕ → E) : L (samplePrefix (n + k) ω) =
      stoppedProcess (likelihoodRatio α β n) (exitTime V n r) (n + k) ω :=
    (stoppedProcess_likelihoodRatio k ω).symm
  have hL0 (ω : ℕ → E) : 0 ≤ L (samplePrefix (n + k) ω) := by
    rw [hL2]
    exact likelihoodRatio_nonneg _ _
  have hsplit (ω : ℕ → E) : F (samplePrefix (n + k) ω) ≤
      A.indicator F (samplePrefix (n + k) ω) +
        {ω | exitTime V n r ω ≤ WithTop.some (n + k)}.indicator (fun _ => b) ω := by
    by_cases h : samplePrefix (n + k) ω ∈ A
    · have h1 : ω ∉ {ω | exitTime V n r ω ≤ WithTop.some (n + k)} :=
        not_le.2 (samplePrefix_mem_insideUntil.1 h)
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem h1, add_zero]
    · have h1 : ω ∈ {ω | exitTime V n r ω ≤ WithTop.some (n + k)} :=
        not_lt.1 fun h2 => h (samplePrefix_mem_insideUntil.2 h2)
      rw [Set.indicator_of_notMem h, Set.indicator_of_mem h1, zero_add]
      exact hFb _
  have hexit : MeasurableSet {ω : ℕ → E | exitTime V n r ω ≤ WithTop.some (n + k)} :=
    (prefixFiltration E).le _ _
      (isStoppingTime_exitTime (fun m => measurable_of_countable (V m)) n r (n + k))
  have h1 : ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
      ∫ ω, A.indicator F (samplePrefix (n + k) ω) ∂ν +
        b * ν.real {ω | exitTime V n r ω ≤ WithTop.some (n + k)} := by
    have h2 : ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
        ∫ ω, (A.indicator F (samplePrefix (n + k) ω) +
          {ω | exitTime V n r ω ≤ WithTop.some (n + k)}.indicator (fun _ => b) ω) ∂ν :=
      integral_mono (integrable_samplePrefix (ν := ν) F)
        ((integrable_samplePrefix (ν := ν) (A.indicator F)).add
          ((integrable_const b).indicator hexit)) hsplit
    rw [integral_add (integrable_samplePrefix (ν := ν) (A.indicator F))
      ((integrable_const b).indicator hexit), integral_indicator_const _ hexit, smul_eq_mul,
      mul_comm (ν.real _)] at h2
    exact h2
  refine h1.trans (add_le_add ?_ le_rfl)
  have h3 : ∫ ω, A.indicator F (samplePrefix (n + k) ω) ∂ν ≤
      ∫ ω, L (samplePrefix (n + k) ω) * F (samplePrefix (n + k) ω) ∂ρ := by
    rw [integral_eq_integral_likelihoodRatio_mul hα hβ h0 hpos k (A.indicator F)]
    simp only [likelihoodRatio_eq_factorProduct]
    refine integral_mono
      (integrable_samplePrefix fun z => factorProduct (stepRatio α β) n k z * A.indicator F z)
      (integrable_samplePrefix fun z => L z * F z) fun ω => ?_
    by_cases h : samplePrefix (n + k) ω ∈ A
    · simp only [Set.indicator_of_mem h]
      refine le_of_eq (congrArg (· * F (samplePrefix (n + k) ω)) ?_)
      rw [hL2, stoppedProcess_eq_of_le (samplePrefix_mem_insideUntil.1 h).le,
        likelihoodRatio_eq_factorProduct]
    · simp only [Set.indicator_of_notMem h, mul_zero]
      exact mul_nonneg (hL0 ω) (hF0 _)
  refine h3.trans ((ContinuationLimit.integral_mul_le_sqrt_mul_sqrt (memLp_samplePrefix L 2)
    (memLp_samplePrefix F 2)).trans ?_)
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  · simp only [hL2]
    exact integral_sq_stoppedProcess_le hβ hpos hχ hstep k
  · rw [← integral_const_mul]
    refine integral_mono (integrable_samplePrefix fun z => F z ^ 2)
      (integrable_samplePrefix fun z => b * F z) fun ω => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hFb _) (hF0 _)

end Likelihood

end CovarianceLoss.Interior
