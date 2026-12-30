import CovarianceLoss.Interior.Displacement
import CovarianceLoss.Interior.HybridLaw












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E]

theorem mul_le_one_of_mem {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 := by
  nlinarith



def windowWeight (w : ∀ m, (Fin m → E) → ℝ) (n : ℕ) : ∀ k, (Fin (n + k) → E) → ℝ
  | 0, _ => 1
  | k + 1, z => windowWeight w n k (Fin.init (n := n + k) (α := fun _ => E) z) *
      w (n + k) (Fin.init (n := n + k) (α := fun _ => E) z)

variable {w : ∀ m, (Fin m → E) → ℝ} {n : ℕ}

omit [MeasurableSpace E] in
theorem windowWeight_samplePrefix (k : ℕ) (ω : ℕ → E) :
    windowWeight w n k (samplePrefix (n + k) ω) =
      ∏ j ∈ range k, w (n + j) (samplePrefix (n + j) ω) := by
  induction k with
  | zero => simp [windowWeight]
  | succ k ih =>
    rw [prod_range_succ, ← ih]
    rfl

omit [MeasurableSpace E] in
theorem windowWeight_nonneg (h0 : ∀ m z, 0 ≤ w m z) :
    ∀ (k : ℕ) (z : Fin (n + k) → E), 0 ≤ windowWeight w n k z
  | 0, _ => zero_le_one
  | k + 1, _ => mul_nonneg (windowWeight_nonneg h0 k _) (h0 _ _)

omit [MeasurableSpace E] in
theorem windowWeight_le_one (h0 : ∀ m z, 0 ≤ w m z) (h1 : ∀ m z, w m z ≤ 1) :
    ∀ (k : ℕ) (z : Fin (n + k) → E), windowWeight w n k z ≤ 1
  | 0, _ => le_rfl
  | k + 1, _ => mul_le_one_of_mem (windowWeight_le_one h0 h1 k _) (h0 _ _) (h1 _ _)

theorem measurable_init (m : ℕ) :
    Measurable fun z : Fin (m + 1) → E => (Fin.init z : Fin m → E) :=
  Measurable.of_eval fun i => measurable_pi_apply i.castSucc

theorem measurable_windowWeight (hw : ∀ m, Measurable (w m)) :
    ∀ k : ℕ, Measurable (windowWeight w n k)
  | 0 => measurable_const
  | k + 1 => ((measurable_windowWeight hw k).comp (measurable_init (n + k))).mul
      ((hw (n + k)).comp (measurable_init (n + k)))

variable {ν ρ : Measure (ℕ → E)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  {α β : ∀ m, Kernel (Fin m → E) E} [∀ m, IsMarkovKernel (α m)] [∀ m, IsMarkovKernel (β m)]

theorem norm_le_one_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ‖x‖ ≤ 1 := by
  rwa [Real.norm_of_nonneg h0]

 
theorem transfer_sq (hα : DrawsFrom ν α n) (hβ : DrawsFrom ρ β n)
    (h0 : ν.map (samplePrefix n) = ρ.map (samplePrefix n)) (hwm : ∀ m, Measurable (w m))
    (hw0 : ∀ m z, 0 ≤ w m z) (hw1 : ∀ m z, w m z ≤ 1)
    (hw : ∀ m z (G : E → ℝ), Measurable G → (∀ y, 0 ≤ G y) → (∀ y, G y ≤ 1) →
      (w m z * ∫ y, G y ∂(α m z)) ^ 2 ≤ ∫ y, G y ^ 2 ∂(β m z)) (k : ℕ) :
    ∀ F : (Fin (n + k) → E) → ℝ, Measurable F → (∀ z, 0 ≤ F z) → (∀ z, F z ≤ 1) →
      (∫ ω, windowWeight w n k (samplePrefix (n + k) ω) * F (samplePrefix (n + k) ω) ∂ν) ^ 2 ≤
        ∫ ω, F (samplePrefix (n + k) ω) ^ 2 ∂ρ := by
  induction k with
  | zero =>
    intro F hF hF0 hF1
    simp only [windowWeight, one_mul]
    have h1 : ∫ ω, F (samplePrefix n ω) ^ 2 ∂ρ = ∫ ω, F (samplePrefix n ω) ^ 2 ∂ν := by
      have h2 (μ : Measure (ℕ → E)) := integral_map (μ := μ)
        (measurable_samplePrefix n).aemeasurable (f := fun z : Fin n → E => F z ^ 2)
        (hF.pow_const 2).aestronglyMeasurable
      rw [← h2, ← h2, h0]
    refine le_of_le_of_eq (sq_integral_le_integral_sq (MemLp.of_bound
      (hF.comp (measurable_samplePrefix n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_le_one_of_mem (hF0 _) (hF1 _)))) h1.symm
  | succ k ih =>
    intro F hF hF0 hF1
    have hs : Measurable fun p : (Fin (n + k) → E) × E =>
        F (Fin.snoc (α := fun _ => E) p.1 p.2) := hF.comp (measurable_snoc (n + k))
    have hFb (z : Fin (n + k + 1) → E) : ‖F z‖ ≤ 1 := norm_le_one_of_mem (hF0 z) (hF1 z)
    set G : (Fin (n + k) → E) → ℝ := fun z =>
      w (n + k) z * ∫ y, F (Fin.snoc (α := fun _ => E) z y) ∂(α (n + k) z) with hG
    have hI0 (z : Fin (n + k) → E) :
        0 ≤ ∫ y, F (Fin.snoc (α := fun _ => E) z y) ∂(α (n + k) z) :=
      integral_nonneg fun y => hF0 _
    have hI1 (z : Fin (n + k) → E) :
        ∫ y, F (Fin.snoc (α := fun _ => E) z y) ∂(α (n + k) z) ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := α (n + k) z)
        (f := fun y => F (Fin.snoc (α := fun _ => E) z y)) (ae_of_all _ fun y => hFb _)
      rw [probReal_univ, mul_one] at h
      exact (Real.le_norm_self _).trans h
    have hGm : Measurable G := (hwm _).mul
      (hs.stronglyMeasurable.integral_kernel_prod_right' (κ := α (n + k))).measurable
    have hG0 (z : Fin (n + k) → E) : 0 ≤ G z := mul_nonneg (hw0 _ _) (hI0 z)
    have hG1 (z : Fin (n + k) → E) : G z ≤ 1 := mul_le_one_of_mem (hw1 _ _) (hI0 z) (hI1 z)
    have hW := measurable_windowWeight (n := n) hwm (k + 1)
    have h1 := hα.integral_succ (Nat.le_add_right n k)
      (g := fun z : Fin (n + k + 1) → E => windowWeight w n (k + 1) z * F z)
      (hW.mul hF).stronglyMeasurable (C := 1) fun z => norm_le_one_of_mem
        (mul_nonneg (windowWeight_nonneg hw0 _ _) (hF0 z))
        (mul_le_one_of_mem (windowWeight_le_one hw0 hw1 _ _) (hF0 z) (hF1 z))
    have h2 : ∫ ω, windowWeight w n (k + 1) (samplePrefix (n + (k + 1)) ω) *
        F (samplePrefix (n + (k + 1)) ω) ∂ν =
        ∫ ω, windowWeight w n k (samplePrefix (n + k) ω) * G (samplePrefix (n + k) ω) ∂ν := by
      refine h1.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      simp only [windowWeight, Fin.init_snoc, integral_const_mul, hG, mul_assoc]
    rw [h2]
    refine (ih G hGm hG0 hG1).trans ?_
    have h3 := hβ.integral_succ (Nat.le_add_right n k)
      (g := fun z : Fin (n + k + 1) → E => F z ^ 2) (hF.pow_const 2).stronglyMeasurable (C := 1)
      fun z => norm_le_one_of_mem (sq_nonneg _) (pow_le_one₀ (hF0 z) (hF1 z))
    refine le_of_le_of_eq ?_ h3.symm
    have hsq : StronglyMeasurable fun p : (Fin (n + k) → E) × E =>
        F (Fin.snoc (α := fun _ => E) p.1 p.2) ^ 2 := (hs.pow_const 2).stronglyMeasurable
    refine integral_mono
      (Integrable.of_bound ((hGm.pow_const 2).comp
        (measurable_samplePrefix (n + k))).aestronglyMeasurable 1
        (ae_of_all _ fun ω => norm_le_one_of_mem (sq_nonneg _) (pow_le_one₀ (hG0 _) (hG1 _))))
      (Integrable.of_bound ((hsq.integral_kernel_prod_right' (κ := β (n + k))).comp_measurable
        (measurable_samplePrefix (n + k))).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_))
      fun ω => hw _ _ _ (hs.comp measurable_prodMk_left) (fun y => hF0 _) fun y => hF1 _
    have h := norm_integral_le_of_norm_le_const (μ := β (n + k) (samplePrefix (n + k) ω))
      (f := fun y => F (Fin.snoc (α := fun _ => E) (samplePrefix (n + k) ω) y) ^ 2) (C := 1)
      (ae_of_all _ fun y => norm_le_one_of_mem (sq_nonneg _) (pow_le_one₀ (hF0 _) (hF1 _)))
    rwa [probReal_univ, mul_one] at h




theorem transfer_le (hα : DrawsFrom ν α n) (hβ : DrawsFrom ρ β n)
    (h0 : ν.map (samplePrefix n) = ρ.map (samplePrefix n)) (hwm : ∀ m, Measurable (w m))
    (hw0 : ∀ m z, 0 ≤ w m z) (hw1 : ∀ m z, w m z ≤ 1)
    (hw : ∀ m z (G : E → ℝ), Measurable G → (∀ y, 0 ≤ G y) → (∀ y, G y ≤ 1) →
      (w m z * ∫ y, G y ∂(α m z)) ^ 2 ≤ ∫ y, G y ^ 2 ∂(β m z)) (k : ℕ)
    {F : (Fin (n + k) → E) → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤ δ⁻¹ * √(∫ ω, F (samplePrefix (n + k) ω) ∂ρ) +
      ν.real {ω | ∏ j ∈ range k, w (n + j) (samplePrefix (n + j) ω) < δ} := by
  have hW := measurable_windowWeight (n := n) hwm k
  have hsm := measurable_samplePrefix (E := E) (n + k)
  have hS : MeasurableSet {ω : ℕ → E | windowWeight w n k (samplePrefix (n + k) ω) < δ} :=
    measurableSet_lt (hW.comp hsm) measurable_const
  have hi1 : Integrable (fun ω => F (samplePrefix (n + k) ω)) ν :=
    Integrable.of_bound (hF.comp hsm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_le_one_of_mem (hF0 _) (hF1 _))
  have hi2 : Integrable (fun ω => windowWeight w n k (samplePrefix (n + k) ω) *
      F (samplePrefix (n + k) ω)) ν :=
    Integrable.of_bound ((hW.mul hF).comp hsm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_le_one_of_mem
        (mul_nonneg (windowWeight_nonneg hw0 _ _) (hF0 _))
        (mul_le_one_of_mem (windowWeight_le_one hw0 hw1 _ _) (hF0 _) (hF1 _)))
  have hi3 : Integrable ({ω : ℕ → E | windowWeight w n k (samplePrefix (n + k) ω) < δ}.indicator
      fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hS
  have h1 : ∫ ω, F (samplePrefix (n + k) ω) ∂ν ≤
      ∫ ω, (δ⁻¹ * (windowWeight w n k (samplePrefix (n + k) ω) * F (samplePrefix (n + k) ω)) +
        {ω : ℕ → E | windowWeight w n k (samplePrefix (n + k) ω) < δ}.indicator
          (fun _ => (1 : ℝ)) ω) ∂ν := by
    refine integral_mono hi1 ((hi2.const_mul _).add hi3) fun ω => ?_
    by_cases hω : windowWeight w n k (samplePrefix (n + k) ω) < δ
    · rw [Set.indicator_of_mem (by exact hω)]
      have h2 : 0 ≤ δ⁻¹ * (windowWeight w n k (samplePrefix (n + k) ω) *
          F (samplePrefix (n + k) ω)) :=
        mul_nonneg (inv_nonneg.mpr hδ.le)
          (mul_nonneg (windowWeight_nonneg hw0 _ _) (hF0 _))
      linarith [hF1 (samplePrefix (n + k) ω)]
    · rw [Set.indicator_of_notMem (by exact hω), add_zero, ← mul_assoc]
      refine le_mul_of_one_le_left (hF0 _) ?_
      rw [← div_eq_inv_mul, one_le_div hδ]
      exact not_lt.mp hω
  rw [integral_add (hi2.const_mul _) hi3, integral_const_mul, integral_indicator_const _ hS,
    smul_eq_mul, mul_one] at h1
  simp only [windowWeight_samplePrefix] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
  refine Real.le_sqrt_of_sq_le ?_
  have h3 := transfer_sq hα hβ h0 hwm hw0 hw1 hw k F hF hF0 hF1
  simp only [windowWeight_samplePrefix] at h3
  refine h3.trans (integral_mono ?_ ?_ fun ω => ?_)
  · exact Integrable.of_bound ((hF.pow_const 2).comp hsm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_le_one_of_mem (sq_nonneg _) (pow_le_one₀ (hF0 _) (hF1 _)))
  · exact Integrable.of_bound (hF.comp hsm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_le_one_of_mem (hF0 _) (hF1 _))
  · exact pow_le_of_le_one (hF0 _) (hF1 _) two_ne_zero

end CovarianceLoss.Interior
