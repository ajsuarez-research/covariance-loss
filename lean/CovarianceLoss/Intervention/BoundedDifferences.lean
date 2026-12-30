import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Interior.HybridLaw
import Mathlib.Probability.Moments.SubGaussian













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset
open CovarianceLoss.GaussianInterval
open scoped NNReal

variable {E : Type*} [MeasurableSpace E] {n : ℕ}

 
def HasBoundedDifferences (F : (Fin n → E) → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ (x : Fin n → E) (i : Fin n) (e : E), |F (Function.update x i e) - F x| ≤ c i

 
theorem integral_exp_snoc_le (P : Measure E) [IsProbabilityMeasure P] {F : (Fin (n + 1) → E) → ℝ}
    {c : Fin (n + 1) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hc : HasBoundedDifferences F c) (t : ℝ) (x : Fin n → E) :
    ∫ e, Real.exp (t * (F (Fin.snoc (α := fun _ => E) x e) -
      ∫ e', F (Fin.snoc (α := fun _ => E) x e') ∂P)) ∂P ≤
        Real.exp (c (Fin.last n) ^ 2 * t ^ 2 / 8) := by
  set f : E → ℝ := fun e => F (Fin.snoc (α := fun _ => E) x e) with hf
  have hfm : Measurable f := hF.comp ((Interior.measurable_snoc n).comp measurable_prodMk_left)
  have hd (e e' : E) : f e - f e' ≤ c (Fin.last n) := by
    have h1 := hc (Fin.snoc (α := fun _ => E) x e') (Fin.last n) e
    rw [Fin.update_snoc_last] at h1
    exact (le_abs_self _).trans h1
  have hb : BddBelow (Set.range f) := ⟨-C, by rintro _ ⟨e, rfl⟩; exact (abs_le.1 (hC _)).1⟩
  have hI (e : E) : f e ∈ Set.Icc (⨅ e', f e') ((⨅ e', f e') + c (Fin.last n)) := by
    refine ⟨ciInf_le hb e, ?_⟩
    have : Nonempty E := ⟨e⟩
    rw [← sub_le_iff_le_add]
    exact le_ciInf fun e' => by linarith [hd e e']
  have h1 := (hasSubgaussianMGF_of_mem_Icc (μ := P) hfm.aemeasurable (ae_of_all _ hI)).mgf_le t
  refine h1.trans_eq ?_
  congr 1
  rw [add_sub_cancel_left]
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, div_pow,
    Real.norm_eq_abs, sq_abs]
  ring

 
theorem integral_exp_le_of_boundedDifferences (P : Measure E) [IsProbabilityMeasure P]
    {F : (Fin n → E) → ℝ} {c : Fin n → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hc : HasBoundedDifferences F c) (t : ℝ) :
    ∫ ω, Real.exp (t * (F (samplePrefix n ω) -
      ∫ ω', F (samplePrefix n ω') ∂(Measure.infinitePi fun _ : ℕ => P)))
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ Real.exp ((∑ i, c i ^ 2) * t ^ 2 / 8) := by
  induction n with
  | zero =>
    have h1 (ω : ℕ → E) : F (samplePrefix 0 ω) = F Fin.elim0 :=
      congrArg F (Subsingleton.elim _ _)
    simp only [h1, integral_const, probReal_univ, one_smul, sub_self, mul_zero, Real.exp_zero,
      Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_div, le_refl]
  | succ n ih =>
    set μ := Measure.infinitePi fun _ : ℕ => P with hμ
    set H : (Fin n → E) → ℝ := fun x => ∫ e, F (Fin.snoc (α := fun _ => E) x e) ∂P with hH
    have hFs : Measurable fun z : (Fin n → E) × E => F (Fin.snoc (α := fun _ => E) z.1 z.2) :=
      hF.comp (Interior.measurable_snoc n)
    have hHm : Measurable H := (hFs.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hi (x : Fin n → E) : Integrable (fun e => F (Fin.snoc (α := fun _ => E) x e)) P :=
      Integrable.of_bound (hFs.comp measurable_prodMk_left).aestronglyMeasurable C
        (ae_of_all _ fun e => hC _)
    have hHC (x : Fin n → E) : |H x| ≤ C := by
      have h1 := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun e => F (Fin.snoc (α := fun _ => E) x e)) (ae_of_all _ fun e => hC _)
      rwa [probReal_univ, mul_one] at h1
    have hHc : HasBoundedDifferences H fun i => c i.castSucc := fun x i e => by
      have h1 : H (Function.update x i e) - H x =
          ∫ e', (F (Function.update (Fin.snoc (α := fun _ => E) x e') i.castSucc e) -
            F (Fin.snoc (α := fun _ => E) x e')) ∂P := by
        rw [integral_sub _ (hi x)]
        · simp only [hH, Fin.snoc_update]
        · simpa only [Fin.snoc_update] using hi (Function.update x i e)
      rw [h1]
      have h2 := norm_integral_le_of_norm_le_const (μ := P) (C := c i.castSucc)
        (f := fun e' => F (Function.update (Fin.snoc (α := fun _ => E) x e') i.castSucc e) -
          F (Fin.snoc (α := fun _ => E) x e')) (ae_of_all _ fun e' => hc _ _ _)
      rwa [probReal_univ, mul_one] at h2
    have hm : ∫ ω, F (samplePrefix (n + 1) ω) ∂μ = ∫ ω, H (samplePrefix n ω) ∂μ := by
      simp only [samplePrefix_succ]
      exact integral_prefix_next P (g := fun x e => F (Fin.snoc (α := fun _ => E) x e))
        hFs.stronglyMeasurable (C := C) fun x e => hC _
    set m := ∫ ω, H (samplePrefix n ω) ∂μ with hm'
    have hmC : |m| ≤ C := by
      have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => H (samplePrefix n ω))
        (ae_of_all _ fun ω => hHC _)
      rwa [probReal_univ, mul_one] at h1
    have hexp (u : ℝ) (hu : |u| ≤ C) : ‖Real.exp (t * (u - m))‖ ≤ Real.exp (|t| * (C + C)) := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu hmC)) (abs_nonneg _)
    have h1 : ∫ ω, Real.exp (t * (F (samplePrefix (n + 1) ω) - m)) ∂μ =
        ∫ ω, ∫ e, Real.exp (t * (F (Fin.snoc (α := fun _ => E) (samplePrefix n ω) e) - m)) ∂P
          ∂μ := by
      simp only [samplePrefix_succ]
      exact integral_prefix_next P
        (g := fun x e => Real.exp (t * (F (Fin.snoc (α := fun _ => E) x e) - m)))
        ((hFs.sub_const m).const_mul t).exp.stronglyMeasurable fun x e => hexp _ (hC _)
    have h2 (x : Fin n → E) :
        ∫ e, Real.exp (t * (F (Fin.snoc (α := fun _ => E) x e) - m)) ∂P ≤
          Real.exp (t * (H x - m)) * Real.exp (c (Fin.last n) ^ 2 * t ^ 2 / 8) := by
      have h3 (e : E) : Real.exp (t * (F (Fin.snoc (α := fun _ => E) x e) - m)) =
          Real.exp (t * (H x - m)) *
            Real.exp (t * (F (Fin.snoc (α := fun _ => E) x e) - H x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [h3]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_exp_snoc_le P hF hC hc t x) (Real.exp_nonneg _)
    rw [hm, h1]
    have hHi : Integrable (fun ω => Real.exp (t * (H (samplePrefix n ω) - m)) *
        Real.exp (c (Fin.last n) ^ 2 * t ^ 2 / 8)) μ :=
      (Integrable.of_bound ((((hHm.comp (measurable_samplePrefix n)).sub_const m).const_mul
        t).exp).aestronglyMeasurable _ (ae_of_all _ fun ω => hexp _ (hHC _))).mul_const _
    calc ∫ ω, ∫ e, Real.exp (t * (F (Fin.snoc (α := fun _ => E) (samplePrefix n ω) e) - m)) ∂P ∂μ
        ≤ ∫ ω, Real.exp (t * (H (samplePrefix n ω) - m)) *
            Real.exp (c (Fin.last n) ^ 2 * t ^ 2 / 8) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun e => Real.exp_nonneg _)
            hHi (ae_of_all _ fun ω => h2 _)
      _ ≤ Real.exp ((∑ i : Fin n, c i.castSucc ^ 2) * t ^ 2 / 8) *
            Real.exp (c (Fin.last n) ^ 2 * t ^ 2 / 8) := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (ih hHm hHC hHc) (Real.exp_nonneg _)
      _ = Real.exp ((∑ i, c i ^ 2) * t ^ 2 / 8) := by
          rw [← Real.exp_add, Fin.sum_univ_castSucc]
          congr 1
          ring

 
theorem hasSubgaussianMGF_of_boundedDifferences (P : Measure E) [IsProbabilityMeasure P]
    {F : (Fin n → E) → ℝ} {c : Fin n → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hc : HasBoundedDifferences F c) :
    HasSubgaussianMGF (fun ω => F (samplePrefix n ω) -
      ∫ ω', F (samplePrefix n ω') ∂(Measure.infinitePi fun _ : ℕ => P))
        ⟨(∑ i, c i ^ 2) / 4, by positivity⟩ (Measure.infinitePi fun _ : ℕ => P) where
  integrable_exp_mul t := by
    have hm : Measurable fun ω => F (samplePrefix n ω) := hF.comp (measurable_samplePrefix n)
    refine integrable_exp_mul_of_mem_Icc (a := -C - ∫ ω', F (samplePrefix n ω')
      ∂(Measure.infinitePi fun _ : ℕ => P)) (b := C - ∫ ω', F (samplePrefix n ω')
        ∂(Measure.infinitePi fun _ : ℕ => P)) (hm.sub_const _).aemeasurable
          (ae_of_all _ fun ω => ?_)
    have h1 := abs_le.1 (hC (samplePrefix n ω))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  mgf_le t := by
    refine (integral_exp_le_of_boundedDifferences P hF hC hc t).trans_eq ?_
    congr 1
    change _ = (∑ i, c i ^ 2) / 4 * t ^ 2 / 2
    ring

 
theorem measure_ge_le_of_boundedDifferences (P : Measure E) [IsProbabilityMeasure P]
    {F : (Fin n → E) → ℝ} {c : Fin n → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hc : HasBoundedDifferences F c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | ε ≤ F (samplePrefix n ω) -
      ∫ ω', F (samplePrefix n ω') ∂(Measure.infinitePi fun _ : ℕ => P)} ≤
        Real.exp (-(2 * ε ^ 2) / ∑ i, c i ^ 2) := by
  refine ((hasSubgaussianMGF_of_boundedDifferences P hF hC hc).measure_ge_le hε).trans_eq ?_
  congr 1
  change -ε ^ 2 / (2 * ((∑ i, c i ^ 2) / 4)) = _
  rcases eq_or_ne (∑ i, c i ^ 2) 0 with h | h
  · rw [h]
    simp
  · field_simp
    ring

end CovarianceLoss.Intervention
