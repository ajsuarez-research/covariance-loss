import CovarianceLoss.GaussianInterval.DirichletCLT
import CovarianceLoss.Intervention.SumBerryEsseen
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet

theorem integrable_pow_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gammaMeasure0 a 1) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [gammaMeasure0, ite_eq_left rfl]
    exact integrable_dirac (by simp)
  · by_contra h1
    have h2 := integral_pow_gammaMeasure0 ha n
    rw [integral_undef h1] at h2
    exact (ascPochhammer_pos n a h).ne h2

theorem ae_nonneg_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) : ∀ᵐ x ∂(gammaMeasure0 a 1), 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  exact gammaMeasure0_Iio_eq_zero ha

theorem abs_sub_pow_three_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    |x - a| ^ 3 ≤ x ^ 3 + a ^ 3 := by
  have h1 : |x - a| ≤ max x a :=
    abs_le.2 ⟨by linarith [le_max_right x a], by linarith [le_max_left x a]⟩
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans ?_
  rcases max_cases x a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    linarith [pow_nonneg hx 3, pow_nonneg ha 3]

 
theorem integral_abs_sub_pow_three_le {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) :
    Integrable (fun x : ℝ => |x - a| ^ 3) (gammaMeasure0 a 1) ∧
      ∫ x, |x - a| ^ 3 ∂(gammaMeasure0 a 1) ≤ 7 * a := by
  have := isProbabilityMeasure_gammaMeasure0 ha one_pos
  have h2 : Integrable (fun x : ℝ => x ^ 3 + a ^ 3) (gammaMeasure0 a 1) :=
    (integrable_pow_gammaMeasure0 ha 3).add (integrable_const _)
  have h3 : ∀ᵐ x ∂(gammaMeasure0 a 1), |x - a| ^ 3 ≤ x ^ 3 + a ^ 3 := by
    filter_upwards [ae_nonneg_gammaMeasure0 ha] with x hx
    exact abs_sub_pow_three_le hx ha
  have h4 : Integrable (fun x : ℝ => |x - a| ^ 3) (gammaMeasure0 a 1) :=
    h2.mono' (by fun_prop) (h3.mono fun x hx => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  refine ⟨h4, (integral_mono_ae h4 h2 h3).trans ?_⟩
  rw [integral_add (integrable_pow_gammaMeasure0 ha 3) (integrable_const _),
    integral_pow_gammaMeasure0 ha 3, integral_const, probReal_univ, one_smul]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, one_mul, add_zero]
  nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg ha ha,
    mul_nonneg (mul_nonneg ha ha) (sub_nonneg.2 h1)]

variable {J : Type*} [Fintype J] {α β : J → ℝ} {b : ℝ}

theorem integral_eval_gammaVector (hα : ∀ j, 0 ≤ α j) (j : J) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gammaMeasure0 (α j) 1)) :
    ∫ y, g (y j) ∂(gammaVectorMeasure α) = ∫ x, g x ∂(gammaMeasure0 (α j) 1) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  exact integral_comp_eval (μ := fun j => gammaMeasure0 (α j) 1) (i := j) (f := g) hg

theorem variance_eval_gammaVector (hα : ∀ j, 0 ≤ α j) (j : J) {g : ℝ → ℝ} (hg : Measurable g) :
    Var[fun y : J → ℝ => g (y j); gammaVectorMeasure α] = Var[g; gammaMeasure0 (α j) 1] := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  exact (measurePreserving_eval (fun j => gammaMeasure0 (α j) 1) j).variance_fun_comp
    hg.aemeasurable

theorem integrable_eval_gammaVector (hα : ∀ j, 0 ≤ α j) (j : J) {g : ℝ → ℝ}
    (hg : Integrable g (gammaMeasure0 (α j) 1)) :
    Integrable (fun y : J → ℝ => g (y j)) (gammaVectorMeasure α) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  exact (measurePreserving_eval (fun j => gammaMeasure0 (α j) 1) j).integrable_comp_of_integrable hg

theorem variance_gammaTerm (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) (j : J) :
    Var[fun y : J → ℝ => β j * (y j - α j); gammaVectorMeasure α] = β j ^ 2 * α j := by
  have := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have hg : Measurable fun x : ℝ => β j * (x - α j) := by fun_prop
  rw [variance_eval_gammaVector hα j hg, variance_const_mul, variance_sub_const (by fun_prop),
    variance_gammaMeasure0 (hα j)]

theorem integral_gammaTerm (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) (j : J) :
    ∫ y, β j * (y j - α j) ∂(gammaVectorMeasure α) = 0 := by
  have := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have hg : Measurable fun x : ℝ => β j * (x - α j) := by fun_prop
  rw [integral_eval_gammaVector hα j hg.aestronglyMeasurable, integral_const_mul,
    integral_sub ((memLp_two_gammaMeasure0 (hα j)).integrable one_le_two) (integrable_const _),
    integral_gammaMeasure0 (hα j), integral_const, probReal_univ, one_smul, sub_self, mul_zero]

theorem memLp_gammaTerm (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) (j : J) :
    MemLp (fun y : J → ℝ => β j * (y j - α j)) 2 (gammaVectorMeasure α) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h : MemLp (fun x : ℝ => β j * (x - α j)) 2 (gammaMeasure0 (α j) 1) :=
    ((memLp_two_gammaMeasure0 (hα j)).sub (memLp_const _)).const_mul _
  exact h.comp_measurePreserving (measurePreserving_eval (fun j => gammaMeasure0 (α j) 1) j)

theorem iIndepFun_gammaTerm (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) :
    iIndepFun (fun j (y : J → ℝ) => β j * (y j - α j)) (gammaVectorMeasure α) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  exact iIndepFun_pi (μ := fun j => gammaMeasure0 (α j) 1)
    (X := fun j (x : ℝ) => β j * (x - α j)) fun j => by fun_prop

theorem abs_mul_sub_pow_three_le {c x a : ℝ} (hc : |c| ≤ b) :
    |c * (x - a)| ^ 3 ≤ b * c ^ 2 * |x - a| ^ 3 := by
  have h : |c * (x - a)| ^ 3 = |c| * c ^ 2 * |x - a| ^ 3 := by
    rw [abs_mul, mul_pow, ← sq_abs c]
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)

 
theorem integral_abs_gammaTerm_pow_three_le (hα : ∀ j, 0 ≤ α j) (h1 : ∀ j, α j ≤ 1)
    (hb : ∀ j, |β j| ≤ b) (j : J) :
    Integrable (fun y : J → ℝ => |β j * (y j - α j)| ^ 3) (gammaVectorMeasure α) ∧
      ∫ y, |β j * (y j - α j)| ^ 3 ∂(gammaVectorMeasure α) ≤ 7 * b * (β j ^ 2 * α j) := by
  obtain ⟨h2, h3⟩ := integral_abs_sub_pow_three_le (hα j) (h1 j)
  have hb0 : 0 ≤ b * β j ^ 2 := mul_nonneg ((abs_nonneg _).trans (hb j)) (sq_nonneg _)
  have h4 : Integrable (fun x : ℝ => |β j * (x - α j)| ^ 3) (gammaMeasure0 (α j) 1) :=
    (h2.const_mul (b * β j ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
      exact abs_mul_sub_pow_three_le (hb j))
  have h5 := integrable_eval_gammaVector hα j h4
  refine ⟨h5, ?_⟩
  rw [integral_eval_gammaVector hα j h4.aestronglyMeasurable]
  refine (integral_mono h4 (h2.const_mul (b * β j ^ 2)) fun x =>
    abs_mul_sub_pow_three_le (hb j)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h3 hb0).trans (le_of_eq ?_)
  ring

 
theorem kolmogorovBound_gammaSum_of_le_one (hα : ∀ j, 0 ≤ α j) (h1 : ∀ j, α j ≤ 1)
    (hb : ∀ j, |β j| ≤ b) (hw : 0 < ∑ j, β j ^ 2 * α j) :
    KolmogorovBound ((gammaVectorMeasure α).map (gammaSum β α))
      (fun x => stdCDF (x / √(∑ j, β j ^ 2 * α j))) (210 * b / √(∑ j, β j ^ 2 * α j)) := by
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have h := kolmogorovBound_sum (μ := gammaVectorMeasure α) (b := 7 * b)
    (X := fun j (y : J → ℝ) => β j * (y j - α j)) (memLp_gammaTerm hα β)
    (fun j => by fun_prop) (iIndepFun_gammaTerm hα β) (integral_gammaTerm hα β)
    (fun j => (integral_abs_gammaTerm_pow_three_le hα h1 hb j).1) hw
    (Finset.sum_congr rfl fun j _ => variance_gammaTerm hα β j) (by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (integral_abs_gammaTerm_pow_three_le hα h1 hb j).2)
  rw [show 30 * (7 * b) = 210 * b by ring] at h
  exact h



theorem map_gammaSum_split (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) {N : ℕ} (hN : 0 < N) :
    (gammaVectorMeasure fun p : J × Fin N => α p.1 / N).map
        (gammaSum (fun p => β p.1) fun p => α p.1 / N) =
      (gammaVectorMeasure α).map (gammaSum β α) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hα' (p : J × Fin N) : 0 ≤ α p.1 / N := div_nonneg (hα _) hN'.le
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have := isProbabilityMeasure_gammaVectorMeasure hα'
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gammaSum hα', charFun_gammaSum hα, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp




theorem kolmogorovBound_gammaSum (hα : ∀ j, 0 ≤ α j) (hb : ∀ j, |β j| ≤ b)
    (hw : 0 < ∑ j, β j ^ 2 * α j) :
    KolmogorovBound ((gammaVectorMeasure α).map (gammaSum β α))
      (fun x => stdCDF (x / √(∑ j, β j ^ 2 * α j))) (210 * b / √(∑ j, β j ^ 2 * α j)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ j, α j)
  have hN' : (0 : ℝ) < N := (Finset.sum_nonneg fun j _ => hα j).trans_lt hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  have hsum : ∑ p : J × Fin N, β p.1 ^ 2 * (α p.1 / N) = ∑ j, β j ^ 2 * α j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := kolmogorovBound_gammaSum_of_le_one (α := fun p : J × Fin N => α p.1 / N)
    (β := fun p => β p.1) (b := b) (fun p => div_nonneg (hα _) hN'.le)
    (fun p => (div_le_one hN').2
      ((Finset.single_le_sum (fun j _ => hα j) (Finset.mem_univ p.1)).trans hN.le))
    (fun p => hb p.1) (by rwa [hsum])
  rwa [map_gammaSum_split hα β hN0, hsum] at h

end CovarianceLoss.Intervention
