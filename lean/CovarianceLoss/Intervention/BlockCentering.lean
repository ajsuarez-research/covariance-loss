import CovarianceLoss.Intervention.ExceedanceBounds













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology ENNReal

universe u v w

section Pieces

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {M : Mixture R}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : E → H}
  {B L : ℝ} {m : ℕ → ℝ} (P : Measure E) [IsProbabilityMeasure P]



theorem norm_sum_nextMean_displacement_le (S : M.BoundedOperators Ψ L)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ ≤
      (1 + L) * ∑ i ∈ range n, M.weight i (samplePrefix i ω) * ‖meanError R Ψ P i ω‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => (S.norm_nextMean_displacement_le hΨ hB i _).trans_eq ?_
  rw [meanError, mul_assoc]

variable [StandardBorelSpace E] [Nonempty E]



theorem lpNorm_centredSum_le (hm : M.WithinBudget m) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (hB0 : 0 ≤ B) (n : ℕ) :
    lpNorm (centredSum P (R.displacement Ψ) n) 2 (Measure.infinitePi fun _ : ℕ => P) ≤
      2 * B * √(m n) := by
  have hmart := boundedMartingale_centredSum (P := P) (R.stronglyMeasurable_displacement hΨ)
    (R.norm_displacement_le hB)
  have h1 := Mixture.integral_sq_centredSum_le P hm hΨ hB n
  have h2 := lpNorm_natCast_le (hmart.memLp n 2).aestronglyMeasurable two_ne_zero
    (by positivity : 0 ≤ 2 * B * √(m n)) (h1.trans_eq (by
      rw [mul_pow, Real.sq_sqrt (hm.nonneg n)]
      ring))
  exact_mod_cast h2

end Pieces






theorem exists_centering_bound_of_blocks {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (B L : ℝ)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : H) (T : H₀ →L[ℝ] H)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ∀ n : ℕ, 0 < n →
        lpNorm (fun ω => √n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))) 2
            (Measure.infinitePi fun _ : ℕ => P) ≤ ‖T‖ * (C * ((√n)⁻¹ + √(m n / n))) := by
  obtain ⟨C, hC, h⟩ := exists_exceedance_bounds.{u, v} ha B L hm
  refine ⟨2 * a * |B| + |1 + L| * C + 2 * |B|, by positivity,
    fun E _ _ _ H₀ _ _ _ H _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB n hn => ?_⟩
  have hB' (y : E) : ‖Ψ y‖ ≤ |B| := (hB y).trans (le_abs_self B)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hm0 := hbud.nonneg n
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set W : (ℕ → E) → ℝ := fun ω => ∑ i ∈ range n,
    M.weight i (samplePrefix i ω) * ‖meanError R Ψ P i ω‖ with hW
  have hover : lpNorm W 2 μ ≤ C * (1 + √(m n)) := (h E H₀ R M Ψ P hbud S hΨ hB).2.2.2.2 n
  have hcent := lpNorm_centredSum_le P hbud hΨ hB' (abs_nonneg B) n
  have hmart := boundedMartingale_centredSum (P := P) (R.stronglyMeasurable_displacement hΨ)
    (R.norm_displacement_le hB)
  have hWm : MemLp W 2 μ := memLp_finsetSum _ fun i _ => by
    have h1 := (memLp_meanError R P hΨ hB i 2).norm
    refine h1.of_le (((M.measurable_weight i).comp
      (measurable_samplePrefix i)).aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (M.weight_nonneg i _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (M.weight_le_one i _)
  have hSm : MemLp (fun ω => ‖centredSum P (R.displacement Ψ) n ω‖) 2 μ := (hmart.memLp n 2).norm
  set V : (ℕ → E) → ℝ := (fun _ => a * (2 * |B|)) + ((|1 + L| • W) +
    fun ω => ‖centredSum P (R.displacement Ψ) n ω‖) with hV
  have hpoint (ω : ℕ → E) : ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖ ≤
      ((‖T‖ * (√n)⁻¹) • V) ω := by
    rw [centering_affine c₀ T hΨ hB _ hn]
    refine (T.le_opNorm _).trans ?_
    have h1 : ‖√n • (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Ψ n (samplePrefix n ω))‖ ≤ (√n)⁻¹ * (a * (2 * |B|) +
          ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ +
            ‖centredSum P (R.displacement Ψ) n ω‖) := by
      refine (R.norm_centering_le (P := P) ha.le hΨ hB' hn ω).trans_eq ?_
      rw [norm_mul, norm_norm, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
      ring
    have h2 := norm_sum_nextMean_displacement_le P S hΨ hB n ω
    have hW0 : 0 ≤ W ω := sum_nonneg fun i _ => mul_nonneg (M.weight_nonneg i _) (norm_nonneg _)
    have h3 : (1 + L) * W ω ≤ |1 + L| * W ω := mul_le_mul_of_nonneg_right (le_abs_self _) hW0
    simp only [hV, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg T)
    exact mul_le_mul_of_nonneg_left (by linarith [h2.trans h3]) (by positivity)
  have hsum : MemLp ((|1 + L| • W) + fun ω => ‖centredSum P (R.displacement Ψ) n ω‖) 2 μ :=
    (hWm.const_smul _).add hSm
  have hcst : MemLp (fun _ : ℕ → E => a * (2 * |B|)) 2 μ := memLp_const _
  refine (lpNorm_mono_real ((hcst.add hsum).const_smul _) hpoint).trans ?_
  rw [lpNorm_const_smul, Real.nnNorm_of_nonneg (by positivity), NNReal.coe_mk, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)
  have h1 : lpNorm V 2 μ ≤
      a * (2 * |B|) + (|1 + L| * (C * (1 + √(m n))) + 2 * |B| * √(m n)) := by
    refine (lpNorm_add_le (p := 2) hcst (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [lpNorm_const two_ne_zero (IsProbabilityMeasure.ne_zero _), probReal_univ, Real.one_rpow,
        mul_one, Real.norm_of_nonneg (by positivity)]
    · refine (lpNorm_add_le (hWm.const_smul _) (by norm_num)).trans (add_le_add ?_ ?_)
      · rw [lpNorm_const_smul, Real.nnNorm_of_nonneg (abs_nonneg _), NNReal.coe_mk]
        exact mul_le_mul_of_nonneg_left hover (abs_nonneg _)
      · rwa [lpNorm_norm (hmart.memLp n 2).aestronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have h2 : √(m n / n) = (√n)⁻¹ * √(m n) := by
    rw [Real.sqrt_div hm0, div_eq_inv_mul]
  have h3 : 0 ≤ √(m n) := Real.sqrt_nonneg _
  have h4 : 0 ≤ |B| := abs_nonneg B
  have h5 : 0 ≤ |1 + L| * C := by positivity
  have h6 : (2 * a * |B| + |1 + L| * C + 2 * |B|) * ((√n)⁻¹ + √(m n / n)) =
      (√n)⁻¹ * ((2 * a * |B| + |1 + L| * C + 2 * |B|) * (1 + √(m n))) := by
    rw [h2]
    ring
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg ha.le h4, mul_nonneg (mul_nonneg ha.le h4) h3]

end CovarianceLoss.Intervention
