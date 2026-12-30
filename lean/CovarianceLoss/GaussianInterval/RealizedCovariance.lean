import CovarianceLoss.GaussianInterval.CrimaldiTheorem
import CovarianceLoss.GaussianInterval.TailAverages
import CovarianceLoss.GaussianInterval.VectorConditionalLimit
import CovarianceLoss.PersistentCoverage.Whitening
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology InnerProductSpace MatrixOrder

variable {Ω ι : Type*} [Fintype ι]

 
noncomputable def realizedCovariance (P : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 •
    vecMulVec (P (k + 1) ω - P k ω).ofLp (P (k + 1) ω - P k ω).ofLp

variable {P : ℕ → Ω → EuclideanSpace ℝ ι} {ω : Ω}

omit [Fintype ι] in
theorem realizedCovariance_apply (P : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) (i j : ι) :
    realizedCovariance P n ω i j = (n : ℝ)⁻¹ * ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 *
      ((P (k + 1) ω i - P k ω i) * (P (k + 1) ω j - P k ω j)) := by
  rw [realizedCovariance, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rfl

omit [Fintype ι] in
theorem posSemidef_realizedCovariance (P : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    (realizedCovariance P n ω).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun k _ => PosSemidef.smul ?_ (sq_nonneg _))
    (inv_nonneg.2 (Nat.cast_nonneg n))
  have h1 := posSemidef_vecMulVec_self_star (P (k + 1) ω - P k ω).ofLp
  rwa [star_trivial] at h1

 
theorem dotProduct_realizedCovariance (P : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω)
    (u : EuclideanSpace ℝ ι) : u.ofLp ⬝ᵥ (realizedCovariance P n ω *ᵥ u.ofLp) =
      (n : ℝ)⁻¹ * ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 * ⟪P k ω - P (k + 1) ω, u⟫_ℝ ^ 2 := by
  have h1 (k : ℕ) : u.ofLp ⬝ᵥ (vecMulVec (P (k + 1) ω - P k ω).ofLp (P (k + 1) ω - P k ω).ofLp *ᵥ
      u.ofLp) = ⟪P k ω - P (k + 1) ω, u⟫_ℝ ^ 2 := by
    have h2 : ⟪P k ω - P (k + 1) ω, u⟫_ℝ = -(u.ofLp ⬝ᵥ (P (k + 1) ω - P k ω).ofLp) := by
      rw [← neg_sub, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [h2, neg_sq, sq, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, dotProduct_comm (P (k + 1) ω - P k ω).ofLp]
  rw [realizedCovariance, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h1]

 
theorem posSemidef_of_tendsto {A : ℕ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA : ∀ n, (A n).PosSemidef) (h : Tendsto A atTop (𝓝 B)) : B.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have h1 : Tendsto (fun n => (A n)ᴴ) atTop (𝓝 Bᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto B).comp h
    exact tendsto_nhds_unique (h1.congr fun n => (hA n).isHermitian) h
  · have h1 : Continuous fun M : Matrix ι ι ℝ => star x ⬝ᵥ (M *ᵥ x) := by fun_prop
    exact ge_of_tendsto' ((h1.tendsto B).comp h) fun n => (hA n).dotProduct_mulVec_nonneg x



theorem tail_of_tendsto_realizedCovariance {U : Matrix ι ι ℝ}
    (h : Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 U)) (u : EuclideanSpace ℝ ι) :
    (Summable fun k => ⟪P k ω - P (k + 1) ω, u⟫_ℝ ^ 2) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ∑' k, ⟪P (n + k) ω - P (n + k + 1) ω, u⟫_ℝ ^ 2) atTop
        (𝓝 (u.ofLp ⬝ᵥ (U *ᵥ u.ofLp))) := by
  refine tail_of_tendsto_average (a := fun k => ⟪P k ω - P (k + 1) ω, u⟫_ℝ ^ 2)
    (fun k => sq_nonneg _) ?_
  have h1 : Continuous fun M : Matrix ι ι ℝ => u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by fun_prop
  exact ((h1.tendsto U).comp h).congr fun n => dotProduct_realizedCovariance P n ω u

 
noncomputable def tailCovariance (P : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  of fun i j => (n : ℝ) *
    ∑' k, (P (n + k + 1) ω i - P (n + k) ω i) * (P (n + k + 1) ω j - P (n + k) ω j)

omit [Fintype ι] in
theorem tendsto_matrix_iff {A : ℕ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} :
    Tendsto A atTop (𝓝 B) ↔ ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j)) :=
  ⟨fun h i j => ((continuous_id.matrix_elem i j).tendsto B).comp h,
    fun h => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j⟩

 
theorem summable_mul_of_summable_sq {x y : ℕ → ℝ} (hx : Summable fun k => x k ^ 2)
    (hy : Summable fun k => y k ^ 2) : Summable fun k => x k * y k := by
  refine Summable.of_norm_bounded (hx.add hy) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, ← sq_abs (x k), ← sq_abs (y k)]
  nlinarith [sq_nonneg (|x k| - |y k|), sq_nonneg |x k|, sq_nonneg |y k|]

omit [Fintype ι] in



theorem tendsto_realizedCovariance_iff_tail {U : Matrix ι ι ℝ} :
    Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 U) ↔
      (∀ i, Summable fun k => (P (k + 1) ω i - P k ω i) ^ 2) ∧
        Tendsto (fun n => tailCovariance P n ω) atTop (𝓝 U) := by
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ → ℝ, ∀ i k, d i k = P (k + 1) ω i - P k ω i :=
    ⟨_, fun _ _ => rfl⟩
  have h1 (n : ℕ) (i j : ι) : realizedCovariance P n ω i j =
      (n : ℝ)⁻¹ * ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 * (d i k * d j k) := by
    rw [realizedCovariance_apply]
    simp only [hd]
  have h2 (n : ℕ) (i j : ι) : tailCovariance P n ω i j =
      (n : ℝ) * ∑' k, d i (n + k) * d j (n + k) := by
    rw [tailCovariance, of_apply]
    simp only [hd]
  simp only [tendsto_matrix_iff, h1, h2, ← hd]
  constructor
  · intro h
    have hs (i : ι) : Summable fun k => d i k ^ 2 := by
      refine (tail_of_tendsto_average (fun k => sq_nonneg _) (v := U i i) ?_).1
      simpa only [sq] using h i i
    exact ⟨hs, fun i j => tail_of_tendsto_average_of_summable
      (a := fun k => d i k * d j k) (summable_mul_of_summable_sq (hs i) (hs j)) (h i j)⟩
  · rintro ⟨hs, h⟩ i j
    exact tendsto_average_of_tail (a := fun k => d i k * d j k)
      (summable_mul_of_summable_sq (hs i) (hs j)) (h i j)

omit [Fintype ι] in
 
theorem measurable_realizedCovariance {m : MeasurableSpace Ω} {n : ℕ}
    (hP : ∀ k ≤ n, Measurable (P k)) : Measurable (realizedCovariance P n) := by
  have h1 (k : ℕ) (hk : k ≤ n) (i : ι) : Measurable fun ω => P k ω i :=
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι => x i).comp (hP k hk)
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [realizedCovariance_apply]
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k hk => ?_) _
  have hk' := mem_range.1 hk
  exact (((h1 (k + 1) hk' i).sub (h1 k hk'.le i)).mul
    ((h1 (k + 1) hk' j).sub (h1 k hk'.le j))).const_mul _

section Whitening

variable [DecidableEq ι]



theorem tendsto_whitening_realizedCovariance {U : Matrix ι ι ℝ} (hU : U.PosDef)
    (h : Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 U)) :
    Tendsto (fun n => whitening (realizedCovariance P n ω)) atTop (𝓝 (whitening U)) := by
  have h1 : ∀ᶠ n in atTop, realizedCovariance P n ω ∈ {M : Matrix ι ι ℝ | M.PosDef} := by
    have h2 : Tendsto (fun n => (realizedCovariance P n ω).det) atTop (𝓝 U.det) :=
      (continuous_id.matrix_det.tendsto U).comp h
    filter_upwards [h2.eventually_ne hU.det_pos.ne'] with n hn
    exact (posSemidef_realizedCovariance P n ω).posDef_iff_det_ne_zero.2 hn
  exact (continuousWithinAt_whitening hU).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, h1⟩)

open scoped Matrix.Norms.L2Operator in
 
theorem measurable_whitening : Measurable (whitening (m := ι)) := by
  have h1 : Measurable fun M : Matrix ι ι ℝ => M⁻¹ := by
    have h2 : (fun M : Matrix ι ι ℝ => M⁻¹) = fun M => M.det⁻¹ • M.adjugate := by
      funext M
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [h2]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have h4 : Continuous fun M : Matrix ι ι ℝ => toEuclideanCLM (n := ι) (𝕜 := ℝ) M :=
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact h4.measurable.comp (CFC.measurable_sqrt.comp h1)

end Whitening

end CovarianceLoss.GaussianInterval
