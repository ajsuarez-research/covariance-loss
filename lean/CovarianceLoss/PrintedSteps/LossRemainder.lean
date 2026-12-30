import CovarianceLoss.HarmonicDegenerate
import CovarianceLoss.TraceClass.ExactLoss
















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass
open CovarianceLoss.TraceClass.Operator
open scoped Topology ENNReal

universe u v

 
theorem integral_combination {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Ω → F} (hf : Integrable f μ)
    (hg : Integrable g μ) (r s : ℝ) :
    ∫ ω, (r • f ω + s • g ω) ∂μ = r • ∫ ω, f ω ∂μ + s • ∫ ω, g ω ∂μ := by
  rw [← integral_smul, ← integral_smul]
  exact integral_add (hf.smul r) (hg.smul s)

section OneLaw

variable {E : Type*} [MeasurableSpace E] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}

 
theorem covariance_add_const (hi : MemLp Φ 2 q) (c : H) :
    covariance q (fun y => Φ y + c) = covariance q Φ := by
  have h1 : MemLp (fun y => Φ y + c) 2 q := hi.add (memLp_const c)
  have h2 : ∫ y, (Φ y + c) ∂q = ∫ y, Φ y ∂q + c := by
    rw [integral_add (hi.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul]
  rw [covariance_eq_integral h1, covariance_eq_integral hi, h2]
  simp only [add_sub_add_right_eq_sub]

variable {K : Kernel E E} [IsMarkovKernel K]

 
theorem deficit_le_covariance [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    (deficit q K Φ : H →L[ℝ] H) ≤ (covariance q Φ : H →L[ℝ] H) := by
  rw [ContinuousLinearMap.le_def, ← map_sub, deficit_eq_sub hK hi, sub_sub_cancel]
  exact covariance_isPositive (invariant_variance hK hi).1

 
theorem deficit_add_const (hK : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)
    (c : H) : deficit q K (fun y => Φ y + c) = deficit q K Φ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp hΦ (show MemLp Φ 2 (K ∘ₘ q) by rwa [hK])] with e he
  exact covariance_add_const he c

end OneLaw

section Continuation

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ) (x : Fin n → E)
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))

 
noncomputable def lossTail (Φ : E → H) (N : ℕ) : Operator H :=
  ∑' k : ℕ, ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ •
    ∫ y, pathDeficit R n x Φ (N + k) y ∂continuation (R.future n) x

include ha hΦ hi

 
theorem ae_pathDeficit_le (k : ℕ) : ∀ᵐ y ∂continuation (R.future n) x,
    (pathDeficit R n x Φ k y : H →L[ℝ] H) ≤ (pathCovariance R n x Φ k y : H →L[ℝ] H) := by
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact deficit_le_covariance ((R.harmonicSteps n).invariant k _) hy

 
theorem ae_condExp_pathCovariance_le (k : ℕ) : ∀ᵐ y ∂continuation (R.future n) x,
    (((continuation (R.future n) x)[pathCovariance R n x Φ (k + 1) | futureFiltration E x k] y :
      Operator H) : H →L[ℝ] H) ≤ (pathCovariance R n x Φ k y : H →L[ℝ] H) := by
  filter_upwards [condExp_pathCovariance_step R ha n x hΦ hi k,
    ae_pathDeficit_le R ha n x hΦ hi k] with y h1 h2
  rw [h1, ContinuousLinearMap.le_def, ← map_sub]
  have h3 : pathCovariance R n x Φ k y - ((1 - (a + n + k + 1)⁻¹ ^ 2) • pathCovariance R n x Φ k y +
      (a + n + k + 1)⁻¹ ^ 2 • pathDeficit R n x Φ k y) =
        (a + n + k + 1)⁻¹ ^ 2 • (pathCovariance R n x Φ k y - pathDeficit R n x Φ k y) := by
    module
  rw [h3, map_smul, map_sub]
  exact (ContinuousLinearMap.le_def.1 h2).smul_of_nonneg (sq_nonneg _)

 
theorem integral_pathDeficit_le (k : ℕ) :
    ((∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x : Operator H) : H →L[ℝ] H) ≤
      ((∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x : Operator H) :
        H →L[ℝ] H) := by
  have h1 := integrable_pathDeficit R ha n x hΦ hi k
  have h2 := integrable_pathCovariance R ha n x hΦ hi k
  rw [ContinuousLinearMap.le_def, ← map_sub, ← integral_sub h2 h1]
  refine integral_isPositive (h2.sub h1) ?_
  filter_upwards [ae_pathDeficit_le R ha n x hΦ hi k] with y hy
  rw [map_sub]
  exact ContinuousLinearMap.le_def.1 hy

 
theorem integral_pathCovariance_succ (k : ℕ) :
    ∫ y, pathCovariance R n x Φ (k + 1) y ∂continuation (R.future n) x =
      (1 - (a + n + k + 1)⁻¹ ^ 2) • ∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x +
        (a + n + k + 1)⁻¹ ^ 2 • ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x := by
  exact (integral_condExp ((futureFiltration E x).le k)).symm.trans
    ((integral_congr_ae (condExp_pathCovariance_step R ha n x hΦ hi k)).trans
      (integral_combination (integrable_pathCovariance R ha n x hΦ hi k)
        (integrable_pathDeficit R ha n x hΦ hi k) _ _))

 
theorem integral_pathCovariance_succ_le (k : ℕ) :
    ((∫ y, pathCovariance R n x Φ (k + 1) y ∂continuation (R.future n) x : Operator H) :
        H →L[ℝ] H) ≤
      ((∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x : Operator H) :
        H →L[ℝ] H) := by
  set A := ∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x with hA
  set D := ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x with hD
  rw [integral_pathCovariance_succ R ha n x hΦ hi k, ← hA, ← hD, ContinuousLinearMap.le_def,
    ← map_sub]
  have h1 : A - ((1 - (a + n + k + 1)⁻¹ ^ 2) • A + (a + n + k + 1)⁻¹ ^ 2 • D) =
      (a + n + k + 1)⁻¹ ^ 2 • (A - D) := by
    module
  rw [h1, map_smul, map_sub]
  exact (ContinuousLinearMap.le_def.1
    (integral_pathDeficit_le R ha n x hΦ hi k)).smul_of_nonneg (sq_nonneg _)

omit ha hΦ hi [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem integral_pathCovariance_zero :
    ∫ y, pathCovariance R n x Φ 0 y ∂continuation (R.future n) x =
      covariance (R.opinion n x) Φ := by
  have h1 (y : ℕ → E) : pathCovariance R n x Φ 0 y = covariance (R.opinion n x) Φ := by
    rw [pathCovariance, show withStart x 0 y = start x from Prod.ext rfl (Subsingleton.elim _ _),
      R.future_zero]
  simp only [h1, integral_const, probReal_univ, one_smul]

 
theorem integral_pathCovariance_le (k : ℕ) :
    ((∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x : Operator H) : H →L[ℝ] H) ≤
      (covariance (R.opinion n x) Φ : H →L[ℝ] H) := by
  induction k with
  | zero => rw [integral_pathCovariance_zero]
  | succ k ih => exact (integral_pathCovariance_succ_le R ha n x hΦ hi k).trans ih



theorem expected_covariance_order (k : ℕ) :
    0 ≤ ((∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x : Operator H) : H →L[ℝ] H) ∧
      ((∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x : Operator H) : H →L[ℝ] H) ≤
        ((∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x : Operator H) :
          H →L[ℝ] H) ∧
      ((∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x : Operator H) :
          H →L[ℝ] H) ≤ (covariance (R.opinion n x) Φ : H →L[ℝ] H) := by
  refine ⟨?_, integral_pathDeficit_le R ha n x hΦ hi k, integral_pathCovariance_le R ha n x hΦ hi k⟩
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact integral_isPositive (integrable_pathDeficit R ha n x hΦ hi k)
    (ae_deficit_isPositive R ha n x hΦ hi k)

 
theorem trace_integral_pathDeficit_le (k : ℕ) :
    trace (∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x) ≤
      trace (covariance (R.opinion n x) Φ) := by
  have h1 := expected_covariance_order R ha n x hΦ hi k
  have h2 := ContinuousLinearMap.le_def.1 (h1.2.1.trans h1.2.2)
  rw [← map_sub] at h2
  have h3 := norm_eq_trace h2
  rw [map_sub] at h3
  linarith [norm_nonneg (covariance (R.opinion n x) Φ -
    ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x)]

omit hΦ hi [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [StandardBorelSpace E] [Nonempty E] in
theorem weight_pos (N k : ℕ) :
    0 < ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ := by positivity

omit hΦ hi [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [StandardBorelSpace E] [Nonempty E] in
 
theorem hasSum_tail_weights (N : ℕ) :
    HasSum (fun k : ℕ => ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹)
      (a + n + N + 1)⁻¹ := by
  refine (hasSum_weights (t := a + n + N + 1) (by positivity)).congr_fun fun k => ?_
  push_cast
  ring_nf

theorem hasSum_lossTail (N : ℕ) :
    HasSum (fun k : ℕ => ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ •
      ∫ y, pathDeficit R n x Φ (N + k) y ∂continuation (R.future n) x)
      (lossTail R n x Φ N) := by
  have h1 := (summable_norm_expected_deficit R ha n x hΦ hi).comp_injective
    (add_right_injective N)
  exact (Summable.of_norm h1).hasSum

 
theorem norm_tail (N : ℕ) : ‖lossTail R n x Φ N‖ =
    ∑' k : ℕ, ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ *
      ∫ y, R.stepDeficit Φ n (N + k) (withStart x (N + k) y) ∂continuation (R.future n) x := by
  have h1 := hasSum_lossTail R ha n x hΦ hi N
  have h2 (k : ℕ) : ((((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ •
      ∫ y, pathDeficit R n x Φ (N + k) y ∂continuation (R.future n) x : Operator H) :
        H →L[ℝ] H).IsPositive := by
    rw [map_smul]
    exact (integral_isPositive (integrable_pathDeficit R ha n x hΦ hi (N + k))
      (ae_deficit_isPositive R ha n x hΦ hi (N + k))).smul_of_nonneg (weight_pos ha n N k).le
  rw [norm_eq_trace (hasSum_isPositive h1 h2), ← (trace.hasSum h1).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [map_smul, trace_integral_pathDeficit R ha n x hΦ hi, smul_eq_mul]



theorem tail_le (N : ℕ) : ‖lossTail R n x Φ N‖ ≤
    trace (covariance (R.opinion n x) Φ) / (a + n + N + 1) := by
  have h1 := hasSum_tail_weights ha n N
  rw [norm_tail R ha n x hΦ hi N, div_eq_inv_mul, ← h1.tsum_eq, ← tsum_mul_right]
  have h2 (k : ℕ) : ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ *
      ∫ y, R.stepDeficit Φ n (N + k) (withStart x (N + k) y) ∂continuation (R.future n) x ≤
        ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ *
          trace (covariance (R.opinion n x) Φ) := by
    refine mul_le_mul_of_nonneg_left ?_ (weight_pos ha n N k).le
    rw [← trace_integral_pathDeficit R ha n x hΦ hi]
    exact trace_integral_pathDeficit_le R ha n x hΦ hi (N + k)
  have h3 : Summable fun k : ℕ => ((a + n + (N + k : ℕ) + 1) * (a + n + (N + k : ℕ) + 2))⁻¹ *
      trace (covariance (R.opinion n x) Φ) := h1.summable.mul_right _
  refine Summable.tsum_le_tsum h2 (h3.of_nonneg_of_le (fun k => ?_) h2) h3
  refine mul_nonneg (weight_pos ha n N k).le ?_
  rw [← trace_integral_pathDeficit R ha n x hΦ hi, ← norm_eq_trace]
  · exact norm_nonneg _
  · exact ContinuousLinearMap.nonneg_iff_isPositive.1
      (expected_covariance_order R ha n x hΦ hi (N + k)).1

 
theorem tail_eq_zero {c : H} (hc : Φ =ᵐ[R.opinion n x] fun _ => c) (N : ℕ) :
    lossTail R n x Φ N = 0 := by
  have h1 : trace (covariance (R.opinion n x) Φ) = 0 := by
    have h2 : ∫ y, Φ y ∂R.opinion n x = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    have h3 : ∫ y, ‖Φ y‖ ^ 2 ∂R.opinion n x = ‖c‖ ^ 2 := by
      rw [integral_congr_ae (hc.mono fun y hy => show ‖Φ y‖ ^ 2 = ‖c‖ ^ 2 by rw [hy]),
        integral_const, probReal_univ, one_smul]
    rw [trace_covariance hi, featureVariance, h2, h3, sub_self]
  have h2 := tail_le R ha n x hΦ hi N
  rw [h1, zero_div] at h2
  exact norm_le_zero_iff.1 h2

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem tail_add_const (c : H) (N : ℕ) :
    lossTail R n x (fun y => Φ y + c) N = lossTail R n x Φ N := by
  refine tsum_congr fun k => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_history_memLp R ha n x hΦ hi (N + k)] with y hy
  exact deficit_add_const ((R.harmonicSteps n).invariant (N + k) _) hΦ hy c

omit hΦ ha [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem trace_covariance_add_const (c : H) :
    trace (covariance (R.opinion n x) fun y => Φ y + c) = trace (covariance (R.opinion n x) Φ) := by
  rw [covariance_add_const hi c]

omit hΦ hi ha [StandardBorelSpace E] [Nonempty E] in


theorem future_eq_of_freeze (ha : 0 ≤ a) (hK : ∀ k (z : History (Fin n → E) E k) (e : E),
    R.futureSmoothing n k (z, e) = R.future n k z) (k : ℕ) (y : ℕ → E) :
    R.future n k (withStart x k y) = R.opinion n x := by
  exact R.future_eq_of_freeze_path ha n x y (fun i ↦ hK i _ _) k



theorem tail_eq_of_freeze (hK : ∀ k (z : History (Fin n → E) E k) (e : E),
    R.futureSmoothing n k (z, e) = R.future n k z) (N : ℕ) :
    ‖lossTail R n x Φ N‖ = trace (covariance (R.opinion n x) Φ) / (a + n + N + 1) := by
  have h1 (k : ℕ) (y : ℕ → E) : pathDeficit R n x Φ k y = covariance (R.opinion n x) Φ := by
    have h2 (e : E) : (R.futureSmoothing n k).sectR (withStart x k y) e = R.opinion n x := by
      rw [Kernel.sectR_apply, hK, future_eq_of_freeze R n x ha.le hK]
    rw [pathDeficit, deficit]
    simp only [h2, integral_const, probReal_univ, one_smul]
  have h3 (k : ℕ) : ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂continuation (R.future n) x =
      trace (covariance (R.opinion n x) Φ) := by
    rw [← trace_integral_pathDeficit R ha n x hΦ hi]
    simp only [h1, integral_const, probReal_univ, one_smul]
  rw [norm_tail R ha n x hΦ hi N]
  simp only [h3]
  rw [tsum_mul_right, (hasSum_tail_weights ha n N).tsum_eq, div_eq_inv_mul]

end Continuation

end CovarianceLoss.PrintedSteps
