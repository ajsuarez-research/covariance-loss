import CovarianceLoss.GaussianInterval.HarmonicCoverage












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} {K : Kernel E E} {a : ℝ}



structure IsCellKernel (Q₀ : Measure E) (K : Kernel E E) : Prop where
  invariant : K ∘ₘ Q₀ = Q₀
  carried : ∀ x, ∀ᵐ y ∂(K x), K y = K x

 
noncomputable def cellOpinion (Q₀ : Measure E) (K : Kernel E E) (a : ℝ) (n : ℕ) :
    Kernel (Fin n → E) E where
  toFun x := ENNReal.ofReal (a / (a + n)) • Q₀ + ∑ i, ENNReal.ofReal (a + n)⁻¹ • K (x i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
    exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
      ((K.measurable_coe hs).comp (measurable_pi_apply i)).const_mul _)

theorem cellOpinion_apply (n : ℕ) (x : Fin n → E) : cellOpinion Q₀ K a n x =
    ENNReal.ofReal (a / (a + n)) • Q₀ + ∑ i, ENNReal.ofReal (a + n)⁻¹ • K (x i) :=
  rfl

variable [IsProbabilityMeasure Q₀] [IsMarkovKernel K]

theorem isMarkovKernel_cellOpinion (ha : 0 < a) (n : ℕ) :
    IsMarkovKernel (cellOpinion Q₀ K a n) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have hn : (0 : ℝ) < a + n := by positivity
  rw [cellOpinion_apply]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul,
    measure_univ, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  field_simp

omit [IsProbabilityMeasure Q₀] in
theorem IsCellKernel.comp_apply_self (hK : IsCellKernel Q₀ K) (x : E) : K ∘ₘ K x = K x := by
  ext s hs
  rw [Measure.bind_apply hs K.aemeasurable]
  have h : (fun y => K y s) =ᵐ[K x] fun _ => K x s := by
    filter_upwards [hK.carried x] with y hy
    rw [hy]
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

omit [IsProbabilityMeasure Q₀] in
theorem IsCellKernel.comp_cellOpinion (hK : IsCellKernel Q₀ K) (n : ℕ) (x : Fin n → E) :
    K ∘ₘ cellOpinion Q₀ K a n x = cellOpinion Q₀ K a n x := by
  ext s hs
  have h0 : ∫⁻ y, K y s ∂Q₀ = Q₀ s := by
    rw [← Measure.bind_apply hs K.aemeasurable, hK.invariant]
  have h1 (i : Fin n) : ∫⁻ y, K y s ∂(K (x i)) = K (x i) s := by
    rw [← Measure.bind_apply hs K.aemeasurable, hK.comp_apply_self]
  rw [Measure.bind_apply hs K.aemeasurable, cellOpinion_apply, lintegral_add_measure,
    lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, h0, h1, add_apply, smul_apply,
    sum_apply, smul_eq_mul]

 
noncomputable def HarmonicRule.ofCellKernel (ha : 0 < a) (hK : IsCellKernel Q₀ K) :
    HarmonicRule E a where
  opinion := cellOpinion Q₀ K a
  smoothing _ := K.comap Prod.snd measurable_snd
  markov_opinion := isMarkovKernel_cellOpinion ha
  markov_smoothing _ := inferInstance
  invariant n x := by
    have h : (K.comap Prod.snd measurable_snd : Kernel ((Fin n → E) × E) E).sectR x = K := by
      ext y : 1
      rw [Kernel.sectR_apply, Kernel.comap_apply]
    rw [h]
    exact hK.comp_cellOpinion n x
  update n x y := by
    have hn : (0 : ℝ) < a + n := by positivity
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 : 0 ≤ 1 - (a + n + 1)⁻¹ := by
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ (by linarith)
    have h3 : a / (a + (n + 1 : ℕ)) = (1 - (a + n + 1)⁻¹) * (a / (a + n)) := by
      push_cast
      field_simp
      ring
    have h4 : (a + (n + 1 : ℕ))⁻¹ = (1 - (a + n + 1)⁻¹) * (a + n)⁻¹ := by
      push_cast
      field_simp
      ring
    have h5 : (a + (n + 1 : ℕ))⁻¹ = (a + n + 1)⁻¹ := by
      push_cast
      ring
    rw [cellOpinion_apply, cellOpinion_apply, Kernel.comap_apply, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [h3, ← add_assoc, smul_add, smul_smul, Finset.smul_sum, ← ENNReal.ofReal_mul h2]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← ENNReal.ofReal_mul h2, h4]
    · rw [h5]

 
noncomputable def cellMean (K : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(K x)

variable {f : E → ℝ} {B : ℝ}

omit [IsMarkovKernel K] in
theorem measurable_cellMean (hf : Measurable f) : Measurable (cellMean K f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem abs_cellMean_le (hB : ∀ x, |f x| ≤ B) (x : E) : |cellMean K f x| ≤ B :=
  abs_integral_le_of_abs_le hB

omit [IsProbabilityMeasure Q₀] [IsMarkovKernel K] in
theorem IsCellKernel.cellMean_ae (hK : IsCellKernel Q₀ K) (f : E → ℝ) (x : E) :
    ∀ᵐ y ∂(K x), cellMean K f y = cellMean K f x := by
  filter_upwards [hK.carried x] with y hy
  rw [cellMean, cellMean, hy]

omit [IsProbabilityMeasure Q₀] in
 
theorem IsCellKernel.variance_cellMean (hK : IsCellKernel Q₀ K) (f : E → ℝ) (x : E) :
    Var[cellMean K f; K x] = 0 := by
  rw [variance_congr (hK.cellMean_ae f x), variance_eq_integral aemeasurable_const]
  simp

theorem integral_cellOpinion (ha : 0 < a) {φ : E → ℝ} (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B)
    (n : ℕ) (x : Fin n → E) : ∫ y, φ y ∂(cellOpinion Q₀ K a n x) =
      a / (a + n) * ∫ y, φ y ∂Q₀ + (a + n)⁻¹ * ∑ i, cellMean K φ (x i) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] (c : ℝ) :
      Integrable φ (ENNReal.ofReal c • q) :=
    (integrable_of_abs_le hφ hB).smul_measure ENNReal.ofReal_ne_top
  rw [cellOpinion_apply, integral_add_measure (hi _ _) (integrable_finsetSum_measure.2
    fun i _ => hi _ _), integral_finsetSum_measure fun i _ => hi _ _]
  simp only [integral_smul_measure, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), Finset.mul_sum]
  rfl

 
noncomputable def cellVariance (K : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  Var[f; K x]

namespace HarmonicRule

variable (ha : 0 < a) (hK : IsCellKernel Q₀ K)

theorem ofCellKernel_opinion (n : ℕ) (x : Fin n → E) :
    (ofCellKernel ha hK).opinion n x = cellOpinion Q₀ K a n x :=
  rfl

theorem comp_ofCellKernel_opinion (n : ℕ) (x : Fin n → E) :
    K ∘ₘ (ofCellKernel ha hK).opinion n x = (ofCellKernel ha hK).opinion n x :=
  hK.comp_cellOpinion n x

 
theorem integral_ofCellKernel_opinion (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) : ∫ y, f y ∂((ofCellKernel ha hK).opinion n x) =
      a / (a + n) * ∫ y, f y ∂Q₀ + (a + n)⁻¹ * ∑ i, cellMean K f (x i) :=
  integral_cellOpinion ha hf hB n x

 
theorem integral_cellMean_opinion (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) : ∫ y, cellMean K f y ∂((ofCellKernel ha hK).opinion n x) =
      ∫ y, f y ∂((ofCellKernel ha hK).opinion n x) :=
  HilbertCoupling.invariant_average (comp_ofCellKernel_opinion ha hK n x)
    (integrable_of_abs_le hf hB)

 
theorem pathMean_cellMean (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    pathMean ((ofCellKernel ha hK).future n) (cellMean K f) x =
      pathMean ((ofCellKernel ha hK).future n) f x := by
  funext k ω
  exact integral_cellMean_opinion ha hK hf hB (n + k) _

 
theorem futureLoss_cellMean (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    (ofCellKernel ha hK).futureLoss (cellMean K f) n x = 0 := by
  have h (k : ℕ) (ω : ℕ → E) : pathStepLoss ((ofCellKernel ha hK).future n)
      ((ofCellKernel ha hK).futureSmoothing n) (cellMean K f) x k ω = 0 := by
    have h1 (y : E) :
        Var[cellMean K f; (ofCellKernel ha hK).futureSmoothing n k (withStart x k ω, y)] = 0 :=
      hK.variance_cellMean f y
    simp only [pathStepLoss, h1, integral_zero]
  simp only [futureLoss, pathLoss, h, integral_zero, zero_div, tsum_zero, mul_zero]

 
theorem variance_opinion_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    Var[f; (ofCellKernel ha hK).opinion n x] - Var[cellMean K f; (ofCellKernel ha hK).opinion n x] =
      ∫ y, cellVariance K f y ∂((ofCellKernel ha hK).opinion n x) := by
  have h : HilbertCoupling.kernelLoss ((ofCellKernel ha hK).opinion n x) K f =
      HilbertCoupling.featureVariance ((ofCellKernel ha hK).opinion n x) f -
        HilbertCoupling.featureVariance ((ofCellKernel ha hK).opinion n x) (cellMean K f) :=
    (HilbertCoupling.invariant_variance (comp_ofCellKernel_opinion ha hK n x)
      (memLp_two_of_abs_le hf hB)).2.2.1
  rw [featureVariance_eq_variance (memLp_two_of_abs_le hf hB), featureVariance_eq_variance
    (memLp_two_of_abs_le (measurable_cellMean hf) (abs_cellMean_le hB))] at h
  rw [← h, HilbertCoupling.kernelLoss]
  exact integral_congr_ae (ae_of_all _ fun y =>
    featureVariance_eq_variance (memLp_two_of_abs_le hf hB))

variable [StandardBorelSpace E] [Nonempty E]

 
theorem terminalLaw_cellMean (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    (ofCellKernel ha hK).terminalLaw (cellMean K f) n x =
      (ofCellKernel ha hK).terminalLaw f n x := by
  rw [terminalLaw_apply _ hf, terminalLaw_apply _ (measurable_cellMean hf)]
  congr 1
  funext ω
  rw [pathTerminal, pathTerminal, pathMean_cellMean ha hK hf hB]



theorem second_moment_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    ∫ z, (√n * (z - ∫ y, f y ∂((ofCellKernel ha hK).opinion n x))) ^ 2
        ∂((ofCellKernel ha hK).terminalLaw f n x) =
      n / (a + n + 1) * Var[cellMean K f; (ofCellKernel ha hK).opinion n x] := by
  have h := (ofCellKernel ha hK).covariance_loss_identity ha (measurable_cellMean hf)
    (abs_cellMean_le (K := K) hB) n x
  rwa [terminalLaw_cellMean ha hK hf hB, integral_cellMean_opinion ha hK hf hB,
    futureLoss_cellMean, sub_zero] at h



theorem futureLoss_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) : (ofCellKernel ha hK).futureLoss f n x =
      n / (a + n + 1) * ∫ y, cellVariance K f y ∂((ofCellKernel ha hK).opinion n x) := by
  have h1 := (ofCellKernel ha hK).covariance_loss_identity ha hf hB n x
  rw [second_moment_ofCellKernel ha hK hf hB] at h1
  rw [← variance_opinion_sub ha hK hf hB]
  linarith

end HarmonicRule

end CovarianceLoss.GaussianInterval
