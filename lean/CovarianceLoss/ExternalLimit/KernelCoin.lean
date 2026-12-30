import CovarianceLoss.ExternalLimit.BenvenisteTheorem
import CovarianceLoss.ExternalLimit.NonsmoothCoin
























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Matrix FixedPartition GaussianInterval
  CovarianceLoss.CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Independent

variable {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]




theorem hasCondDistrib_coordinate {𝒵 : Type*} [MeasurableSpace 𝒵]
    {x : (n : ℕ) → (Fin n → E) → 𝒵} (hx : ∀ n, Measurable (x n)) (n : ℕ) :
    HasCondDistrib (fun ω : ℕ → E => ω n) (fun ω (i : Fin (n + 1)) => x i (samplePrefix i ω))
      ((Kernel.const 𝒵 P).comap (fun p : Fin (n + 1) → 𝒵 => p (Fin.last n))
        (measurable_pi_apply _)) (Measure.infinitePi fun _ : ℕ => P) := by
  let G : (Fin n → E) → Fin (n + 1) → 𝒵 := fun z i =>
    x i fun j : Fin i => z (Fin.castLE (Nat.lt_succ_iff.1 i.2) j)
  have h1 : Measurable G :=
    Measurable.of_eval fun i => (hx i).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have h3 := hasCondDistrib_next P n
  have h4 : Kernel.const (Fin n → E) P = ((Kernel.const 𝒵 P).comap
      (fun p : Fin (n + 1) → 𝒵 => p (Fin.last n)) (measurable_pi_apply _)).comap G h1 := rfl
  rw [h4] at h3
  exact h3.comp_right

variable {m : Type*} [Fintype m] {h : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
  {ξ : E → EuclideanSpace ℝ m}



theorem meanField_const_add (hξ : Integrable ξ P) (hmean : ∫ y, ξ y ∂P = 0)
    (x : EuclideanSpace ℝ m) :
    meanField (Kernel.const (EuclideanSpace ℝ m) P) (fun p => h p.1 + ξ p.2) x = h x := by
  show ∫ y, (h x + ξ y) ∂(Kernel.const (EuclideanSpace ℝ m) P x) = h x
  rw [Kernel.const_apply, integral_add (integrable_const _) hξ, integral_const, probReal_univ,
    one_smul, hmean, add_zero]

 
theorem centred_const_add (hξ : Integrable ξ P) (hmean : ∫ y, ξ y ∂P = 0)
    (p : EuclideanSpace ℝ m × E) :
    centred (Kernel.const (EuclideanSpace ℝ m) P) (fun p => h p.1 + ξ p.2) p = ξ p.2 := by
  rw [centred, meanField_const_add P hξ hmean]
  exact add_sub_cancel_left _ _



theorem covField_const_add (hξ : Integrable ξ P) (hmean : ∫ y, ξ y ∂P = 0)
    (x : EuclideanSpace ℝ m) :
    covField (Kernel.const (EuclideanSpace ℝ m) P) (fun p => h p.1 + ξ p.2) x =
      Matrix.of fun i j => ∫ y, ξ y i * ξ y j ∂P := by
  unfold covField
  simp only [centred_const_add P hξ hmean, Kernel.const_apply]

end Independent

section Coin

 
noncomputable def coinField (p : EuclideanSpace ℝ (Fin 1) × Bool) : EuclideanSpace ℝ (Fin 1) :=
  kinkField p.1 + signVector p.2

 
theorem measurable_coinField : Measurable coinField :=
  (continuous_kinkField.measurable.comp measurable_fst).add
    (measurable_signVector.comp measurable_snd)

 
theorem integrable_signVector : Integrable signVector fairCoin :=
  Integrable.of_bound measurable_signVector.aestronglyMeasurable 1
    (ae_of_all _ norm_signVector_le)

 
theorem meanField_coinField :
    meanField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField = kinkField :=
  funext fun x => meanField_const_add fairCoin integrable_signVector integral_signVector x

 
theorem covField_coinField (x : EuclideanSpace ℝ (Fin 1)) :
    covField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField x = 1 := by
  have h0 := covField_const_add fairCoin (h := kinkField) integrable_signVector
    integral_signVector x
  have h1 (b : Bool) : signVector b 0 * signVector b 0 = 1 := by
    have h2 : signVector b 0 = signFeature b := by simp [signVector]
    rw [h2, ← sq, signFeature_sq]
  refine h0.trans ?_
  ext i j
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  rw [Matrix.of_apply, Matrix.one_apply_eq]
  simp only [h1]
  rw [integral_const, probReal_univ, one_smul]

 
theorem lintegral_eNorm_coinField_le {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ ≤ 1) :
    ∫⁻ b, ‖coinField (x, b)‖ₑ ^ (2 + 1 : ℝ)
      ∂(Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin x) ≤ ((27 : ℝ≥0) : ℝ≥0∞) := by
  have hk : ‖kinkField x‖ ≤ 2 := by
    rw [kinkField, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg zero_le_one (le_min (norm_nonneg _) zero_le_one))]
    calc (1 + min ‖x‖ 1) * ‖x‖ ≤ (1 + 1) * 1 :=
          mul_le_mul (by linarith [min_le_right ‖x‖ 1]) hx (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hb (b : Bool) : ‖coinField (x, b)‖ₑ ^ (2 + 1 : ℝ) ≤ 27 := by
    have h1 : ‖coinField (x, b)‖ ≤ 3 := by
      calc ‖kinkField x + signVector b‖ ≤ ‖kinkField x‖ + ‖signVector b‖ := norm_add_le _ _
        _ ≤ 2 + 1 := add_le_add hk (norm_signVector_le b)
        _ = 3 := by norm_num
    have h2 : ‖coinField (x, b)‖ₑ ≤ 3 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq (ENNReal.ofReal_ofNat 3))
    calc ‖coinField (x, b)‖ₑ ^ (2 + 1 : ℝ) ≤ (3 : ℝ≥0∞) ^ (2 + 1 : ℝ) :=
          ENNReal.rpow_le_rpow h2 (by norm_num)
      _ = 27 := by
          rw [show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          norm_num
  calc ∫⁻ b, ‖coinField (x, b)‖ₑ ^ (2 + 1 : ℝ)
        ∂(Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin x) ≤
        ∫⁻ _, 27 ∂(Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin x) := lintegral_mono hb
    _ = ((27 : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_const, measure_univ, mul_one, ENNReal.coe_ofNat]

 
theorem half_lt_re_spectrum_one {z : ℂ}
    (hz : z ∈ spectrum ℂ ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom)) :
    (2 : ℝ)⁻¹ < z.re := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    rw [map_one]
    ext i j
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    simp
  rw [h1, spectrum.scalar_eq, Set.mem_singleton_iff] at hz
  rw [hz, Complex.one_re]
  norm_num







theorem tendstoInDistribution_kinkState_signVector_of_kernel {a : ℝ} (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool) => (√((a + (n : ℝ))⁻¹))⁻¹ • kinkState a signVector n ω) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => fairCoin)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hcond : cond (Measure.infinitePi fun _ : ℕ => fairCoin)
      {ω | Tendsto (fun q => kinkState a signVector q ω) atTop (𝓝 0)} =
        Measure.infinitePi fun _ : ℕ => fairCoin :=
    cond_eq_self_of_ae_mem (ae_tendsto_kinkState ha measurable_signVector norm_signVector_le
      integral_signVector)
  have hprob : IsProbabilityMeasure (cond (Measure.infinitePi fun _ : ℕ => fairCoin)
      {ω | Tendsto (fun q => kinkState a signVector q ω) atTop (𝓝 0)}) := by
    rw [hcond]
    infer_instance
  have hrec (n : ℕ) (ω : ℕ → Bool) : kinkState a signVector (n + 1) ω =
      kinkState a signVector n ω +
        (a + ((n + 1 : ℕ) : ℝ))⁻¹ • coinField (kinkState a signVector n ω, ω n) := by
    rw [kinkState_succ, coinField, smul_add, add_assoc]
  have hmom : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ∫⁻ b, ‖coinField (x, b)‖ₑ ^ (2 + 1 : ℝ)
      ∂(Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin x) ≤ ((27 : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) one_pos] with x hx
    exact lintegral_eNorm_coinField_le (mem_closedBall_zero_iff.1 hx)
  have h0 : meanField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField 0 = 0 := by
    rw [meanField_coinField]
    exact kinkField_zero
  have hJ : HasFDerivAt (meanField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField)
      (toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (-1)) 0 := by
    rw [meanField_coinField]
    exact hasFDerivAt_kinkField
  have hR : ContinuousAt (covField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField)
      0 := by
    rw [funext covField_coinField]
    exact continuousAt_const
  have hpos : (covField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField 0).PosDef := by
    rw [covField_coinField]
    exact Matrix.PosDef.one
  have hV : lyapunovShift (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 + 1 * (lyapunovShift 1)ᵀ =
      covField (Kernel.const (EuclideanSpace ℝ (Fin 1)) fairCoin) coinField 0 := by
    rw [covField_coinField, Matrix.mul_one, Matrix.one_mul, lyapunovShift, transpose_sub,
      transpose_smul, transpose_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h := tendstoInDistribution_kernelRecursion_harmonic (X := fun n (ω : ℕ → Bool) => ω n)
    (A := 1) ha (measurable_kinkState a measurable_signVector) measurable_coinField hrec
    (fun n => hasCondDistrib_coordinate fairCoin (x := kinkPrefix a signVector)
      (measurable_kinkPrefix a measurable_signVector) n)
    one_pos hmom h0 hJ (fun z hz => half_lt_re_spectrum_one hz) hR hpos hV
  simp only [sub_zero] at h
  exact tendstoInDistribution_congr_measure hcond h

end Coin

end CovarianceLoss.ExternalLimit
