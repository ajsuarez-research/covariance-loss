import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.GaussianProjections
import CovarianceLoss.Intervention.IndependentVariance











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]



theorem integral_sq_empMean_sub {f : E → ℝ} (hf : Measurable f) (hi : MemLp f 2 P) {n : ℕ}
    (hn : 0 < n) :
    ∫ ω, (√n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) = Var[f; P] := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL (i : ℕ) : MemLp (fun ω : ℕ → E => f (ω i)) 2 (Measure.infinitePi fun _ : ℕ => P) :=
    (identDistrib_eval hf i).memLp_iff.2 hi
  have hsum : (∑ i ∈ range n, fun ω : ℕ → E => f (ω i)) =
      fun ω => ∑ i ∈ range n, f (ω i) := by
    funext ω
    rw [Finset.sum_apply]
  have hv : Var[(∑ i ∈ range n, fun ω : ℕ → E => f (ω i)); Measure.infinitePi fun _ : ℕ => P] =
      n * Var[f; P] := by
    rw [hsum, variance_sum_infinitePi (ζ := fun _ => f) (fun _ => hf) (fun _ => hi) n,
      sum_const, card_range, nsmul_eq_mul]
  have hm : ∫ ω, (∑ i ∈ range n, fun ω : ℕ → E => f (ω i)) ω
      ∂(Measure.infinitePi fun _ : ℕ => P) = n * ∫ y, f y ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    simp only [(identDistrib_eval (P := P) hf _).integral_eq, sum_const, card_range, nsmul_eq_mul]
  rw [variance_eq_integral (memLp_finsetSum' _ fun i _ => hL i).aemeasurable, hm] at hv
  have h1 (ω : ℕ → E) : (√n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P)) ^ 2 =
      (n : ℝ)⁻¹ * ((∑ i ∈ range n, fun ω : ℕ → E => f (ω i)) ω - n * ∫ y, f y ∂P) ^ 2 := by
    have h2 := smul_empiricalMean_samplePrefix f n ω
    rw [empiricalMean_real, smul_eq_mul] at h2
    rw [Finset.sum_apply, ← h2, ← mul_sub, mul_pow, mul_pow, Real.sq_sqrt n.cast_nonneg, sq (n : ℝ),
      mul_assoc, inv_mul_cancel_left₀ hn0]
  simp only [h1]
  rw [integral_const_mul, hv, inv_mul_cancel_left₀ hn0]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

omit [IsProbabilityMeasure P] in
theorem inner_empiricalMean_sub [CompleteSpace H] (hi : Integrable Φ P) (u : H) (n : ℕ)
    (x : Fin n → E) : ⟪u, √n • (empiricalMean Φ n x - ∫ y, Φ y ∂P)⟫ =
      √n * (empMean (fun y => ⟪u, Φ y⟫) n x - ∫ y, ⟪u, Φ y⟫ ∂P) := by
  rw [real_inner_smul_right, inner_sub_right, integral_inner hi, empiricalMean,
    real_inner_smul_right, inner_sum]
  rfl

theorem memLp_empiricalMean_sub (hi : MemLp Φ 2 P) (n : ℕ) :
    MemLp (fun ω : ℕ → E => √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)) 2
      (Measure.infinitePi fun _ : ℕ => P) := by
  have h (i : Fin n) : MemLp (fun ω : ℕ → E => Φ (samplePrefix n ω i)) 2
      (Measure.infinitePi fun _ : ℕ => P) :=
    hi.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i)
  exact (((memLp_finsetSum _ fun i _ => h i).const_smul _).sub (memLp_const _)).const_smul _

variable [CompleteSpace H] [SecondCountableTopology H]

 
theorem integral_sq_norm_empiricalMean_sub (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) {n : ℕ}
    (hn : 0 < n) :
    ∫ ω, ‖√n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)‖ ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) = featureVariance P Φ := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_orthonormal b.orthonormal
  refine (integral_parseval b (memLp_empiricalMean_sub hi n)).unique
    ((featureVariance_trace b hi).congr_fun fun j => ?_)
  have hj := hi.const_inner (𝕜 := ℝ) (b j)
  rw [featureVariance_eq_variance hj, ← integral_sq_empMean_sub
    (stronglyMeasurable_const.inner hΦ).measurable hj hn]
  simp only [inner_empiricalMean_sub (hi.integrable one_le_two), Real.norm_eq_abs, sq_abs]

variable [MeasurableSpace H] [BorelSpace H]




theorem tendstoInDistribution_empiricalMean_hilbert (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    {G : ProbabilityMeasure H} (hG : ∀ u : H, (G : Measure H).map (fun z => ⟪u, z⟫) =
      gaussianReal 0 (featureVariance P (fun y => ⟪u, Φ y⟫)).toNNReal) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) := by
  set S := Measure.infinitePi fun _ : ℕ => P
  set Z : ℕ → (ℕ → E) → H := fun n ω =>
    √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)
  have hL (n : ℕ) : MemLp (Z n) 2 S := memLp_empiricalMean_sub hi n
  have hZ (n : ℕ) : AEMeasurable (Z n) S := (hL n).aemeasurable
  let μ : ℕ → ProbabilityMeasure H := fun n => (S.map (Z n)).toProbabilityMeasure
  have hu (u : H) : MemLp (fun y => ⟪u, Φ y⟫) 2 P := hi.const_inner (𝕜 := ℝ) u
  have hum (u : H) : Measurable fun y => ⟪u, Φ y⟫ := (stronglyMeasurable_const.inner hΦ).measurable
  have hin (u : H) (n : ℕ) (ω : ℕ → E) : ⟪u, Z n ω⟫ =
      √n * (empMean (fun y => ⟪u, Φ y⟫) n (samplePrefix n ω) - ∫ y, ⟪u, Φ y⟫ ∂P) :=
    inner_empiricalMean_sub (hi.integrable one_le_two) u n _
  obtain ⟨Q, -, -, -, hQ, hlim⟩ := gaussian_limit_of_projections hi (μ := μ)
    (fun n => (memLp_map_measure_iff aestronglyMeasurable_id (hZ n)).2 (hL n))
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Measure.coe_toProbabilityMeasure, integral_map (hZ n) (by fun_prop)]
      exact (integral_sq_norm_empiricalMean_sub hΦ hi hn).symm))
    (fun u => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Measure.coe_toProbabilityMeasure, integral_map (hZ n) (by fun_prop),
        featureVariance_eq_variance (hu u), ← integral_sq_empMean_sub (hum u) (hu u) hn]
      simp only [hin, Real.norm_eq_abs, sq_abs, S]))
    (fun u => by
      have h := (tendstoInDistribution_empMean (hum u) (hu u) (HasLaw.id (μ := gaussianReal 0
        Var[fun y => ⟪u, Φ y⟫; P].toNNReal))).tendsto
      convert h using 2 with n
      · apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
          Measure.coe_toProbabilityMeasure,
          AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ n)]
        exact congrArg (S.map ·) (funext fun ω => hin u n ω)
      · apply ProbabilityMeasure.toMeasure_injective
        rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.map_id,
          featureVariance_eq_variance (hu u)])
  have he : Q = G := eq_of_inner_laws fun u => by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hQ, hG]
  refine ⟨hZ, aemeasurable_id, ?_⟩
  have h2 : ((G : Measure H).map id).toProbabilityMeasure = G := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, Measure.map_id]
  rw [h2, ← he]
  exact hlim

end CovarianceLoss.Intervention
