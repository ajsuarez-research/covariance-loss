import CovarianceLoss.PrintedSteps.MidpointLaw











namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

 
noncomputable def blendLaw (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] (t : ℝ)
    (Φ : E → H) : Measure H :=
  (stickLaw s hs q).map fun p : ProbabilityMeasure E =>
    (1 - t) • ∫ y, Φ y ∂q + t • ∫ y, Φ y ∂(p : Measure E)

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] [StandardBorelSpace E]
  [Nonempty E] in
 
theorem blendLaw_half (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] (Φ : E → H) :
    blendLaw s hs q (1 / 2) Φ = midpointLaw s hs q Φ := by
  unfold blendLaw midpointLaw
  congr 1
  funext p
  rw [smul_add]
  norm_num

 
noncomputable def retainedVariance (n : ℕ) (x : Fin n → E) (Φ : E → H) : ℝ :=
  ∫ θ, ‖θ - ∫ y, Φ y ∂(R.opinion n x)‖ ^ 2
    ∂((continuation (R.future n) x).map (R.terminalFeature Φ n x))

 
theorem transport_blendLaw_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (t : ℝ) :
    quadraticTransportSq (blendLaw (a + n) (by positivity) (R.opinion n x) t Φ)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal (t ^ 2 * (featureVariance (R.opinion n x) Φ / (a + n + 1)) +
        (1 - 2 * t) * retainedVariance R n x Φ) := by
  obtain ⟨Ω, m, m₀, μ, V, hm, hμ, hV, h1, h2, h3⟩ := exists_terminal_coupling R ha n x hΦ hi
  have hU : MemLp μ[V | m] 2 μ := hV.condExp (by norm_num)
  have hr : retainedVariance R n x Φ =
      ∫ ω, ‖μ[V | m] ω - ∫ y, Φ y ∂(R.opinion n x)‖ ^ 2 ∂μ := by
    have hd : Continuous fun θ : H => ‖θ - ∫ y, Φ y ∂(R.opinion n x)‖ ^ 2 :=
      (continuous_id.sub continuous_const).norm.pow 2
    rw [retainedVariance, h1, integral_map hU.aestronglyMeasurable.aemeasurable
      hd.aestronglyMeasurable]
  rw [hr]
  set c := ∫ y, Φ y ∂(R.opinion n x) with hc
  have hh : Measurable fun y : H => (1 - t) • c + t • y := by fun_prop
  have h4 : blendLaw (a + n) (by positivity) (R.opinion n x) t Φ =
      μ.map fun ω => (1 - t) • c + t • V ω := h2 _ hh
  have hW : MemLp (fun ω => (1 - t) • c + t • V ω) 2 μ := (memLp_const _).add (hV.const_smul _)
  rw [h1, h4]
  refine (quadraticTransportSq_upper hW hU).trans (ENNReal.ofReal_le_ofReal ?_)
  have h5 := orthogonality_cost hm hV (U := μ[V | m]) EventuallyEq.rfl c
  have h6 (ω : Ω) : ‖(1 - t) • c + t • V ω - μ[V | m] ω‖ ^ 2 =
      (t ^ 2 - t) * ‖V ω - c‖ ^ 2 +
        ((1 - t) * ‖μ[V | m] ω - c‖ ^ 2 + t * ‖V ω - μ[V | m] ω‖ ^ 2) := by
    have e1 : (1 - t) • c + t • V ω - μ[V | m] ω = t • (V ω - c) - (μ[V | m] ω - c) := by module
    have e2 : V ω - μ[V | m] ω = (V ω - c) - (μ[V | m] ω - c) := by abel
    rw [e1, e2, norm_sub_sq_real (t • (V ω - c)) (μ[V | m] ω - c),
      norm_sub_sq_real (V ω - c) (μ[V | m] ω - c), norm_smul, real_inner_smul_left, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have i1 : Integrable (fun ω => (t ^ 2 - t) * ‖V ω - c‖ ^ 2) μ :=
    (hV.sub (memLp_const c)).norm.integrable_sq.const_mul _
  have i2 : Integrable (fun ω => (1 - t) * ‖μ[V | m] ω - c‖ ^ 2) μ :=
    (hU.sub (memLp_const c)).norm.integrable_sq.const_mul _
  have i3 : Integrable (fun ω => t * ‖V ω - μ[V | m] ω‖ ^ 2) μ :=
    (hV.sub hU).norm.integrable_sq.const_mul _
  have i4 : Integrable (fun ω => (1 - t) * ‖μ[V | m] ω - c‖ ^ 2 +
      t * ‖V ω - μ[V | m] ω‖ ^ 2) μ := i2.add i3
  simp only [h6]
  rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul, h5, h3]
  refine le_of_eq ?_
  ring




theorem transport_blendLaw_le_of_mem_Icc (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) {α β t : ℝ}
    (ht : t = max α (min β (1 / 2))) (hαβ : α ≤ β)
    (h1 : α * (featureVariance (R.opinion n x) Φ / (a + n + 1)) ≤ retainedVariance R n x Φ)
    (h2 : retainedVariance R n x Φ ≤ β * (featureVariance (R.opinion n x) Φ / (a + n + 1))) :
    quadraticTransportSq (blendLaw (a + n) (by positivity) (R.opinion n x) t Φ)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal (t * (1 - t) * (featureVariance (R.opinion n x) Φ / (a + n + 1))) := by
  refine (transport_blendLaw_le R ha n x hΦ hi t).trans (ENNReal.ofReal_le_ofReal ?_)
  set v := featureVariance (R.opinion n x) Φ / (a + n + 1) with hv
  set r := retainedVariance R n x Φ with hr
  have key : (1 - 2 * t) * (r - t * v) ≤ 0 := by
    rcases le_total β (1 / 2) with hβ | hβ
    · have h3 : t = β := by rw [ht, min_eq_left hβ, max_eq_right hαβ]
      rw [h3]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · rw [min_eq_right hβ] at ht
      rcases le_total α (1 / 2) with hα | hα
      · rw [max_eq_right hα] at ht
        rw [ht]
        norm_num
      · rw [max_eq_left hα] at ht
        rw [ht]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith [key]



theorem transport_blendLaw_le_of_loss (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h1 : (1 - ε) * (featureVariance (R.opinion n x) Φ / (a + n + 1)) ≤
      retainedVariance R n x Φ) :
    quadraticTransportSq (blendLaw (a + n) (by positivity) (R.opinion n x) (1 - ε) Φ)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal (ε * (1 - ε) * (featureVariance (R.opinion n x) Φ / (a + n + 1))) := by
  refine (transport_blendLaw_le R ha n x hΦ hi (1 - ε)).trans (ENNReal.ofReal_le_ofReal ?_)
  set v := featureVariance (R.opinion n x) Φ / (a + n + 1) with hv
  set r := retainedVariance R n x Φ with hr
  have key : (1 - 2 * (1 - ε)) * (r - (1 - ε) * v) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith [key]

end CovarianceLoss.PrintedSteps
