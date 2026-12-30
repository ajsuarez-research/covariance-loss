import CovarianceLoss.KernelVariance

open MeasureTheory ProbabilityTheory Filter

namespace CovarianceLoss.HilbertCoupling

variable {Ω H E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem mixture_featureVariance {Q : Kernel Ω E} [IsMarkovKernel Q] {q : Measure E}
    (hm : Q ∘ₘ μ = q) {Φ : E → H} (hi : MemLp Φ 2 q) :
    let X := fun ω ↦ ∫ z, Φ z ∂Q ω
    MemLp X 2 μ ∧ Integrable (fun ω ↦ featureVariance (Q ω) Φ) μ ∧
    (∫ ω, X ω ∂μ) = (∫ z, Φ z ∂q) ∧
    (∫ ω, featureVariance (Q ω) Φ ∂μ) = featureVariance q Φ - featureVariance μ X := by
  intro X
  have hi' : MemLp Φ 2 (Q ∘ₘ μ) := by rwa [hm]
  have hx : MemLp X 2 μ := memLp_feature_mean hi'
  have hb := integrable_feature_mean hi'.norm.integrable_sq
  have he : (∫ ω, X ω ∂μ) = (∫ z, Φ z ∂q) := by
    simpa only [Measure.restrict_univ, hm, X] using
      setIntegral_feature_mean (hi'.integrable (by norm_num)) Set.univ
  have hs := setIntegral_feature_mean hi'.norm.integrable_sq Set.univ
  rw [Measure.restrict_univ, hm] at hs
  refine ⟨hx, hb.sub hx.norm.integrable_sq, he, ?_⟩
  unfold featureVariance
  rw [integral_sub hb hx.norm.integrable_sq, hs, he]
  ring

theorem featureVariance_increment (hm : m ≤ m₀) {X Y : Ω → H} (hy : MemLp Y 2 μ)
    (hx : X =ᵐ[μ] μ[Y | m]) {v d : Ω → ℝ} (hv : Integrable v μ) (t : ℝ) (ht : 0 < t)
    (hstep : μ[fun ω ↦ ‖Y ω - X ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ (v ω - d ω) / t ^ 2) :
    featureVariance μ Y - featureVariance μ X =
      ((∫ ω, v ω ∂μ) - ∫ ω, d ω ∂μ) / t ^ 2 := by
  have he := orthogonality_cost hm hy hx 0
  simp only [sub_zero] at he
  have hmean : (∫ ω, X ω ∂μ) = ∫ ω, Y ω ∂μ :=
    (integral_congr_ae hx).trans (integral_condExp hm)
  have hd : Integrable d μ := by
    have hi : Integrable (μ[fun ω ↦ ‖Y ω - X ω‖ ^ 2 | m]) μ := integrable_condExp
    refine (hv.sub (hi.const_mul (t ^ 2))).congr ?_
    filter_upwards [hstep] with ω hω
    simp only [Pi.sub_apply, hω, mul_div_cancel₀ _ (by positivity : t ^ 2 ≠ 0),
      sub_sub_cancel]
  rw [← integral_sub hv hd, ← integral_div, ← integral_congr_ae hstep, integral_condExp hm, he]
  unfold featureVariance
  rw [hmean]
  ring

theorem finite_variance_balance {s : ℝ} (hs : 0 < s) (v : ℝ) (g d : ℕ → ℝ)
    (h₀ : g 0 = 0) (h : ∀ i : ℕ, g (i + 1) - g i = (v - g i - d i) / (s + i + 1) ^ 2)
    (k : ℕ) :
    (s + k) / (s + k + 1) * g k =
      v / (s + 1) - v / (s + k + 1) -
        ∑ i ∈ Finset.range k, d i / ((s + i + 1) * (s + i + 2)) := by
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc s (k : ℝ),
      show s + k + 1 + 1 = s + k + 2 by ring,
      show g (k + 1) = (v - g k - d k) / (s + k + 1) ^ 2 + g k from
        sub_eq_iff_eq_add.mp (h k)]
    linear_combination (norm := (field_simp; ring)) ih

end CovarianceLoss.HilbertCoupling
