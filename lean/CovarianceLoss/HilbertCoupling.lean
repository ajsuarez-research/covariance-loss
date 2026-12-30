import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {V U W : Ω → H}

omit [IsFiniteMeasure μ] [CompleteSpace H] in
private theorem integrable_inner_pair (hV : MemLp V 2 μ) (hU : MemLp U 2 μ) :
    Integrable (fun ω ↦ ⟪V ω, U ω⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hV.toLp V) (hU.toLp U)).congr ?_
  filter_upwards [hV.coeFn_toLp, hU.coeFn_toLp] with ω hv hu
  simp only [hv, hu]

theorem residual_orthogonal (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m])
    (hW : MemLp W 2 μ) (hWm : AEStronglyMeasurable[m] W μ) :
    (∫ ω, ⟪W ω, V ω - U ω⟫ ∂μ) = 0 := by
  have hR := hV.sub ((hV.condExp (m := m) (by norm_num)).ae_eq hU.symm)
  have hWR := integrable_inner_pair hW hR
  have hzero : μ[V - U | m] =ᵐ[μ] 0 := calc
    μ[V - U | m] =ᵐ[μ] μ[V - μ[V | m] | m] :=
      condExp_congr_ae (EventuallyEq.rfl.sub hU)
    _ =ᵐ[μ] μ[V | m] - μ[μ[V | m] | m] :=
      condExp_sub (hV.integrable (by norm_num)) integrable_condExp _
    _ = 0 := by rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp
      integrable_condExp, sub_self]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hWm hWR
    (hR.integrable (by norm_num))
  change (∫ ω, ⟪W ω, (V - U) ω⟫ ∂μ) = 0
  rw [← integral_condExp (f := fun ω ↦ ⟪W ω, (V - U) ω⟫) hm]
  apply integral_eq_zero_of_ae
  filter_upwards [hpull, hzero] with ω hp hz
  exact hp.trans (by simp [hz])

theorem squared_error (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m])
    (hW : MemLp W 2 μ) (hWm : AEStronglyMeasurable[m] W μ) :
    (∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖V ω - W ω‖ ^ 2 ∂μ) - ∫ ω, ‖U ω - W ω‖ ^ 2 ∂μ := by
  have hU₂ : MemLp U 2 μ := (hV.condExp (m := m) (by norm_num)).ae_eq hU.symm
  have hUm : AEStronglyMeasurable[m] U μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hU.symm
  have horth := residual_orthogonal hm hV hU (hU₂.sub hW) (hUm.sub hWm)
  have hinner := integrable_inner_pair (hU₂.sub hW) (hV.sub hU₂)
  have hA := (hU₂.sub hW).norm.integrable_sq
  have hB := (hV.sub hU₂).norm.integrable_sq
  have hAB : Integrable (fun ω ↦ ‖(U - W) ω‖ ^ 2 + ‖(V - U) ω‖ ^ 2) μ := hA.add hB
  have hsplit : (∫ ω, ‖V ω - W ω‖ ^ 2 ∂μ) =
      ∫ ω, ‖(U - W) ω‖ ^ 2 + ‖(V - U) ω‖ ^ 2 + 2 * ⟪(U - W) ω, (V - U) ω⟫ ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [add_right_comm, ← norm_add_sq_real, Pi.sub_apply, Pi.sub_apply,
      add_comm (U ω - W ω), sub_add_sub_cancel]
  rw [hsplit, integral_add hAB (hinner.const_mul 2), integral_add hA hB,
    integral_const_mul]
  simp only [Pi.sub_apply] at horth ⊢
  rw [horth]
  ring

theorem centered_condExp (hm : m ≤ m₀) (hV : Integrable V μ) (hU : U =ᵐ[μ] μ[V | m])
    (a : H) (r : ℝ) :
    (fun ω ↦ r • (U ω - a)) =ᵐ[μ] μ[fun ω ↦ r • (V ω - a) | m] := by
  have hs := condExp_sub hV (integrable_const a) m
  rw [condExp_const hm] at hs
  filter_upwards [hU, hs, condExp_smul (μ := μ) r (V - fun _ ↦ a) m] with ω hu hv hr
  simp only [Pi.sub_apply, Pi.smul_apply] at hv hr
  exact (congrArg (r • ·) (by rw [hu]; exact hv.symm : U ω - a =
    μ[V - (fun _ ↦ a) | m] ω)).trans hr.symm

theorem orthogonality_cost (hm : m ≤ m₀) (hV : MemLp V 2 μ)
    (hU : U =ᵐ[μ] μ[V | m]) (a : H) :
    (∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖V ω - a‖ ^ 2 ∂μ) - ∫ ω, ‖U ω - a‖ ^ 2 ∂μ :=
  squared_error hm hV hU (memLp_const a) stronglyMeasurable_const.aestronglyMeasurable

omit [IsFiniteMeasure μ] [CompleteSpace H] in
theorem rescale_cost (U V : Ω → H) (a : H) (n : ℕ) :
    (∫ ω, ‖Real.sqrt n • (U ω - a) - Real.sqrt n • (V ω - a)‖ ^ 2 ∂μ) =
      n * ∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_sub_rev, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem scaled_cost (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m])
    (a : H) (n : ℕ) :
    (∫ ω, ‖Real.sqrt n • (U ω - a) - Real.sqrt n • (V ω - a)‖ ^ 2 ∂μ) =
      (∫ ω, ‖Real.sqrt n • (V ω - a)‖ ^ 2 ∂μ) -
        ∫ ω, ‖Real.sqrt n • (U ω - a)‖ ^ 2 ∂μ := by
  rw [rescale_cost, orthogonality_cost hm hV hU a, mul_sub]
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n),
    integral_const_mul]

theorem cost_of_moments (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m])
    (a : H) (n : ℕ) (σ Ωn : ℝ)
    (hσ : (∫ ω, ‖Real.sqrt n • (V ω - a)‖ ^ 2 ∂μ) = σ ^ 2)
    (hΩ : (∫ ω, ‖Real.sqrt n • (U ω - a)‖ ^ 2 ∂μ) = σ ^ 2 - Ωn) :
    (∫ ω, ‖Real.sqrt n • (U ω - a) - Real.sqrt n • (V ω - a)‖ ^ 2 ∂μ) = Ωn := by
  rw [scaled_cost hm hV hU, hσ, hΩ, sub_sub_cancel]

theorem unscaled_cost_of_moments (hm : m ≤ m₀) (hV : MemLp V 2 μ)
    (hU : U =ᵐ[μ] μ[V | m]) (a : H) (n : ℕ) (hn : 1 ≤ n) (σ Ωn : ℝ)
    (hσ : (∫ ω, ‖Real.sqrt n • (V ω - a)‖ ^ 2 ∂μ) = σ ^ 2)
    (hΩ : (∫ ω, ‖Real.sqrt n • (U ω - a)‖ ^ 2 ∂μ) = σ ^ 2 - Ωn) :
    (∫ ω, ‖V ω - U ω‖ ^ 2 ∂μ) = Ωn / n := by
  have h := cost_of_moments hm hV hU a n σ Ωn hσ hΩ
  rw [rescale_cost] at h
  exact (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).2 ((mul_comm _ _).trans h)

end CovarianceLoss.HilbertCoupling
