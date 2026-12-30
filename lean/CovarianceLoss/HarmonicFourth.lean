import CovarianceLoss.StickFourthBound
import CovarianceLoss.FourthProjection
import CovarianceLoss.HarmonicCost

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

theorem jointLaw_stick_fourth (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) :
    let μ := R.jointLaw ha n x
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let c := ∫ y, Φ y ∂R.opinion n x
    let T := fun ω ↦ Real.sqrt n • (V ω - c)
    let s := a + n
    let L := (n : ℝ) ^ 2 * B ^ 4 * fourthEnvelope s / ((s + 1) * (s + 2) * (s + 3))
    MemLp V 4 μ ∧ (∫ ω, ‖T ω‖ ^ 4 ∂μ) ≤ L ∧ L ≤ 3 * B ^ 4 := by
  intro μ M V c T s L
  have hv : StronglyMeasurable V := hΦ.integral_kernel (κ := M)
  have hv' : MemLp V 4 μ := by
    apply MemLp.of_bound hv.aestronglyMeasurable B
    exact ae_of_all _ fun ω ↦ by
      simpa [V] using norm_integral_le_of_norm_le_const (ae_of_all (M ω) hb)
  have hlaw : μ.map (latent 0) = stickLaw (a + n) (by positivity) (R.opinion n x) := by
    refine (path_initial_latent (R.coupledStep ha n) (R.latentKernel ha n 0) x).trans ?_
    simp only [latentKernel, stickKernel_apply, Nat.cast_zero, add_zero, R.future_zero]
  have hm : Measurable (fun p : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hg : Measurable (fun p : ProbabilityMeasure E ↦
      ‖Real.sqrt n • ((∫ z, Φ z ∂(p : Measure E)) - c)‖ ^ 4) :=
    (measurable_const.smul (hm.sub measurable_const)).norm.pow_const _
  obtain ⟨h₁, h₂⟩ := stick_scaled_fourth_bound (by positivity : 0 < a + n) hΦ hb
    (R.opinion n x) (Nat.cast_nonneg n) (le_add_of_nonneg_left ha.le)
  refine ⟨hv', ?_, h₂⟩
  rw [← hlaw, integral_map (measurable_latent 0).aemeasurable hg.aestronglyMeasurable] at h₁
  exact h₁

theorem jointLaw_fourth (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Q := forecasts n (R.future n)
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let c := ∫ y, Φ y ∂R.opinion n x
    let T := fun ω ↦ Real.sqrt n • (V ω - c)
    let Z := fun ω ↦ Real.sqrt n • (μ[V | ⨆ k, ℱ k] ω - c)
    let U := fun k ω ↦ Real.sqrt n • ((∫ y, Φ y ∂Q (n + k) ω) - c)
    let D := fun j ω ↦ kernelLoss (Q j ω) (R.pathSmoothing n j ω) Φ
    let r := n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))
    let s := a + n
    let L := (n : ℝ) ^ 2 * B ^ 4 * fourthEnvelope s / ((s + 1) * (s + 2) * (s + 3))
    ((∫ ω, ‖Z ω‖ ^ 4 ∂μ) + r ^ 2 ≤ ∫ ω, ‖T ω‖ ^ 4 ∂μ) ∧
    (∀ k, (∫ ω, ‖U k ω‖ ^ 4 ∂μ) + (r + ∫ ω, ‖Z ω - U k ω‖ ^ 2 ∂μ) ^ 2 ≤
      ∫ ω, ‖T ω‖ ^ 4 ∂μ) ∧
    (∫ ω, ‖T ω‖ ^ 4 ∂μ) ≤ L ∧ L ≤ 3 * B ^ 4 := by
  intro μ ℱ Q M V c T Z U D r s L
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  obtain ⟨hx, _, _, _, _, hcost, _⟩ := R.jointLaw_hilbert ha n x hΦ hi
  obtain ⟨hv, h₁, h₂⟩ := R.jointLaw_stick_fourth ha n x hΦ hb
  have hV : Integrable V μ := hv.integrable (by norm_num)
  have hT : MemLp T 4 μ := (hv.sub (memLp_const c)).const_smul _
  have hZ : Z =ᵐ[μ] μ[T | ⨆ k, ℱ k] :=
    centered_condExp (iSup_le ℱ.le) hV EventuallyEq.rfl c _
  have hR : (∫ ω, ‖T ω - Z ω‖ ^ 2 ∂μ) = r := by
    simp_rw [norm_sub_rev (T _) (Z _)]
    exact hcost
  refine ⟨?_, fun k ↦ ?_, h₁, h₂⟩
  · rw [← hR]
    exact projected_fourth_moment (iSup_le ℱ.le) hT hZ
  · have hU : U k =ᵐ[μ] μ[T | ℱ k] := centered_condExp (ℱ.le k) hV (hx k) c _
    rw [← hR]
    exact nested_fourth_moment (le_iSup (fun j ↦ ℱ j) k) (iSup_le ℱ.le) hT hZ hU

end CovarianceLoss.GaussianInterval.HarmonicRule
