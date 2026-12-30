import CovarianceLoss.SharpMartingale
import CovarianceLoss.HarmonicCost
import CovarianceLoss.GaussianInterval.HarmonicPath

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

theorem jointLaw_bounded_increments (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Q := forecasts n (R.future n)
    let c := ∫ y, Φ y ∂R.opinion n x
    let S := fun k ω ↦ Real.sqrt n • ((∫ y, Φ y ∂Q (n + k) ω) - c)
    let b := fun k : ℕ ↦ 2 * (B * Real.sqrt n) / (a + n + k + 1)
    BoundedMartingale μ ℱ S b ∧
      (∀ K, ∑ k ∈ range K, b k ^ 2 ≤ 4 * B ^ 2) ∧
      ∀ k ω, S (k + 1) ω - S k ω =
        Real.sqrt n • (a + (n + k : ℕ) + 1)⁻¹ •
          ((∫ y, Φ y ∂R.pathSmoothing n (n + k) ω (sample n (n + k + 1) ω)) -
            ∫ y, Φ y ∂Q (n + k) ω) := by
  intro μ ℱ Q c S b
  have hi (p : Measure E) [IsProbabilityMeasure p] : MemLp Φ 2 p :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all p hb)
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, Φ y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hb)
  have step (k : ℕ) (ω : CoupledPath (Fin n → E) E) :
      S (k + 1) ω - S k ω =
        Real.sqrt n • (a + (n + k : ℕ) + 1)⁻¹ •
          ((∫ y, Φ y ∂R.pathSmoothing n (n + k) ω (sample n (n + k + 1) ω)) -
            ∫ y, Φ y ∂Q (n + k) ω) := by
    change Real.sqrt n • (_ - c) - Real.sqrt n • (_ - c) = _
    rw [← smul_sub, sub_sub_sub_cancel_right]
    have hp : 1 ≤ a + (n + k : ℕ) + 1 := le_add_of_nonneg_left (by positivity)
    exact congrArg (Real.sqrt n • ·) (harmonic_feature_step (Φ := Φ) (by positivity)
      (inv_le_one_of_one_le₀ hp) (R.pathSmoothing_update n k ω)
      ((hi _).integrable (by norm_num)) ((hi _).integrable (by norm_num)))
  have hA (K : ℕ) : ∑ k ∈ range K, b k ^ 2 ≤ 4 * B ^ 2 := by
    refine (HarmonicPath.sum_mean_bound_le (B := B * Real.sqrt n)
      (by positivity : 0 < a + n) K).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg B) ha.le]
  obtain ⟨_, _, h₀, hQ, _⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  rw [R.future_zero] at h₀
  obtain ⟨hx, _⟩ := R.jointLaw_hilbert ha n x hΦ (hi _)
  let V := fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω
  have hv : Integrable V μ := Integrable.of_bound (hΦ.integral_kernel
    (κ := initialMeasure (Fin n → E) E)).aestronglyMeasurable B (ae_of_all _ fun ω ↦ hb' _)
  have hM : Martingale S ℱ μ :=
    feature_martingale (V := fun ω ↦ Real.sqrt n • (V ω - c)) ℱ
      (fun j ω ↦ Real.sqrt n • ((∫ y, Φ y ∂Q j ω) - c)) n
      (fun k ↦ ((stronglyMeasurable_feature_mean (hQ k) hΦ).sub
        stronglyMeasurable_const).const_smul _)
      (fun k ↦ centered_condExp (ℱ.le k) hv (hx k) c _)
  refine ⟨⟨?_, hM.stronglyAdapted, ?_, ?_⟩, hA, step⟩
  · filter_upwards [h₀] with ω hω
    simp [S, Q, hω, c]
  · intro k
    filter_upwards with ω
    rw [step, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hb' _) (hb' _))) (by positivity))
      (Real.sqrt_nonneg _)).trans_eq ?_
    simp only [b, Nat.cast_add, ← add_assoc, div_eq_mul_inv]
    ring
  · intro k
    refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ k), hM.condExp_ae_eq (le_refl k)] with ω hu hv'
    simp [hu, hv']

theorem jointLaw_increment_fourth (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let c := ∫ y, Φ y ∂R.opinion n x
    let Z := fun ω ↦ Real.sqrt n • (μ[V | ⨆ k, ℱ k] ω - c)
    (∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ 4) ∂μ) ≤ ENNReal.ofReal (48 * B ^ 4) := by
  intro μ ℱ M V c Z
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  obtain ⟨_, ht, _⟩ := R.jointLaw_hilbert ha n x hΦ hi
  obtain ⟨hm, hA, _⟩ := R.jointLaw_bounded_increments ha n x hΦ hb
  rw [show 48 * B ^ 4 = 3 * (4 * B ^ 2) ^ 2 by ring]
  refine hm.fourth_limit_le ?_ hA
  filter_upwards [ht] with ω hω
  exact (hω.sub_const c).const_smul _

end CovarianceLoss.GaussianInterval.HarmonicRule
