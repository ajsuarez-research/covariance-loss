import CovarianceLoss.DistributionLimit.BridgeLevels
import CovarianceLoss.DistributionLimit.UniformLevels
import CovarianceLoss.GaussianInterval.CountableIdentity
import CovarianceLoss.SpectralCollapse.GainAsymptotics
























namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule CovarianceLoss.SpectralCollapse
open scoped ENNReal Topology unitInterval

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} {β : I → Ω → ℝ} {E : Type u}
  [MeasurableSpace E] {f : E → ℝ}

 
theorem sqrt_div_mul_levelPath {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (q : Measure E) (f : E → ℝ)
    (M : ProbabilityMeasure E) (c t : ℝ) :
    √(r / s) * levelPath s q f M t + √r * (q.real {x | f x ≤ t} - c) =
      √r * ((M : Measure E).real {x | f x ≤ t} - c) := by
  have h : √(r / s) * √s = √r := by
    rw [← Real.sqrt_mul (div_nonneg hr hs.le), div_mul_cancel₀ _ hs.ne']
  rw [levelPath, ← mul_assoc, h]
  ring






theorem eventually_path_limit (hβ : IsBridge β μ) (hf : Measurable f) {F : ℝ → I}
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |(q n).real {x | f x ≤ t} - F t| ≤ ε)
    {s r : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hr0 : ∀ n, 0 ≤ r n) (hrs : ∀ n, r n ≤ s n)
    (hr : Tendsto (fun n => r n / s n) atTop (𝓝 1)) {c : ℕ → ℝ → ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      √(r n) * |(q n).real {x | f x ≤ t} - c n t| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (hn : 0 < s n) (H : (ℝ → ℝ) → ℝ), IsPathFunctional H →
      |∫ M, H (fun t => √(r n) * ((M : Measure E).real {x | f x ≤ t} - c n t))
          ∂(stickLaw (s n) hn (q n)) - ∫ ω, H (fun t => β (F t) ω) ∂μ| ≤ ε := by
  obtain ⟨s₀, δ, hs₀, hδ, h⟩ := levelPath_limit_of_close.{u, v} hβ hε
  have h1 : Tendsto (fun n => √(r n / s n)) atTop (𝓝 1) := by
    have h2 := (Real.continuous_sqrt.tendsto 1).comp hr
    rwa [Real.sqrt_one] at h2
  filter_upwards [hs.eventually_ge_atTop s₀, hq δ hδ, hc δ hδ,
    h1.eventually_const_le (by linarith : 1 - δ < 1)] with n h2 h3 h4 h5 hn H hH
  have h6 : √(r n / s n) ≤ 1 :=
    Real.sqrt_le_one.2 ((div_le_one hn).2 (hrs n))
  have h7 := h (s n) hn h2 (q n) f hf F h3 _ (Real.sqrt_nonneg _) h6 h5
    (fun t => √(r n) * ((q n).real {x | f x ≤ t} - c n t)) (fun t => by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact h4 t) H hH
  simp only [sqrt_div_mul_levelPath hn (hr0 n)] at h7
  exact h7

section Sampling

variable (P : Measure E) [IsProbabilityMeasure P]

theorem tendsto_sqrt_mul_const_div (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => √n * (a / (a + n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => a * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_natCast.const_mul a
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    have h3 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h4 : (0 : ℝ) < a + n := by positivity
    rw [mul_div_assoc', ← div_eq_mul_inv, div_le_div_iff₀ h4 h2]
    nlinarith

section Positive

variable [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a)

 
theorem abs_real_opinion_sub_le {n : ℕ} (hn : 0 < n) (ω : ℕ → E) {A : Set E}
    (hA : MeasurableSet A) :
    |((polyaRule Q₀ ha).opinion n (samplePrefix n ω)).real A -
      (empiricalLaw (samplePrefix n ω)).real A| ≤ a / (a + n) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (abs_real_sub_le_half_tvDist _ _ hA).trans (half_tvDist_polyaRule_le Q₀ ha hn ω)

 
theorem ae_uniform_opinion (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      |((polyaRule Q₀ ha).opinion n (samplePrefix n ω)).real {x | f x ≤ t} -
        featureLevel P f t| ≤ ε := by
  filter_upwards [ae_uniform_frequencies P hf] with ω hω ε hε
  filter_upwards [hω (ε / 2) (half_pos hε), eventually_gt_atTop 0,
    (tendsto_const_div_add_nat (a := a) a).eventually_le_const (half_pos hε)] with n h1 hn h2 t
  have h3 := abs_real_opinion_sub_le Q₀ ha hn ω (A := {x | f x ≤ t})
    (measurableSet_le hf measurable_const)
  calc _ ≤ |((polyaRule Q₀ ha).opinion n (samplePrefix n ω)).real {x | f x ≤ t} -
          (empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t}| +
        |(empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t} - P.real {x | f x ≤ t}| :=
        abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h3.trans h2) (h1 t)
    _ = ε := add_halves ε







theorem ae_posterior_path_limit (hβ : IsBridge β μ) (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 0 < a + n) (H : (ℝ → ℝ) → ℝ), IsPathFunctional H →
        |∫ M, H (fun t => √n * ((M : Measure E).real {x | f x ≤ t} -
              ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)).real {x | f x ≤ t}))
            ∂(stickLaw (a + n) hn ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) -
          ∫ ω', H (fun t => β (featureLevel P f t) ω') ∂μ| ≤ ε := by
  filter_upwards [ae_uniform_opinion P Q₀ ha hf] with ω hω ε hε
  exact eventually_path_limit hβ hf hω (tendsto_atTop_add_const_left _ a
    tendsto_natCast_atTop_atTop) (fun n => Nat.cast_nonneg n) (fun n => by linarith)
    (tendsto_natCast_div_add a) (fun ε' hε' => Eventually.of_forall fun n t => by
      rw [sub_self, abs_zero, mul_zero]
      exact hε'.le) hε

 
theorem ae_posterior_path_limit_empirical (hβ : IsBridge β μ) (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 0 < a + n) (H : (ℝ → ℝ) → ℝ), IsPathFunctional H →
        |∫ M, H (fun t => √n * ((M : Measure E).real {x | f x ≤ t} -
              (empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t}))
            ∂(stickLaw (a + n) hn ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) -
          ∫ ω', H (fun t => β (featureLevel P f t) ω') ∂μ| ≤ ε := by
  filter_upwards [ae_uniform_opinion P Q₀ ha hf] with ω hω ε hε
  refine eventually_path_limit hβ hf hω (tendsto_atTop_add_const_left _ a
    tendsto_natCast_atTop_atTop) (fun n => Nat.cast_nonneg n) (fun n => by linarith)
    (tendsto_natCast_div_add a) (fun ε' hε' => ?_) hε
  filter_upwards [(tendsto_sqrt_mul_const_div a ha.le).eventually_le_const hε',
    eventually_gt_atTop 0] with n h1 hn t
  exact (mul_le_mul_of_nonneg_left (abs_real_opinion_sub_le Q₀ ha hn ω
    (measurableSet_le hf measurable_const)) (Real.sqrt_nonneg _)).trans h1

end Positive





theorem ae_bootstrap_path_limit (hβ : IsBridge β μ) (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (_ : NeZero n) (hn : (0 : ℝ) < n) (H : (ℝ → ℝ) → ℝ), IsPathFunctional H →
        |∫ M, H (fun t => √n * ((M : Measure E).real {x | f x ≤ t} -
              (empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t}))
            ∂(stickLaw n hn (empiricalLaw (samplePrefix n ω))) -
          ∫ ω', H (fun t => β (featureLevel P f t) ω') ∂μ| ≤ ε := by
  filter_upwards [ae_uniform_frequencies P hf] with ω hω ε hε
  have h1 := eventually_path_limit (q := fun n => empiricalLaw (samplePrefix (n + 1) ω))
    (s := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (r := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
    (c := fun n t => (empiricalLaw (samplePrefix (n + 1) ω)).real {x | f x ≤ t}) hβ hf
    (F := featureLevel P f)
    (fun ε' hε' => (tendsto_add_atTop_nat 1).eventually (hω ε' hε'))
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (fun n => Nat.cast_nonneg _)
    (fun n => le_rfl) (tendsto_const_nhds.congr fun n => (div_self
      (Nat.cast_ne_zero.2 n.succ_ne_zero)).symm) (fun ε' hε' => Eventually.of_forall fun n t => by
      rw [sub_self, abs_zero, mul_zero]
      exact hε'.le) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine eventually_atTop.2 ⟨N + 1, fun n hn _ hn0 H hH => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hN m (by omega) hn0 H hH

end Sampling

end CovarianceLoss.DistributionLimit
