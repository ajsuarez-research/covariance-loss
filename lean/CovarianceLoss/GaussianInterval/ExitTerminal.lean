import CovarianceLoss.GaussianInterval.ExitLaw










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ} (hg : Measurable g) {z : ℝ}

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem withStart_zero_eq {n : ℕ} (x : Fin n → E) (p : ℕ → E) : withStart x 0 p = start x :=
  Prod.ext rfl (funext fun i => i.elim0)

omit [Nonempty E] in
theorem measurableSet_repeatPaths {n : ℕ} (x : Fin n → E) :
    MeasurableSet {p : ℕ → E | p 0 ∈ range x} :=
  (measurable_pi_apply 0) (finite_range x).measurableSet

 
theorem real_compl_repeatPaths_le {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    (continuation (((polyaRule Q₀ ha).exitRule ha.le hg z).future n) x).real
      {p | p 0 ∈ range x}ᶜ ≤ a / (a + n) := by
  set Q := (polyaRule Q₀ ha).exitRule ha.le hg z with hQ
  have := Q.markov_opinion n
  set Ψ : History (Fin n → E) E (0 + 1) → ℝ := (repeats E n 0)ᶜ.indicator fun _ => 1 with hΨ
  have hΨm : Measurable Ψ := measurable_const.indicator (measurableSet_repeats n 0).compl
  have hΨb (w : History (Fin n → E) E (0 + 1)) : |Ψ w| ≤ 1 := by
    by_cases hw : w ∈ (repeats E n 0)ᶜ
    · rw [hΨ, indicator_of_mem hw, abs_one]
    · rw [hΨ, indicator_of_notMem hw, abs_zero]
      exact zero_le_one
  have h1 := integral_withStart_succ (Q.future n) x 0 hΨm hΨb
  have h2 (p : ℕ → E) : Ψ (withStart x (0 + 1) p) =
      ({p : ℕ → E | p 0 ∈ range x}ᶜ).indicator (fun _ => (1 : ℝ)) p := rfl
  have h3 (y : E) : Ψ (append (start x, y)) = (range x)ᶜ.indicator (fun _ => (1 : ℝ)) y := rfl
  simp only [h2, withStart_zero_eq, h3] at h1
  rw [integral_indicator (measurableSet_repeatPaths x).compl, setIntegral_const, smul_eq_mul,
    mul_one, integral_const, probReal_univ, one_smul, Q.future_zero,
    integral_indicator (finite_range x).measurableSet.compl, setIntegral_const, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  exact real_compl_range_le Q₀ ha hg hx

 
noncomputable def sineError (a θ z : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  firstError a θ n + exitError a θ z n c + a / (a + n)

 
theorem abs_integral_sin_terminalLaw_sub_le (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 ≤ z) {θ : ℝ}
    (hθ : Real.sin (θ * (z + z)) = 0) {n : ℕ} (hn0 : 0 < n) {x : Fin n → E}
    (hx : Function.Injective x) :
    |∫ t, Real.sin (θ * (√n * (t - ((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n x) +
        z)) ∂(((polyaRule Q₀ ha).exitRule ha.le hg z).terminalLaw g n x) -
      Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)| ≤
      sineError a θ z n (((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n x) := by
  set Q := (polyaRule Q₀ ha).exitRule ha.le hg z with hQ
  set c := Q.predictiveMean g n x with hc
  set μ := continuation (Q.future n) x with hμ
  set Θ := pathTerminal (Q.future n) g x with hΘ
  have hC (t : E) : |g t| ≤ 1 := by
    have h := hg1 t
    rw [abs_le]
    constructor <;> nlinarith
  have hΘm : Measurable Θ := measurable_pathTerminal_right _ hg x
  have hae : ∀ᵐ p ∂μ, Tendsto (fun k => pathMean (Q.future n) g x k p) atTop (𝓝 (Θ p)) :=
    (Q.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x
  set S : Set (ℕ → E) := {p | p 0 ∈ range x} with hS
  have hSm : MeasurableSet S := measurableSet_repeatPaths x
  set F : (ℕ → E) → ℝ := fun p => Real.sin (θ * (√n * (Θ p - c) + z)) with hF
  have hFm : Measurable F :=
    Real.measurable_sin.comp ((((hΘm.sub_const c).const_mul _).add_const z).const_mul θ)
  have hF1 (p : ℕ → E) : |F p| ≤ 1 := Real.abs_sin_le_one _
  have hbound (K : ℕ) : |∫ p, Q.exitTest g θ z n (K + 1) (withStart x (K + 1) p) ∂μ -
      Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)| ≤
        firstError a θ n + exitError a θ z n c := by
    have h1 := abs_integral_chain_le (Q.future n) x (Q.measurable_exitTest hg θ z n)
      (abs_exitTest_le_one ha Q g θ z n)
      (b := fun k => Nat.casesOn k (firstError a θ n) fun k =>
        clockStep a n ((n + (k + 1) : ℕ) : ℝ) * exitError a θ z n c) (fun k p => by
          cases k with
          | zero =>
            rw [withStart_zero_eq]
            exact abs_exitTest_step_zero_le Q₀ ha hg hg1 θ hx
          | succ k =>
            exact abs_exitTest_step_succ_le Q₀ ha hg hg1 hz hθ hn0
              (w := withStart x (k + 1) p) hx) (K + 1)
    refine h1.trans ?_
    rw [Finset.sum_range_succ', add_comm, ← Finset.sum_mul]
    exact add_le_add_right (mul_le_of_le_one_left (exitError_nonneg ha _ _ _ _)
      (sum_clockStep_le ha n K)) _
  have hlim : Tendsto (fun K : ℕ => ∫ p, Q.exitTest g θ z n (K + 1) (withStart x (K + 1) p) ∂μ)
      atTop (𝓝 (∫ p, S.indicator F p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K =>
      ((Q.measurable_exitTest hg θ z n (K + 1)).comp
        (measurable_withStart x (K + 1))).aestronglyMeasurable) (integrable_const _)
      (fun K => ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le
        (abs_exitTest_le_one ha Q g θ z n _ _)) ?_
    filter_upwards [hae] with p hp
    by_cases hpS : p ∈ S
    · have h1 (K : ℕ) : Q.exitTest g θ z n (K + 1) (withStart x (K + 1) p) =
          Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + ((n + (K + 1) : ℕ) : ℝ))))) *
            Real.sin (θ * (√n * (pathMean (Q.future n) g x (K + 1) p - c) + z)) := by
        rw [exitTest, indicator_of_mem (show withStart x (K + 1) p ∈ repeats E n K from hpS)]
        rfl
      simp only [h1]
      rw [indicator_of_mem hpS]
      have h2 : Tendsto (fun K : ℕ => (a + n) / (a + ((n + (K + 1) : ℕ) : ℝ))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
          (tendsto_natCast_atTop_atTop.comp ?_))
        exact tendsto_atTop_mono (fun K => (Nat.le_succ K).trans (Nat.le_add_left _ _))
          tendsto_id
      have h3 : Tendsto (fun K : ℕ =>
          Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + ((n + (K + 1) : ℕ) : ℝ)))))) atTop (𝓝 1) := by
        have h4 := (Real.continuous_exp.tendsto _).comp ((h2.const_mul (θ ^ 2 / 2)).neg)
        rw [mul_zero, neg_zero, Real.exp_zero] at h4
        exact h4
      have h5 : Tendsto (fun K : ℕ =>
          Real.sin (θ * (√n * (pathMean (Q.future n) g x (K + 1) p - c) + z))) atTop
            (𝓝 (F p)) := by
        have h6 := hp.comp (tendsto_add_atTop_nat 1)
        exact (Real.continuous_sin.tendsto _).comp
          ((((h6.sub_const c).const_mul (√(n : ℝ))).add_const z).const_mul θ)
      have h7 := h3.mul h5
      rwa [one_mul] at h7
    · have h1 (K : ℕ) : Q.exitTest g θ z n (K + 1) (withStart x (K + 1) p) = 0 := by
        rw [exitTest, indicator_of_notMem (show withStart x (K + 1) p ∉ repeats E n K from hpS)]
      simp only [h1]
      rw [indicator_of_notMem hpS]
      exact tendsto_const_nhds
  have h1 : |∫ p, S.indicator F p ∂μ - Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)| ≤
      firstError a θ n + exitError a θ z n c :=
    le_of_tendsto (hlim.sub_const _).abs (Eventually.of_forall hbound)
  have hFi : Integrable F μ := integrable_of_abs_le hFm hF1
  have h2 : |∫ p, F p ∂μ - ∫ p, S.indicator F p ∂μ| ≤ a / (a + n) := by
    rw [← integral_sub hFi (hFi.indicator hSm)]
    have h3 : Integrable (Sᶜ.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const 1).indicator hSm.compl
    have h4 := norm_integral_le_of_norm_le (f := fun p => F p - S.indicator F p) h3
      (ae_of_all μ fun p => by
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp, sub_self, norm_zero, indicator_of_notMem (notMem_compl_iff.2 hp)]
        · rw [indicator_of_notMem hp, sub_zero, Real.norm_eq_abs,
            indicator_of_mem (show p ∈ Sᶜ from hp)]
          exact hF1 p)
    rw [integral_indicator hSm.compl, setIntegral_const, smul_eq_mul, mul_one,
      Real.norm_eq_abs] at h4
    exact h4.trans (real_compl_repeatPaths_le Q₀ ha hg hx)
  have h3 : ∫ t, Real.sin (θ * (√n * (t - c) + z)) ∂(Q.terminalLaw g n x) = ∫ p, F p ∂μ := by
    rw [Q.terminalLaw_apply hg]
    exact integral_map hΘm.aemeasurable (by fun_prop)
  rw [h3, sineError]
  calc |∫ p, F p ∂μ - Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)|
      ≤ |∫ p, F p ∂μ - ∫ p, S.indicator F p ∂μ| +
        |∫ p, S.indicator F p ∂μ - Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z)| := abs_sub_le _ _ _
    _ ≤ firstError a θ n + exitError a θ z n c + a / (a + n) := by linarith



theorem terminalLaw_tail_le (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 ≤ z) {n : ℕ} {x : Fin n → E}
    (hx : Function.Injective x) :
    (((polyaRule Q₀ ha).exitRule ha.le hg z).terminalLaw g n x).real
      {t | z + 2 * (√n / (a + n)) <
        |√n * (t - ((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n x)|} ≤
      a / (a + n) := by
  set Q := (polyaRule Q₀ ha).exitRule ha.le hg z with hQ
  set c := Q.predictiveMean g n x with hc
  have hC (t : E) : |g t| ≤ 1 := by
    have h := hg1 t
    rw [abs_le]
    constructor <;> nlinarith
  have hΘm : Measurable (pathTerminal (Q.future n) g x) := measurable_pathTerminal_right _ hg x
  have hm : MeasurableSet {t : ℝ | z + 2 * (√n / (a + n)) < |√n * (t - c)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hae := (Q.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x
  rw [Q.terminalLaw_apply hg, map_measureReal_apply hΘm hm]
  refine le_trans ?_ (real_compl_repeatPaths_le (z := z) Q₀ ha hg hx)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hae] with p hp h1
  have h0 : z + 2 * (√n / (a + n)) < |√n * (pathTerminal (Q.future n) g x p - c)| := h1
  refine fun h2 => absurd h0 (not_lt.2 ?_)
  have h3 : Tendsto (fun K : ℕ => |√n * (pathMean (Q.future n) g x (K + 1) p - c)|) atTop
      (𝓝 |√n * (pathTerminal (Q.future n) g x p - c)|) :=
    (((hp.comp (tendsto_add_atTop_nat 1)).sub_const c).const_mul (√(n : ℝ))).abs
  refine le_of_tendsto h3 (Eventually.of_forall fun K => ?_)
  have hlt : n < n + (K + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos K)
  have h4 := (polyaRule Q₀ ha).exitRule_overshoot ha hg hz hC hlt
    (firstRepeat_append hlt (w := withStart x (K + 1) p) h2 hx)
  rw [restrictHistory_append, mul_one] at h4
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact h4

end HarmonicRule

end CovarianceLoss.GaussianInterval
