import CovarianceLoss.GaussianInterval.LateRules
import CovarianceLoss.GaussianInterval.RuleCompactness
import CovarianceLoss.PrintedSteps.MidpointPooled








namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal

universe u v

section TerminalLaw

variable {E : Type u} [MeasurableSpace E] [Fintype E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

variable (Φ : E → H)

omit [Nonempty E] [SecondCountableTopology H] in
theorem isProbabilityMeasure_terminal (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure ((continuation (T.future n) x).map (T.terminalFeature Φ n x)) :=
  (Measure.isProbabilityMeasure_map_iff
    (T.stronglyMeasurable_terminalFeature .of_discrete n x).measurable.aemeasurable).2 inferInstance

 
noncomputable def terminalFeatureLaw (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E) :
    ProbabilityMeasure H :=
  ⟨(continuation (T.future n) x).map (T.terminalFeature Φ n x),
    isProbabilityMeasure_terminal Φ T n x⟩

end TerminalLaw

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

section Truncation

variable (T : HarmonicRule E a) {Φ : E → H} {B : ℝ}

 
theorem integral_terminal_sub_future_sq_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (n k : ℕ) (x : Fin n → E) :
    ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖ ^ 2
        ∂(continuation (T.future n) x) ≤ B ^ 2 / (a + (n + k : ℕ) + 1) := by
  have hi : MemLp Φ 2 (T.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  obtain ⟨hC, hc⟩ := integral_latent_sub_forecast_sq T (k := k) x ha hΦ hi
  have hY := (T.jointLaw_completion_moments ha n x hi k).1
  have hp := T.terminal_projection_latent ha n x hΦ hi k
  have hm := iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le
  have hCm : AEStronglyMeasurable[⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j]
      (fun ω => ∫ y, Φ y ∂(T.future n k (history k ω))) (T.jointLaw ha n x) := by
    have h1 : Measurable[observed (Fin n → E) E (ProbabilityMeasure E) k]
        (history k : CoupledPath (Fin n → E) E → _) := Measurable.of_comap_le le_rfl
    have h2 : Measurable[⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j]
        (history k : CoupledPath (Fin n → E) E → _) :=
      h1.mono (le_iSup (fun j => observed (Fin n → E) E (ProbabilityMeasure E) j) k) le_rfl
    exact ((hΦ.integral_kernel (κ := T.future n k)).comp_measurable h2).aestronglyMeasurable
  have h3 := squared_error hm hY hp hC hCm
  have h4 : ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖ ^ 2
      ∂(continuation (T.future n) x) = ∫ ω, ‖(T.jointLaw ha n x)[fun ω => ∫ y, Φ y
        ∂(latentMeasure n 0 ω) | ⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j] ω -
          ∫ y, Φ y ∂(T.future n k (history k ω))‖ ^ 2 ∂(T.jointLaw ha n x) := by
    have h5 : StronglyMeasurable fun y =>
        ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖ ^ 2 :=
      ((T.stronglyMeasurable_terminalFeature hΦ n x).sub
        ((hΦ.integral_kernel (κ := T.future n k)).comp_measurable
          (measurable_withStart x k))).norm.pow 2
    rw [← T.jointLaw_observations ha n x, integral_map measurable_observations.aemeasurable
      h5.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [T.history_eq_withStart ha n x, T.terminalFeature_eq_joint ha n x hΦ hi]
      with ω h6 h7
    rw [h6 k]
    exact congrArg (fun u : H => ‖u - _‖ ^ 2) h7
  rw [h4]
  have h8 : 0 ≤ ∫ ω, ‖∫ y, Φ y ∂(latentMeasure n k ω) - (T.jointLaw ha n x)[fun ω => ∫ y, Φ y
        ∂(latentMeasure n 0 ω) | ⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j] ω‖ ^ 2
          ∂(T.jointLaw ha n x) := integral_nonneg fun _ => sq_nonneg _
  have h9 : ∫ z, featureVariance (T.opinion (n + k) z) Φ ∂(historyLaw T n k x) ≤ B ^ 2 := by
    have h10 := (mixture_featureVariance (opinion_comp_historyLaw T (k := k) x ha) hi).2.1
    refine (integral_mono h10 (integrable_const _) fun z => featureVariance_le hb _).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have h11 := div_le_div_of_nonneg_right h9 (by positivity : 0 ≤ a + (n + k : ℕ) + 1)
  linarith

 
theorem integral_terminal_sub_future_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (n k : ℕ) (x : Fin n → E) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y => ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖)
        (continuation (T.future n) x) ∧
      ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖
        ∂(continuation (T.future n) x) ≤ ε + B ^ 2 / (a + (n + k : ℕ) + 1) / ε := by
  have h1 : StronglyMeasurable fun y =>
      T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y)) :=
    (T.stronglyMeasurable_terminalFeature hΦ n x).sub
      ((hΦ.integral_kernel (κ := T.future n k)).comp_measurable (measurable_withStart x k))
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, Φ y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hb)
  have h2 : MemLp (fun y => T.terminalFeature Φ n x y -
      ∫ e, Φ e ∂(T.future n k (withStart x k y))) 2 (continuation (T.future n) x) := by
    refine MemLp.of_bound h1.aestronglyMeasurable (B + B) ?_
    filter_upwards [T.ae_norm_terminalFeature_le ha hΦ hb n x] with y hy
    exact (norm_sub_le _ _).trans (add_le_add hy (hb' _))
  have h3 := (h2.integrable (by norm_num)).norm
  refine ⟨h3, ?_⟩
  have h4 : ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖
      ∂(continuation (T.future n) x) ≤ ∫ y, (ε + ‖T.terminalFeature Φ n x y -
        ∫ e, Φ e ∂(T.future n k (withStart x k y))‖ ^ 2 / ε) ∂(continuation (T.future n) x) := by
    refine integral_mono h3 ((integrable_const ε).add (h2.norm.integrable_sq.div_const ε))
      fun y => ?_
    set t := ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.future n k (withStart x k y))‖
    have h5 : t - ε ≤ t ^ 2 / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [sq_nonneg (t - ε)]
    simp only
    linarith
  rw [integral_add (integrable_const ε) (h2.norm.integrable_sq.div_const ε), integral_const,
    probReal_univ, one_smul, integral_div] at h4
  exact h4.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (T.integral_terminal_sub_future_sq_le ha hΦ hb n k x) hε.le))

end Truncation

section Convergence

variable [Fintype E] {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}



theorem TendsRows.tendsto_integral_pair (h : TendsRows R S) (ha : 0 < a) (Φ : E → H)
    {G : H × H → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G) (n k : ℕ) (x : Fin n → E) :
    Tendsto (fun j => ∫ y, G (∫ e, Φ e ∂((R j).future n k (withStart x k y)),
        (R j).terminalFeature Φ n x y) ∂(continuation ((R j).future n) x)) atTop
      (𝓝 (∫ y, G (∫ e, Φ e ∂(S.future n k (withStart x k y)), S.terminalFeature Φ n x y)
        ∂(continuation (S.future n) x))) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  obtain ⟨B, hB⟩ : ∃ B, ∀ e, ‖Φ e‖ ≤ B := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun e => ‖Φ e‖).bddAbove
    exact ⟨C, fun e => hC ⟨e, rfl⟩⟩
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, Φ y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hB)
  let X (T : HarmonicRule E a) (i : ℕ) (y : ℕ → E) : H := ∫ e, Φ e ∂(T.future n i (withStart x i y))
  have hX (T : HarmonicRule E a) (i : ℕ) : StronglyMeasurable (X T i) :=
    (hΦ.integral_kernel (κ := T.future n i)).comp_measurable (measurable_withStart x i)
  have hGb (p : H × H) : ‖G p‖ ≤ ‖G 0‖ + L * ‖p‖ := by
    have h1 := hG.dist_le_mul p 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    linarith [norm_sub_norm_le (G p) (G 0)]
  have hint (T : HarmonicRule E a) (U : (ℕ → E) → H) (hU : StronglyMeasurable U)
      (hUb : ∀ᵐ y ∂(continuation (T.future n) x), ‖U y‖ ≤ B) :
      Integrable (fun y => G (X T k y, U y)) (continuation (T.future n) x) := by
    refine Integrable.of_bound (hG.continuous.comp_stronglyMeasurable
      ((hX T k).prodMk hU)).aestronglyMeasurable (‖G 0‖ + L * B) (hUb.mono fun y hy => ?_)
    refine (hGb _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg))
    exact max_le (hb' _) hy
  let r (i : ℕ) : ℝ := 1 / √(i + 1 : ℝ) + B ^ 2 / (a + (n + (k + i) : ℕ) + 1) / (1 / √(i + 1 : ℝ))
  have herr (T : HarmonicRule E a) (i : ℕ) :
      dist (∫ y, G (X T k y, T.terminalFeature Φ n x y) ∂(continuation (T.future n) x))
        (∫ y, G (X T k y, X T (k + i) y) ∂(continuation (T.future n) x)) ≤ L * r i := by
    have h0 : 0 < 1 / √(i + 1 : ℝ) := by positivity
    obtain ⟨h1, h2⟩ := T.integral_terminal_sub_future_le ha hΦ hB n (k + i) x h0
    have h3 := hint T _ (T.stronglyMeasurable_terminalFeature hΦ n x)
      (T.ae_norm_terminalFeature_le ha hΦ hB n x)
    have h4 := hint T _ (hX T (k + i)) (ae_of_all _ fun y => hb' _)
    rw [dist_eq_norm, ← integral_sub h3 h4]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (h3.sub h4).norm (h1.const_mul (L : ℝ)) fun y => ?_).trans ?_
    · have h5 := hG.dist_le_mul (X T k y, T.terminalFeature Φ n x y) (X T k y, X T (k + i) y)
      rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h5
      exact h5
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h2 L.coe_nonneg
  have hr : Tendsto (fun i => (L : ℝ) * r i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => 1 / √(i + 1 : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun i : ℕ => (i + 1 : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact (Real.tendsto_sqrt_atTop.comp h2).const_div_atTop 1
    have h3 (i : ℕ) : r i ≤ (1 + B ^ 2) * (1 / √(i + 1 : ℝ)) ∧ 0 ≤ r i := by
      have h4 : (0 : ℝ) < i + 1 := by positivity
      have h5 : 0 < √(i + 1 : ℝ) := Real.sqrt_pos.2 h4
      have h6 : B ^ 2 / (a + (n + (k + i) : ℕ) + 1) ≤ B ^ 2 / (i + 1) := by
        refine div_le_div_of_nonneg_left (sq_nonneg B) h4 ?_
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      have h7 : B ^ 2 / (i + 1) / (1 / √(i + 1 : ℝ)) = B ^ 2 * (1 / √(i + 1 : ℝ)) := by
        field_simp
        rw [Real.sq_sqrt h4.le]
      refine ⟨?_, by positivity⟩
      have h9 := div_le_div_of_nonneg_right h6 (by positivity : 0 ≤ 1 / √(i + 1 : ℝ))
      rw [h7] at h9
      simp only [r]
      linarith
    have h10 : Tendsto r atTop (𝓝 0) := by
      refine squeeze_zero (fun i => (h3 i).2) (fun i => (h3 i).1) ?_
      simpa using h1.const_mul (1 + B ^ 2)
    simpa using h10.const_mul (L : ℝ)
  refine TendstoUniformly.tendsto_of_eventually_tendsto (p := atTop)
    (F := fun i j => ∫ y, G (X (R j) k y, X (R j) (k + i) y) ∂(continuation ((R j).future n) x))
    (L := fun i => ∫ y, G (X S k y, X S (k + i) y) ∂(continuation (S.future n) x)) ?_ ?_ ?_
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with i hi j
    exact (herr (R j) i).trans_lt hi
  · refine Eventually.of_forall fun i => ?_
    let cut (w : History (Fin n → E) E (k + i)) : History (Fin n → E) E k :=
      (w.1, fun l => w.2 (Fin.castAdd i l))
    have hlim (l : ℕ) (w : History (Fin n → E) E l) :
        Tendsto (fun j => ∫ e, Φ e ∂((R j).future n l w)) atTop (𝓝 (∫ e, Φ e ∂(S.future n l w))) :=
      tendsto_integral_of_tendsto_singleton (fun e => h.1 (n + l) (Fin.append w.1 w.2) e)
        fun _ => tendsto_const_nhds
    exact h.tendsto_integral_withStart n x (k + i)
      (Ψ := fun j w => G (∫ e, Φ e ∂((R j).future n k (cut w)),
        ∫ e, Φ e ∂((R j).future n (k + i) w)))
      (Ψ₀ := fun w => G (∫ e, Φ e ∂(S.future n k (cut w)), ∫ e, Φ e ∂(S.future n (k + i) w)))
      fun w => (hG.continuous.tendsto _).comp ((hlim k (cut w)).prodMk_nhds (hlim (k + i) w))
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hr)
    rw [dist_comm]
    exact herr S i



theorem TendsRows.tendsto_terminalLaw (h : TendsRows R S) (ha : 0 < a) (Φ : E → H) (n : ℕ)
    (x : Fin n → E) :
    Tendsto (fun j => terminalFeatureLaw Φ (R j) n x) atTop (𝓝 (terminalFeatureLaw Φ S n x)) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g _ hg => ?_
  obtain ⟨L, hL⟩ := hg
  have h1 (T : HarmonicRule E a) : ∫ u, g u ∂(terminalFeatureLaw Φ T n x : Measure H) =
      ∫ y, g (T.terminalFeature Φ n x y) ∂(continuation (T.future n) x) :=
    integral_map (T.stronglyMeasurable_terminalFeature .of_discrete n x).measurable.aemeasurable
      hL.continuous.aestronglyMeasurable
  simp only [h1]
  exact h.tendsto_integral_pair ha Φ (G := fun p => g p.2) (hL.comp LipschitzWith.prod_snd) n 0 x

end Convergence

end CovarianceLoss.GaussianInterval.HarmonicRule
