import CovarianceLoss.BetaMoment
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.StickConjugacy
import CovarianceLoss.Intervention.BridgeIntegral
import CovarianceLoss.Intervention.UniformPath




















open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology unitInterval

namespace CovarianceLoss.Intervention

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ} {H : (I → ℝ) → ℝ}
  {r m s b ε : ℝ}



structure IsPathTest (H : (I → ℝ) → ℝ) : Prop where
  measurable : Measurable H
  abs_le : ∀ g, |H g| ≤ 1
  lipschitz : ∀ (g g' : I → ℝ) (δ : ℝ), (∀ t, |g t - g' t| ≤ δ) → |H g - H g'| ≤ δ



def BridgeLimit (β : I → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : (0 : ℝ) < m), m₀ ≤ m → ∀ H, IsPathTest H →
    |∫ D, H (scaledPath m D) ∂(stickLaw m hm (volume : Measure I)) -
      ∫ ω, H (fun t => β t ω) ∂P| ≤ ε

theorem measurable_scaledPath_pi (s : ℝ) :
    Measurable fun D : ProbabilityMeasure I => scaledPath s D :=
  Measurable.of_eval fun t => measurable_scaledPath s t

theorem IsPathTest.measurable_comp (hH : IsPathTest H) (s : ℝ) :
    Measurable fun D : ProbabilityMeasure I => H (scaledPath s D) :=
  hH.measurable.comp (measurable_scaledPath_pi s)

section Mass



theorem abs_scaledPath_combine_sub_le (hr : 0 ≤ r) {w : ℝ} (hw : 0 < w ∧ w < 1)
    (A B : ProbabilityMeasure I) (t : I) :
    |scaledPath (r + m) (combine w A B) t - scaledPath m B t| ≤
      √(r + m) * w + (√(r + m) - √m) := by
  have h1 : (combine w A B : Measure I).real (Icc 0 t) =
      w * (A : Measure I).real (Icc 0 t) + (1 - w) * (B : Measure I).real (Icc 0 t) :=
    cell_combine _ w hw A B
  have h2 : √m ≤ √(r + m) := Real.sqrt_le_sqrt (by linarith)
  have h3 : |(A : Measure I).real (Icc 0 t) - (B : Measure I).real (Icc 0 t)| ≤ 1 := by
    have ha : (A : Measure I).real (Icc 0 t) ≤ 1 := measureReal_le_one
    have hb : (B : Measure I).real (Icc 0 t) ≤ 1 := measureReal_le_one
    have ha0 : 0 ≤ (A : Measure I).real (Icc 0 t) := measureReal_nonneg
    have hb0 : 0 ≤ (B : Measure I).real (Icc 0 t) := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have h4 : scaledPath (r + m) (combine w A B) t - scaledPath m B t =
      √(r + m) * w * ((A : Measure I).real (Icc 0 t) - (B : Measure I).real (Icc 0 t)) +
        (√(r + m) - √m) * ((B : Measure I).real (Icc 0 t) - t) := by
    rw [scaledPath, scaledPath, h1]
    ring
  rw [h4]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hw.1.le)]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) hw.1.le) h3
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
    exact mul_le_of_le_one_right (sub_nonneg.2 h2) (abs_real_sub_le B t)



theorem sqrt_mul_integral_weight_le (hr : 0 < r) (hm : 0 < m) :
    √(r + m) * ∫ w, w ∂(betaMeasure r m) ≤ √(r * (r + 1) / (r + m + 1)) := by
  have := isProbabilityMeasureBeta hr hm
  have hL : MemLp (fun w : ℝ => w) 2 (betaMeasure r m) :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1
      ((beta_open_interval r m).mono fun w hw => by
        rw [Real.norm_of_nonneg hw.1.le]
        exact hw.2.le)
  have h1 : (∫ w, w ∂(betaMeasure r m)) ^ 2 ≤ ∫ w, w ^ 2 ∂(betaMeasure r m) := by
    have h := variance_nonneg (fun w : ℝ => w) (betaMeasure r m)
    rw [variance_eq_sub hL] at h
    exact sub_nonneg.1 h
  rw [beta_second_moment hr hm] at h1
  have h2 : 0 < r + m := add_pos hr hm
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt h2.le]
  refine (mul_le_mul_of_nonneg_left h1 h2.le).trans (le_of_eq ?_)
  have h3 : 0 < r + m + 1 := by linarith
  field_simp




theorem abs_integral_pathTest_sub_le (hr : 0 < r) (hm : 0 < m) (hH : IsPathTest H) :
    |∫ D, H (scaledPath (r + m) D) ∂(stickLaw (r + m) (add_pos hr hm) (volume : Measure I)) -
      ∫ D, H (scaledPath m D) ∂(stickLaw m hm (volume : Measure I))| ≤
      √(r * (r + 1) / (r + m + 1)) + (√(r + m) - √m) := by
  have := isProbabilityMeasureBeta hr hm
  let ρ : Measure (ℝ × ProbabilityMeasure I × ProbabilityMeasure I) :=
    (betaMeasure r m).prod
      ((stickLaw r hr (volume : Measure I)).prod (stickLaw m hm (volume : Measure I)))
  have hv : ENNReal.ofReal (r + m) • (volume : Measure I) =
      ENNReal.ofReal r • volume + ENNReal.ofReal m • volume := by
    rw [ENNReal.ofReal_add hr.le hm.le, add_smul]
  have hadd := stickLaw_add hr hm (volume : Measure I) volume volume hv
  have hcm : Measurable fun t : ℝ × ProbabilityMeasure I × ProbabilityMeasure I =>
      combine t.1 t.2.1 t.2.2 :=
    measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd
  have hsnd : ρ.map (fun t => t.2.2) = stickLaw m hm (volume : Measure I) := by
    have h1 : MeasurePreserving (fun t : ℝ × ProbabilityMeasure I × ProbabilityMeasure I => t.2) ρ
        ((stickLaw r hr (volume : Measure I)).prod (stickLaw m hm (volume : Measure I))) :=
      measurePreserving_snd
    exact (measurePreserving_snd.comp h1).map_eq
  have hX : Measurable fun t : ℝ × ProbabilityMeasure I × ProbabilityMeasure I =>
      H (scaledPath (r + m) (combine t.1 t.2.1 t.2.2)) := (hH.measurable_comp _).comp hcm
  have hY : Measurable fun t : ℝ × ProbabilityMeasure I × ProbabilityMeasure I =>
      H (scaledPath m t.2.2) := (hH.measurable_comp _).comp measurable_snd.snd
  have hXi : Integrable (fun t => H (scaledPath (r + m) (combine t.1 t.2.1 t.2.2))) ρ :=
    Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ fun t => hH.abs_le _)
  have hYi : Integrable (fun t => H (scaledPath m t.2.2)) ρ :=
    Integrable.of_bound hY.aestronglyMeasurable 1 (ae_of_all _ fun t => hH.abs_le _)
  have hw : ∀ᵐ t ∂ρ, 0 < t.1 ∧ t.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae (beta_open_interval r m)
  have hwi : Integrable (fun w : ℝ => w) (betaMeasure r m) :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1
      ((beta_open_interval r m).mono fun w hw => by
        rw [Real.norm_of_nonneg hw.1.le]
        exact hw.2.le)
  have hwi' : Integrable (fun t : ℝ × ProbabilityMeasure I × ProbabilityMeasure I => t.1) ρ :=
    hwi.comp_fst _
  have hwe : ∫ t, t.1 ∂ρ = ∫ w, w ∂(betaMeasure r m) := by
    have h := integral_fun_fst (μ := betaMeasure r m)
      (ν := (stickLaw r hr (volume : Measure I)).prod (stickLaw m hm (volume : Measure I)))
      fun w : ℝ => w
    simpa using h
  have hI1 : ∫ D, H (scaledPath (r + m) D)
      ∂(stickLaw (r + m) (add_pos hr hm) (volume : Measure I)) =
      ∫ t, H (scaledPath (r + m) (combine t.1 t.2.1 t.2.2)) ∂ρ := by
    rw [← hadd]
    exact integral_map hcm.aemeasurable (hH.measurable_comp _).aestronglyMeasurable
  have hI2 : ∫ D, H (scaledPath m D) ∂(stickLaw m hm (volume : Measure I)) =
      ∫ t, H (scaledPath m t.2.2) ∂ρ := by
    rw [← hsnd]
    exact integral_map measurable_snd.snd.aemeasurable (hH.measurable_comp _).aestronglyMeasurable
  rw [hI1, hI2, ← integral_sub hXi hYi]
  refine abs_integral_le_integral_abs.trans ?_
  have h5 : ∫ t, (√(r + m) * t.1 + (√(r + m) - √m)) ∂ρ =
      √(r + m) * ∫ w, w ∂(betaMeasure r m) + (√(r + m) - √m) := by
    rw [integral_add (hwi'.const_mul _) (integrable_const _), integral_const_mul, hwe,
      integral_const]
    simp
  calc ∫ t, |H (scaledPath (r + m) (combine t.1 t.2.1 t.2.2)) - H (scaledPath m t.2.2)| ∂ρ
      ≤ ∫ t, (√(r + m) * t.1 + (√(r + m) - √m)) ∂ρ := by
        refine integral_mono_ae (hXi.sub hYi).abs
          ((hwi'.const_mul _).add (integrable_const _)) (hw.mono fun t ht => ?_)
        exact hH.lipschitz _ _ _ fun u => abs_scaledPath_combine_sub_le hr.le ht _ _ u
    _ ≤ _ := by
        rw [h5]
        exact add_le_add_left (sqrt_mul_integral_weight_le hr hm) _

private theorem mass_error_le (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hm : 0 < m) :
    √(r * (r + 1) / (r + m + 1)) + (√(r + m) - √m) ≤ 3 / √(r + m) := by
  have hs : 0 < r + m := by linarith
  have hs' : 0 < √(r + m) := Real.sqrt_pos.2 hs
  have h1 : √(r * (r + 1) / (r + m + 1)) ≤ 2 / √(r + m) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hs.le, div_le_div_iff₀ (by linarith) hs]
    nlinarith [mul_nonneg hr0 hs.le, mul_nonneg hr0 hr0]
  have h2 : √(r + m) - √m ≤ 1 / √(r + m) := by
    rw [le_div_iff₀ hs', sub_mul, Real.mul_self_sqrt hs.le]
    have h3 : √m * √m ≤ √m * √(r + m) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg m)
    rw [Real.mul_self_sqrt hm.le] at h3
    linarith
  calc _ ≤ 2 / √(r + m) + 1 / √(r + m) := add_le_add h1 h2
    _ = 3 / √(r + m) := by ring

 
theorem BridgeLimit.exists_forall_real (hJ : BridgeLimit β P) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s → ∀ H, IsPathTest H →
      |∫ D, H (scaledPath s D) ∂(stickLaw s hs (volume : Measure I)) -
        ∫ ω, H (fun t => β t ω) ∂P| ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := hJ (ε / 2) (half_pos hε)
  refine ⟨max (m₀ + 1) ((6 / ε) ^ 2), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun s hs hs₀ H hH => ?_⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (m : ℝ) ≤ s ∧ s < m + 1 :=
    ⟨⌊s⌋₊, Nat.floor_le hs.le, Nat.lt_floor_add_one s⟩
  have h1 : (m₀ : ℝ) + 1 ≤ s := (le_max_left _ _).trans hs₀
  have h2 : (m₀ : ℝ) < m := by linarith
  have hm : (0 : ℝ) < m := (Nat.cast_nonneg m₀).trans_lt h2
  have h3 := hm₀ m hm (Nat.cast_lt.1 h2).le H hH
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, s = r + m := ⟨s - m, by ring⟩
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  rcases hr0.eq_or_lt with h0 | h0
  · subst h0
    have h4 : stickLaw (0 + m) hs (volume : Measure I) = stickLaw m hm volume :=
      stickLaw_congr (zero_add _) rfl
    rw [h4, zero_add]
    linarith
  · have h4 := abs_integral_pathTest_sub_le h0 hm hH
    have h5 := mass_error_le hr0 hr1 hm
    have h6 : 3 / √(r + m) ≤ ε / 2 := by
      have h7 : 6 / ε ≤ √(r + m) := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hs₀)
      rw [div_le_iff₀ (Real.sqrt_pos.2 hs)]
      rw [div_le_iff₀ hε] at h7
      linarith
    calc _ ≤ |∫ D, H (scaledPath (r + m) D) ∂(stickLaw (r + m) hs (volume : Measure I)) -
            ∫ D, H (scaledPath m D) ∂(stickLaw m hm (volume : Measure I))| +
          |∫ D, H (scaledPath m D) ∂(stickLaw m hm (volume : Measure I)) -
            ∫ ω, H (fun t => β t ω) ∂P| := abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add ((h4.trans h5).trans h6) h3
      _ = ε := add_halves ε

end Mass

section Levels

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {h : ℝ → ℝ}



theorem isPathTest_endpointSum (h1 : ∀ x, |h x| ≤ 1) (h2 : LipschitzWith 1 h) (hb : 0 ≤ b) (N : ℕ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsPathTest fun g => h (-endpointSum b N fun y => g (level ν y)) / max 1 (2 * b) := by
  have hc : 1 ≤ max 1 (2 * b) := le_max_left _ _
  have hc0 : 0 < max 1 (2 * b) := zero_lt_one.trans_le hc
  refine ⟨?_, fun g => ?_, fun g g' δ hδ => ?_⟩
  · refine (h2.continuous.measurable.comp (Measurable.neg ?_)).div_const _
    exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).const_mul _
  · rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    exact (h1 _).trans hc
  · have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
    have h3 := abs_endpointSum_sub_le (N := N) hb hδ0 fun y => hδ (level ν y)
    have h4 := h2.dist_le_mul (-endpointSum b N fun y => g (level ν y))
      (-endpointSum b N fun y => g' (level ν y))
    rw [dist_neg_neg, Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h4
    rw [← sub_div, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h5 : 2 * b * δ ≤ δ * max 1 (2 * b) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0
    exact (h4.trans h3).trans h5



theorem tendsto_endpointSum_scaledPath (hb : 0 ≤ b) (s : ℝ) (D : ProbabilityMeasure I) :
    Tendsto (fun N => endpointSum b N fun y => scaledPath s D (level ν y)) atTop
      (𝓝 (∫ y in (-b)..b, scaledPath s D (level ν y))) :=
  tendsto_endpointSum hb ((measurable_scaledPath_right D s).comp (measurable_level ν))
    (fun _ => abs_scaledPath_le D _)
    (continuousWithinAt_comp_level ν (continuousWithinAt_scaledPath D s))

theorem measurable_integral_scaledPath (hb : 0 ≤ b) (s : ℝ) :
    Measurable fun D : ProbabilityMeasure I => ∫ y in (-b)..b, scaledPath s D (level ν y) :=
  measurable_of_tendsto_metrizable
    (fun _ => Finset.measurable_sum _ fun _ _ => (measurable_scaledPath s _).const_mul _)
    (tendsto_pi_nhds.2 fun D => tendsto_endpointSum_scaledPath hb s D)



theorem abs_integral_levelIntegral_sub_le (hβ : IsBridge β P) (hs : 0 < s)
    (hc : ∀ H, IsPathTest H → |∫ D, H (scaledPath s D) ∂(stickLaw s hs (volume : Measure I)) -
      ∫ ω, H (fun t => β t ω) ∂P| ≤ ε)
    (h1 : ∀ x, |h x| ≤ 1) (h2 : LipschitzWith 1 h) (hb : 0 ≤ b) :
    |∫ D, h (-∫ y in (-b)..b, scaledPath s D (level ν y)) ∂(stickLaw s hs (volume : Measure I)) -
      ∫ ω, h (-∫ y in (-b)..b, β (level ν y) ω) ∂P| ≤ ε * max 1 (2 * b) := by
  have := hβ.isProbabilityMeasure
  have hc0 : 0 < max 1 (2 * b) := zero_lt_one.trans_le (le_max_left _ _)
  have h3 (N : ℕ) : |∫ D, h (-endpointSum b N fun y => scaledPath s D (level ν y))
        ∂(stickLaw s hs (volume : Measure I)) -
      ∫ ω, h (-endpointSum b N fun y => β (level ν y) ω) ∂P| ≤ ε * max 1 (2 * b) := by
    have h4 := hc _ (isPathTest_endpointSum h1 h2 hb N ν)
    rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hc0, div_le_iff₀ hc0] at h4
    exact h4
  have h5 : Tendsto (fun N => ∫ D, h (-endpointSum b N fun y => scaledPath s D (level ν y))
        ∂(stickLaw s hs (volume : Measure I))) atTop
      (𝓝 (∫ D, h (-∫ y in (-b)..b, scaledPath s D (level ν y))
        ∂(stickLaw s hs (volume : Measure I)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
      (integrable_const _) (fun N => ae_of_all _ fun D => h1 _) (ae_of_all _ fun D => ?_)
    · refine (h2.continuous.measurable.comp (Measurable.neg ?_)).aestronglyMeasurable
      exact Finset.measurable_sum _ fun k _ => (measurable_scaledPath s _).const_mul _
    · exact (h2.continuous.tendsto _).comp (tendsto_endpointSum_scaledPath hb s D).neg
  have h6 : Tendsto (fun N => ∫ ω, h (-endpointSum b N fun y => β (level ν y) ω) ∂P) atTop
      (𝓝 (∫ ω, h (-∫ y in (-b)..b, β (level ν y) ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
      (integrable_const _) (fun N => ae_of_all _ fun ω => h1 _) (ae_of_all _ fun ω => ?_)
    · refine (h2.continuous.measurable.comp (Measurable.neg ?_)).aestronglyMeasurable
      exact Finset.measurable_sum _ fun k _ => (hβ.measurable _).const_mul _
    · exact (h2.continuous.tendsto _).comp (hβ.tendsto_endpointSum hb ω).neg
  exact le_of_tendsto (h5.sub h6).abs (Eventually.of_forall h3)

end Levels






theorem uniform_scalar_limit_of_bridge (hβ : IsBridge β P) (hJ : BridgeLimit β P) (hb : 0 ≤ b)
    (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type u} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ),
        Measurable f → (∀ x, |f x| ≤ b) →
        ∀ h : ℝ → ℝ, (∀ x, |h x| ≤ 1) → LipschitzWith 1 h →
          |∫ M, h (√s * (∫ x, f x ∂((M : ProbabilityMeasure E) : Measure E) - ∫ x, f x ∂q))
              ∂(stickLaw s hs q) - ∫ x, h x ∂(gaussianReal 0 Var[f; q].toNNReal)| ≤ ε := by
  have hc0 : 0 < max 1 (2 * b) := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨s₀, hs₀, h0⟩ := hJ.exists_forall_real (div_pos hε hc0)
  refine ⟨s₀, hs₀, fun s hs hss E _ q _ f hf hfb h h1 h2 => ?_⟩
  have : IsProbabilityMeasure (q.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hν : ∀ᵐ y ∂(q.map f), y ∈ Icc (-b) b :=
    (ae_map_iff hf.aemeasurable measurableSet_Icc).2 (ae_of_all _ fun x => abs_le.1 (hfb x))
  have h3 := abs_integral_levelIntegral_sub_le (ν := q.map f) hβ hs (h0 s hs hss) h1 h2 hb
  rw [div_mul_cancel₀ _ hc0.ne'] at h3
  have hGm : Measurable fun M : ProbabilityMeasure E =>
      √s * (∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q) :=
    (((hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable).sub_const _).const_mul
      _
  have h4 := map_scaled_mean_eq hs hb q hf hfb (q.map f) rfl
  have hhm {μ : Measure ℝ} : AEStronglyMeasurable h μ := h2.continuous.aestronglyMeasurable
  have h5 : ∫ M, h (√s * (∫ x, f x ∂((M : ProbabilityMeasure E) : Measure E) - ∫ x, f x ∂q))
        ∂(stickLaw s hs q) =
      ∫ D, h (-∫ y in (-b)..b, scaledPath s D (level (q.map f) y))
        ∂(stickLaw s hs (volume : Measure I)) := by
    rw [← integral_map hGm.aemeasurable hhm, h4]
    exact integral_map (measurable_integral_scaledPath hb s).neg.aemeasurable hhm
  have h6 : ∫ ω, h (-∫ y in (-b)..b, β (level (q.map f) y) ω) ∂P =
      ∫ x, h x ∂(gaussianReal 0 Var[f; q].toNNReal) := by
    have h7 : Var[fun x => x; q.map f] = Var[f; q] :=
      variance_map measurable_id.aemeasurable hf.aemeasurable
    have h8 := map_integral_bridge hβ hb hν
    have h9 : P.map (fun ω => -∫ y in (-b)..b, β (level (q.map f) y) ω) =
        gaussianReal 0 Var[f; q].toNNReal := by
      have h10 := Measure.map_map (μ := P) measurable_neg (hβ.measurable_integral (ν := q.map f) hb)
      rw [h8, h7, gaussianReal_map_neg, neg_zero] at h10
      exact h10.symm
    rw [← h9]
    exact (integral_map (hβ.measurable_integral hb).neg.aemeasurable hhm).symm
  rw [h5, ← h6]
  exact h3

end CovarianceLoss.Intervention
