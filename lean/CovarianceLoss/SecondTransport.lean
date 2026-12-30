import CovarianceLoss.TransportMoments
import CovarianceLoss.TransportWeak

open MeasureTheory Set Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  {P : ProbabilityMeasure H} {Q : ℕ → ProbabilityMeasure H}

theorem tendsto_second_excess (hp : MemLp id 2 (P : Measure H)) :
    Tendsto (fun m : ℕ ↦ ∫ z, ‖z‖ ^ 2 - min (‖z‖ ^ 2) (m : ℝ) ∂(P : Measure H))
      atTop (𝓝 0) := by
  have hi : Integrable (fun z : H ↦ ‖z‖ ^ 2) (P : Measure H) :=
    hp.integrable_norm_pow (p := 2) (by decide)
  rw [← integral_zero H ℝ (μ := (P : Measure H))]
  refine tendsto_integral_of_dominated_convergence _ (fun _ ↦ by fun_prop) hi ?_ ?_
  · intro m
    filter_upwards with z
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact sub_le_self _ (by positivity)
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖z‖ ^ 2))]
      with m hm
    simp [min_eq_left hm]

theorem tendsto_clipped_second (ht : Tendsto Q atTop (𝓝 P)) (m : ℕ) :
    Tendsto (fun n ↦ ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂(Q n : Measure H)) atTop
      (𝓝 (∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂(P : Measure H))) := by
  let f : BoundedContinuousFunction H ℝ := .mkOfBound
    ⟨fun z ↦ min (‖z‖ ^ 2) (m : ℝ), by fun_prop⟩ m fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      change -(m : ℝ) ≤ min (‖x‖ ^ 2) m - min (‖y‖ ^ 2) m ∧
        min (‖x‖ ^ 2) m - min (‖y‖ ^ 2) m ≤ m
      constructor <;> linarith [min_le_right (‖x‖ ^ 2) (m : ℝ), min_le_right (‖y‖ ^ 2) (m : ℝ),
        show 0 ≤ min (‖x‖ ^ 2) (m : ℝ) by positivity, show 0 ≤ min (‖y‖ ^ 2) (m : ℝ) by positivity]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f

theorem integrable_clipped_second {μ : Measure H} (hi : MemLp id 2 μ) (m : ℕ) :
    Integrable (fun z : H ↦ min (‖z‖ ^ 2) (m : ℝ)) μ := by
  have h : Integrable (fun z : H ↦ ‖z‖ ^ 2) μ := hi.integrable_norm_pow (p := 2) (by decide)
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ min (‖z‖ ^ 2) (m : ℝ))]
  exact min_le_left _ _

theorem integral_second_excess {μ : Measure H} (hi : MemLp id 2 μ) (m : ℕ) :
    (∫ z, ‖z‖ ^ 2 - min (‖z‖ ^ 2) (m : ℝ) ∂μ) =
      (∫ z, ‖z‖ ^ 2 ∂μ) - ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂μ := by
  have h : Integrable (fun z : H ↦ ‖z‖ ^ 2) μ := hi.integrable_norm_pow (p := 2) (by decide)
  exact integral_sub h (integrable_clipped_second hi m)

theorem lintegral_second_excess {μ : Measure H} (hi : MemLp id 2 μ) (m : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2 - min (‖z‖ ^ 2) (m : ℝ)) ∂μ) =
      ENNReal.ofReal ((∫ z, ‖z‖ ^ 2 ∂μ) - ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂μ) := by
  rw [← integral_second_excess hi]
  have h : Integrable (fun z : H ↦ ‖z‖ ^ 2) μ := hi.integrable_norm_pow (p := 2) (by decide)
  exact (ofReal_integral_eq_lintegral_ofReal (h.sub (integrable_clipped_second hi m))
    (Eventually.of_forall fun _ ↦ sub_nonneg.mpr (min_le_left _ _))).symm

theorem tendsto_second_of_weak_upper (ht : Tendsto Q atTop (𝓝 P))
    (hp : MemLp id 2 (P : Measure H)) (hq : ∀ n, MemLp id 2 (Q n : Measure H))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 (∫ z, ‖z‖ ^ 2 ∂(P : Measure H))))
    (hu : ∀ n, (∫ z, ‖z‖ ^ 2 ∂(Q n : Measure H)) ≤ s n) :
    Tendsto (fun n ↦ ∫ z, ‖z‖ ^ 2 ∂(Q n : Measure H)) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂(P : Measure H))) := by
  refine tendsto_order.2 ⟨?_, fun b hb ↦ ?_⟩
  · intro b hb
    obtain ⟨m, hm⟩ := ((tendsto_second_excess hp).eventually
      (gt_mem_nhds (sub_pos.mpr hb))).exists
    rw [integral_second_excess hp] at hm
    filter_upwards [(tendsto_clipped_second ht m).eventually (lt_mem_nhds (by linarith :
      b < ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂(P : Measure H)))] with n hn
    have h : Integrable (fun z : H ↦ ‖z‖ ^ 2) (Q n : Measure H) :=
      (hq n).integrable_norm_pow (p := 2) (by decide)
    exact hn.trans_le (integral_mono (integrable_clipped_second (hq n) m) h
      (fun _ ↦ min_le_left _ _))
  · filter_upwards [hs.eventually (gt_mem_nhds hb)] with n hn
    exact (hu n).trans_lt hn

variable [SecondCountableTopology H]

theorem coupling_cost_second_le {p q : Measure H} {γ : Measure (H × H)} [IsProbabilityMeasure γ]
    (hx : γ.fst = p) (hy : γ.snd = q) (hp : MemLp id 2 p) (hq : MemLp id 2 q)
    (r : ℝ) (m : ℕ) :
    quadraticTransportSq p q ≤ ENNReal.ofReal (r ^ 2) +
      2 * (ENNReal.ofReal ((∫ z, ‖z‖ ^ 2 ∂p) - ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂p) +
        ENNReal.ofReal ((∫ z, ‖z‖ ^ 2 ∂q) - ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂q)) +
      ENNReal.ofReal (4 * m) * γ {z | r < dist z.1 z.2} := by
  let A := {z : H × H | r < dist z.1 z.2}
  let f := fun x : H ↦ ENNReal.ofReal (‖x‖ ^ 2 - min (‖x‖ ^ 2) (m : ℝ))
  have hm : Measurable f := by unfold f; fun_prop
  have ha : MeasurableSet A := measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  refine le_trans (iInf_le_of_le γ (iInf_le_of_le ‹IsProbabilityMeasure γ›
    (iInf_le_of_le hx (iInf_le_of_le hy le_rfl)))) ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (r ^ 2) + 2 * (f z.1 + f z.2) +
          A.indicator (fun _ ↦ ENNReal.ofReal (4 * m)) z ∂γ := by
      refine lintegral_mono fun z ↦ ?_
      rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
      by_cases h : z ∈ A
      · rw [indicator_of_mem h]
        have h0 (x : H) := sub_nonneg.mpr (min_le_left (‖x‖ ^ 2) (m : ℝ))
        have hxy : dist z.1 z.2 ≤ ‖z.1‖ + ‖z.2‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        have hd : dist z.1 z.2 ^ 2 ≤ 2 * ((‖z.1‖ ^ 2 - min (‖z.1‖ ^ 2) (m : ℝ)) +
            (‖z.2‖ ^ 2 - min (‖z.2‖ ^ 2) (m : ℝ))) + 4 * m := by
          linarith [pow_le_pow_left₀ dist_nonneg hxy 2, sq_nonneg (‖z.1‖ - ‖z.2‖),
            min_le_right (‖z.1‖ ^ 2) (m : ℝ), min_le_right (‖z.2‖ ^ 2) (m : ℝ)]
        refine (ENNReal.ofReal_le_ofReal hd).trans ?_
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg (h0 _) (h0 _))) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (h0 _) (h0 _), ENNReal.ofReal_ofNat]
        exact add_le_add_left le_add_self _
      · have hd : dist z.1 z.2 ≤ r := le_of_not_gt h
        exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hd 2))
          (le_trans le_self_add le_self_add)
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator ha),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ (by finiteness), lintegral_indicator_const ha,
        lintegral_add_left (show Measurable (fun z : H × H ↦ f z.1) from hm.comp measurable_fst),
        ← lintegral_map hm measurable_fst, ← lintegral_map hm measurable_snd,
        show γ.map Prod.fst = p from hx, show γ.map Prod.snd = q from hy,
        ← lintegral_second_excess hp m, ← lintegral_second_excess hq m]

theorem tendsto_wassersteinTwo_iff_weak_second (hp : MemLp id 2 (P : Measure H))
    (hq : ∀ n, MemLp id 2 (Q n : Measure H)) :
    Tendsto (fun n ↦ wassersteinTwo (Q n : Measure H) (P : Measure H)) atTop (𝓝 0) ↔
      Tendsto Q atTop (𝓝 P) ∧ Tendsto (fun n ↦ ∫ z, ‖z‖ ^ 2 ∂(Q n : Measure H)) atTop
        (𝓝 (∫ z, ‖z‖ ^ 2 ∂(P : Measure H))) := by
  constructor
  · intro h
    exact ⟨tendsto_weak_of_wassersteinTwo h,
      tendsto_second_of_transport hp hq (tendsto_transport_iff_wassersteinTwo.mpr h)⟩
  rintro ⟨ht, h₂⟩
  apply tendsto_transport_iff_wassersteinTwo.mp
  refine tendsto_order.2 ⟨fun a ha ↦ False.elim ((not_lt_of_ge bot_le) ha), ?_⟩
  intro b hb
  have hr0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal (h.pow 2)
  obtain ⟨r, hr, hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (hr0.eventually (gt_mem_nhds hb))).exists
  let e := fun (p : ProbabilityMeasure H) (m : ℕ) ↦
    ENNReal.ofReal ((∫ z, ‖z‖ ^ 2 ∂(p : Measure H)) - ∫ z, min (‖z‖ ^ 2) (m : ℝ) ∂(p : Measure H))
  have he : Tendsto (e P) atTop (𝓝 0) := by
    have hi := tendsto_second_excess hp
    simp_rw [integral_second_excess hp] at hi
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hi
  have hs : Tendsto (fun m ↦ ENNReal.ofReal (r ^ 2) + 2 * (e P m + e P m)) atTop
      (𝓝 (ENNReal.ofReal (r ^ 2))) := by
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := ENNReal.ofReal (r ^ 2))).add
      (ENNReal.Tendsto.const_mul (he.add he) (.inr (by finiteness : (2 : ℝ≥0∞) ≠ ∞)))
  obtain ⟨m, hm⟩ := (hs.eventually (gt_mem_nhds hr')).exists
  obtain ⟨γ, hγ, hx, hy, ht'⟩ := exists_concentrated_couplings ht (show 0 < r from hr)
  have he' : Tendsto (fun n ↦ e (Q n) m) atTop (𝓝 (e P m)) :=
    ENNReal.tendsto_ofReal (h₂.sub (tendsto_clipped_second ht m))
  have h := ((tendsto_const_nhds (x := ENNReal.ofReal (r ^ 2))).add
    (ENNReal.Tendsto.const_mul (he'.add (tendsto_const_nhds (x := e P m)))
      (.inr (by finiteness : (2 : ℝ≥0∞) ≠ ∞)))).add
        (ENNReal.Tendsto.const_mul ht' (.inr (ENNReal.ofReal_ne_top (r := 4 * m))))
  rw [mul_zero, add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hm)] with n hn
  let := hγ n
  exact (coupling_cost_second_le (hx n) (hy n) (hq n) hp r m).trans_lt hn

end CovarianceLoss.GaussianInterval
