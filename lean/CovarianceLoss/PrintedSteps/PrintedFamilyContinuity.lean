import CovarianceLoss.GaussianInterval.StickPartition
import CovarianceLoss.GaussianInterval.VariationBounds
import CovarianceLoss.PrintedSteps.DirichletDensity
import CovarianceLoss.TransportRegion.PrintedContinuity
import CovarianceLoss.WeakTransport























namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.TransportRegion
open scoped ENNReal NNReal

section Mapped

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {μ : ℕ → Measure Ω} {ν : Measure Ω}
  [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] {F : ℕ → Ω → H} {G : Ω → H}



theorem tendsto_wassersteinTwo_map (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hμ : Tendsto (fun n => tvDist (μ n) ν) atTop (𝓝 0))
    (hFG : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) {B : ℝ}
    (hB : ∀ n ω, ‖F n ω‖ ≤ B) :
    Tendsto (fun n => wassersteinTwo ((μ n).map (F n)) (ν.map G)) atTop (𝓝 0) := by
  have hp (n : ℕ) : IsProbabilityMeasure ((μ n).map (F n)) :=
    (Measure.isProbabilityMeasure_map_iff (hF n).aemeasurable).2 inferInstance
  have hq : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  let Q : ℕ → ProbabilityMeasure H := fun n => ⟨(μ n).map (F n), hp n⟩
  let P : ProbabilityMeasure H := ⟨ν.map G, hq⟩
  have ht : Tendsto Q atTop (𝓝 P) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have e1 (n : ℕ) : ∫ z, f z ∂(Q n : Measure H) = ∫ ω, f (F n ω) ∂μ n :=
      integral_map (hF n).aemeasurable f.continuous.aestronglyMeasurable
    have e2 : ∫ z, f z ∂(P : Measure H) = ∫ ω, f (G ω) ∂ν :=
      integral_map hG.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [e1, e2]
    have hm (n : ℕ) : Measurable fun ω => f (F n ω) := f.continuous.measurable.comp (hF n)
    have h1 : Tendsto (fun n => ∫ ω, f (F n ω) ∂ν) atTop (𝓝 (∫ ω, f (G ω) ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _)
        (hFG.mono fun ω h => (f.continuous.tendsto _).comp h)
    have h2 : Tendsto (fun n => ∫ ω, f (F n ω) ∂μ n - ∫ ω, f (F n ω) ∂ν) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => norm_integral_sub_le_tvDist (hm n).stronglyMeasurable
        fun ω => f.norm_coe_le_norm _) ?_
      simpa only [zero_mul] using hμ.mul_const ‖f‖
    simpa only [sub_add_cancel, zero_add] using h2.add h1
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ENNReal.ofReal (B ^ 4) = K := ⟨(B ^ 4).toNNReal, rfl⟩
  have hm4 : Measurable fun z : H => ENNReal.ofReal (‖z‖ ^ 4) :=
    (measurable_norm.pow_const 4).ennreal_ofReal
  have hb (n : ℕ) : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q n : Measure H) ≤ K := by
    have h1 : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q n : Measure H) =
        ∫⁻ ω, ENNReal.ofReal (‖F n ω‖ ^ 4) ∂μ n := lintegral_map hm4 (hF n)
    have h2 : ∫⁻ ω, ENNReal.ofReal (‖F n ω‖ ^ 4) ∂μ n ≤ ∫⁻ _, ENNReal.ofReal (B ^ 4) ∂μ n :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hB n ω) 4)
    rw [h1]
    refine h2.trans ?_
    rw [lintegral_const, measure_univ, mul_one, hK]
  have h : Tendsto (fun n => wassersteinTwo (Q n : Measure H) (P : Measure H)) atTop (𝓝 0) :=
    tendsto_wassersteinTwo_of_fourth ht hb
  exact h

end Mapped

section Simplex

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]



theorem measurableSpace_le_comap_weights :
    (inferInstance : MeasurableSpace (ProbabilityMeasure E)) ≤
      MeasurableSpace.comap (cellVector (id : E → E)) inferInstance := by
  have key (s : Set E) (hs : MeasurableSet s) :
      MeasurableSpace.comap (fun p : ProbabilityMeasure E => (p : Measure E) s) (borel ℝ≥0∞) ≤
        MeasurableSpace.comap (cellVector (id : E → E)) inferInstance := by
    classical
    have hg : Measurable fun u : E → ℝ => ENNReal.ofReal (∑ e, if e ∈ s then u e else 0) :=
      (Finset.measurable_fun_sum _ fun e _ => by
        by_cases he : e ∈ s
        · simpa only [he, ite_true] using measurable_pi_apply e
        · simpa only [he, ite_false] using measurable_const).ennreal_ofReal
    have he : (fun p : ProbabilityMeasure E => (p : Measure E) s) =
        (fun u : E → ℝ => ENNReal.ofReal (∑ e, if e ∈ s then u e else 0)) ∘ cellVector id := by
      funext p
      have h1 : ∑ e, (if e ∈ s then cellVector id p e else 0) = (p : Measure E).real s := by
        rw [← Finset.sum_filter]
        have h2 := sum_measureReal_singleton (μ := (p : Measure E)) (Finset.univ.filter (· ∈ s))
        rw [Finset.coe_filter_univ] at h2
        exact h2
      change (p : Measure E) s = ENNReal.ofReal (∑ e, if e ∈ s then cellVector id p e else 0)
      rw [h1, ofReal_measureReal]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  change MeasurableSpace.comap Subtype.val (⨆ (s : Set E) (_ : MeasurableSet s),
    (borel ℝ≥0∞).comap fun μ : Measure E => μ s) ≤ _
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le key

 
theorem map_weights_stickLaw {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    (stickLaw s hs q).map (cellVector id) = gammaNormalizedLaw fun e => s * q.real {e} :=
  map_cellVector_stickLaw hs q measurable_id



theorem tvDist_stickLaw_le {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (q q' : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] :
    tvDist (stickLaw s hs q) (stickLaw s' hs' q') ≤
      tvDist (gammaNormalizedLaw fun e => s * q.real {e})
        (gammaNormalizedLaw fun e => s' * q'.real {e}) := by
  have := isProbabilityMeasure_gammaNormalizedLaw (α := fun e => s * q.real {e})
    fun e => mul_nonneg hs.le measureReal_nonneg
  have := isProbabilityMeasure_gammaNormalizedLaw (α := fun e => s' * q'.real {e})
    fun e => mul_nonneg hs'.le measureReal_nonneg
  refine (div_le_div_iff_of_pos_right two_pos).1
    (half_tvDist_le_of_events _ _ fun A hA => ?_)
  obtain ⟨B, hB, rfl⟩ := measurableSpace_le_comap_weights A hA
  have hv : Measurable (cellVector (id : E → E)) := measurable_cellVector measurable_id
  rw [← map_measureReal_apply hv hB, ← map_measureReal_apply hv hB, map_weights_stickLaw,
    map_weights_stickLaw]
  exact abs_real_sub_le_half_tvDist _ _ hB

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]



theorem tendsto_tvDist_stickLaw {s : ℝ} (hs : 0 < s) {q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (q i)] {p : Measure E} [IsProbabilityMeasure p]
    (hp : ∀ e, 0 < p.real {e}) (h : ∀ e, Tendsto (fun i => (q i).real {e}) l (𝓝 (p.real {e}))) :
    Tendsto (fun i => tvDist (stickLaw s hs (q i)) (stickLaw s hs p)) l (𝓝 0) := by
  have : Nonempty E := p.nonempty_of_neZero
  exact squeeze_zero (fun i => tvDist_nonneg) (fun i => tvDist_stickLaw_le hs hs (q i) p)
    (tendsto_tvDist_dirichlet (fun e => mul_pos hs (hp e))
      (tendsto_pi_nhds.2 fun e => (h e).const_mul s))

end Simplex

section Printed

variable {s z : ℝ} {ρ : Set.Icc (0 : ℝ) 1}

 
theorem signLaw_real_singleton (ρ : Set.Icc (0 : ℝ) 1) (e : Bool × Bool) :
    (signLaw ρ).real {e} = (1 + ρ * (signX e * signY e)) / 4 := by
  rw [← integral_indicator_one (measurableSet_singleton e), integral_signLaw]
  obtain ⟨x, y⟩ := e
  cases x <;> cases y <;> simp [signX, signY, sgn, indicator] <;> ring

theorem signX_mul_signY (e : Bool × Bool) : signX e * signY e = 1 ∨ signX e * signY e = -1 := by
  obtain ⟨x, y⟩ := e
  cases x <;> cases y <;> simp [signX, signY, sgn]



theorem sign_parameters (hs : 0 < s) (hz : 0 < z) (hρ : (ρ : ℝ) ^ 2 ≤ 1 - z) (e : Bool × Bool) :
    0 < s * (1 - √(1 - z)) / 4 ∧ s * (1 - √(1 - z)) / 4 ≤ s * (signLaw ρ).real {e} ∧
      s * (signLaw ρ).real {e} ≤ s := by
  have h1 : √(1 - z) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have h2 : (ρ : ℝ) ≤ √(1 - z) := (le_abs_self _).trans (Real.abs_le_sqrt hρ)
  have h3 : 0 ≤ (ρ : ℝ) := ρ.2.1
  have h4 : (ρ : ℝ) ≤ 1 := ρ.2.2
  rw [signLaw_real_singleton]
  refine ⟨by nlinarith, ?_, ?_⟩ <;> rcases signX_mul_signY e with h | h <;> rw [h] <;> nlinarith



theorem sign_weights_le_smul (hs : 0 < s) (hz : 0 < z) :
    ∃ κ : ℝ≥0, ∀ ρ : Set.Icc (0 : ℝ) 1, (ρ : ℝ) ^ 2 ≤ 1 - z →
      (stickLaw s hs (signLaw ρ)).map (cellVector id) ≤
        (κ : ℝ≥0∞) • gammaNormalizedLaw fun _ : Bool × Bool => s * (1 - √(1 - z)) / 4 := by
  refine ⟨(powerMean (fun _ : Bool × Bool => s * (1 - √(1 - z)) / 4)
    ((fun _ => s) - fun _ => s * (1 - √(1 - z)) / 4))⁻¹.toNNReal, fun ρ hρ => ?_⟩
  rw [map_weights_stickLaw]
  exact dirichlet_le_smul (C := fun _ => s) (fun e => (sign_parameters hs hz hρ e).1)
    (fun e => (sign_parameters hs hz hρ e).2.1) fun e => (sign_parameters hs hz hρ e).2.2

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → Set.Icc (0 : ℝ) 1}



theorem tendsto_tvDist_signLaw (hs : 0 < s) (hρ : (ρ : ℝ) < 1) (h : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => tvDist (stickLaw s hs (signLaw (r i))) (stickLaw s hs (signLaw ρ))) l
      (𝓝 0) := by
  refine tendsto_tvDist_stickLaw hs (fun e => ?_) fun e => ?_
  · have h3 : 0 ≤ (ρ : ℝ) := ρ.2.1
    rw [signLaw_real_singleton]
    rcases signX_mul_signY e with h | h <;> rw [h] <;> linarith
  · simp_rw [signLaw_real_singleton]
    exact ((((continuous_subtypeVal.tendsto ρ).comp h).mul_const _).const_add 1).div_const 4

end Printed

section Feature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e₀ e₁ : H} {n : ℕ} {s z : ℝ}



noncomputable def printedFeature (z : ℝ) (n : ℕ) (e₀ e₁ : H) (ρ : ℝ)
    (p : ProbabilityMeasure (Bool × Bool)) : H :=
  √n • ∫ e, planar e₀ e₁ (printedAlpha z ρ) signX (fun e => printedBeta z ρ * signY e) e
    ∂(p : Measure (Bool × Bool))

theorem printedFeature_eq [CompleteSpace H] (ρ : ℝ) (p : ProbabilityMeasure (Bool × Bool)) :
    printedFeature z n e₀ e₁ ρ p =
      √n • ((printedAlpha z ρ * ∫ e, signX e ∂(p : Measure (Bool × Bool))) • e₀ +
        (printedBeta z ρ * ∫ e, signY e ∂(p : Measure (Bool × Bool))) • e₁) := by
  rw [printedFeature, integral_planar measurable_signX (measurable_of_countable _)
    (B := 1) (C := |printedBeta z ρ|) (fun e => (abs_signX e).le)
    (fun e => by rw [abs_mul, abs_signY, mul_one]), integral_const_mul]

theorem printed_coefficients_le_one (hz : 0 < z) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1 - z) :
    |printedAlpha z ρ| ≤ 1 ∧ |printedBeta z ρ| ≤ 1 := by
  have h := (printed_coefficients hz hρ).2
  exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (printedBeta z ρ)]),
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (printedAlpha z ρ)])⟩

 
theorem norm_printedFeature_le (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (hz : 0 < z) {ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1 - z) (p : ProbabilityMeasure (Bool × Bool)) :
    ‖printedFeature z n e₀ e₁ ρ p‖ ≤ √n * 2 := by
  obtain ⟨hα, hβ⟩ := printed_coefficients_le_one hz hρ
  have h (e : Bool × Bool) :
      ‖planar e₀ e₁ (printedAlpha z ρ) signX (fun e => printedBeta z ρ * signY e) e‖ ≤ 2 :=
    (norm_planar_le h₀ h₁ (B := 1) (C := 1) (fun e => (abs_signX e).le)
      (fun e => by rwa [abs_mul, abs_signY, mul_one]) e).trans (by linarith)
  have h2 := norm_integral_le_of_norm_le_const (μ := (p : Measure (Bool × Bool))) (ae_of_all _ h)
  rw [probReal_univ, mul_one] at h2
  rw [printedFeature, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)

theorem continuous_printedAlpha (hz : 0 < z) :
    Continuous fun ρ : {ρ : ℝ // ρ ^ 2 ≤ 1 - z} => printedAlpha z ρ :=
  Real.continuous_sqrt.comp (continuous_const.div
    (continuous_const.sub (continuous_subtypeVal.pow 2)) fun ρ => by
      have h1 : (ρ : ℝ) ^ 2 ≤ 1 - z := ρ.2
      have h2 : 0 < 1 - (ρ : ℝ) ^ 2 := by linarith
      exact h2.ne')

theorem continuous_printedBeta (hz : 0 < z) :
    Continuous fun ρ : {ρ : ℝ // ρ ^ 2 ≤ 1 - z} => printedBeta z ρ :=
  Real.continuous_sqrt.comp (continuous_const.sub ((continuous_printedAlpha hz).pow 2))



theorem continuous_printedFeature [CompleteSpace H] (hz : 0 < z) :
    Continuous fun x : ProbabilityMeasure (Bool × Bool) × {ρ : ℝ // ρ ^ 2 ≤ 1 - z} =>
      printedFeature z n e₀ e₁ x.2 x.1 := by
  have hc (f : Bool × Bool → ℝ) : Continuous fun p : ProbabilityMeasure (Bool × Bool) =>
      ∫ e, f e ∂(p : Measure (Bool × Bool)) :=
    ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact ⟨f, continuous_of_discreteTopology⟩)
  simp_rw [printedFeature_eq]
  exact continuous_const.smul ((((continuous_printedAlpha hz).comp continuous_snd).mul
    ((hc signX).comp continuous_fst)).smul continuous_const |>.add
      ((((continuous_printedBeta hz).comp continuous_snd).mul
        ((hc signY).comp continuous_fst)).smul continuous_const))



abbrev PrintedParameter (z : ℝ) : Type := {ρ : Set.Icc (0 : ℝ) 1 // (ρ : ℝ) ^ 2 ≤ 1 - z}

theorem continuous_printedFeature_param [CompleteSpace H] (hz : 0 < z)
    (p : ProbabilityMeasure (Bool × Bool)) :
    Continuous fun ρ : PrintedParameter z => printedFeature z n e₀ e₁ ρ.1 p := by
  have hi : Continuous fun ρ : PrintedParameter z =>
      (⟨(ρ.1 : ℝ), ρ.2⟩ : {ρ : ℝ // ρ ^ 2 ≤ 1 - z}) :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) fun ρ => ρ.2
  have h := (continuous_printedFeature (n := n) (e₀ := e₀) (e₁ := e₁) hz).comp
    ((continuous_const (y := p)).prodMk hi)
  exact h

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem measurable_printedFeature (ρ : ℝ) : Measurable (printedFeature z n e₀ e₁ ρ) := by
  have hm (f : Bool × Bool → ℝ) : Measurable fun p : ProbabilityMeasure (Bool × Bool) =>
      ∫ e, f e ∂(p : Measure (Bool × Bool)) :=
    ((measurable_of_countable f).stronglyMeasurable.integral_kernel
      (κ := evaluation (Bool × Bool))).measurable
  have h : printedFeature z n e₀ e₁ ρ = fun p : ProbabilityMeasure (Bool × Bool) =>
      √n • ((printedAlpha z ρ * ∫ e, signX e ∂(p : Measure (Bool × Bool))) • e₀ +
        (printedBeta z ρ * ∫ e, signY e ∂(p : Measure (Bool × Bool))) • e₁) :=
    funext fun p => printedFeature_eq ρ p
  rw [h]
  exact ((((hm signX).const_mul _).smul_const e₀).add
    (((hm signY).const_mul _).smul_const e₁)).const_smul _



theorem tendsto_wassersteinTwo_printedFeature (hs : 0 < s) (hz : 0 < z) (h₀ : ‖e₀‖ = 1)
    (h₁ : ‖e₁‖ = 1) (ρ : PrintedParameter z) :
    Tendsto (fun r : PrintedParameter z => wassersteinTwo
      ((stickLaw s hs (signLaw r.1)).map (printedFeature z n e₀ e₁ r.1))
      ((stickLaw s hs (signLaw ρ.1)).map (printedFeature z n e₀ e₁ ρ.1))) (𝓝 ρ) (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun r hr => ?_
  have h1 : Tendsto (fun i => (r i).1) atTop (𝓝 ρ.1) := (continuous_subtypeVal.tendsto ρ).comp hr
  have h2 : (ρ.1 : ℝ) < 1 := by
    have := ρ.2
    nlinarith [ρ.1.2.1]
  have h4 (p : ProbabilityMeasure (Bool × Bool)) :
      Tendsto (fun i => printedFeature z n e₀ e₁ (r i).1 p) atTop
        (𝓝 (printedFeature z n e₀ e₁ ρ.1 p)) :=
    ((continuous_printedFeature_param hz p).tendsto ρ).comp hr
  have h5 (i : ℕ) (p : ProbabilityMeasure (Bool × Bool)) :
      ‖printedFeature z n e₀ e₁ (r i).1 p‖ ≤ √n * 2 := norm_printedFeature_le h₀ h₁ hz (r i).2 p
  exact tendsto_wassersteinTwo_map (fun i => measurable_printedFeature _)
    (measurable_printedFeature _) (tendsto_tvDist_signLaw hs h2 h1) (ae_of_all _ h4) h5




theorem tendsto_wassersteinTwo_printedRule {a : ℝ} (ha : 0 < a) (hn : 1 ≤ n) (hz : 0 < z)
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (x : Fin n → Bool × Bool) (ρ : PrintedParameter z) :
    let Φ : ℝ → Bool × Bool → H := fun ρ =>
      planar e₀ e₁ (printedAlpha z ρ) signX fun e => printedBeta z ρ * signY e
    let L : PrintedParameter z → Measure H := fun ρ =>
      (stickLaw (a + n) (by positivity) ((signRule ρ.1 ha n).opinion n x)).map
        fun p : ProbabilityMeasure (Bool × Bool) =>
          √n • (∫ e, Φ ρ.1 e ∂(p : Measure (Bool × Bool)) -
            ∫ e, Φ ρ.1 e ∂(signRule ρ.1 ha n).opinion n x)
    Tendsto (fun r => wassersteinTwo (L r) (L ρ)) (𝓝 ρ) (𝓝 0) := by
  intro Φ L
  have hL (r : PrintedParameter z) : L r = (stickLaw (a + n) (by positivity) (signLaw r.1)).map
      (printedFeature z n e₀ e₁ r.1) :=
    (printed_laws (e₀ := e₀) (e₁ := e₁) r.1 ha hn h₀ h₁ (printedAlpha z r.1)
      (printedBeta z r.1) x).2
  simp only [hL]
  exact tendsto_wassersteinTwo_printedFeature (by positivity) hz h₀ h₁ ρ

end Feature

end CovarianceLoss.PrintedSteps
