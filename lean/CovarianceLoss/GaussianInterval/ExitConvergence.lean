import CovarianceLoss.GaussianInterval.CellLimits
import CovarianceLoss.GaussianInterval.ExitQuantile
import CovarianceLoss.GaussianInterval.ExitTerminal











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real

universe u

section Histories

variable {E : Type u} {m : ∀ n, (Fin n → E) → ℝ}

 
def distinctHistories (m : ∀ n, (Fin n → E) → ℝ) : Filter (Σ n, Fin n → E) :=
  (comap (fun p : Σ n, Fin n → E => p.1) atTop ⊓
    comap (fun p : Σ n, Fin n → E => m p.1 p.2) (𝓝 0)) ⊓ 𝓟 {p | Function.Injective p.2}

instance isCountablyGenerated_distinctHistories : (distinctHistories m).IsCountablyGenerated := by
  rw [distinctHistories]
  infer_instance

theorem tendsto_length (m : ∀ n, (Fin n → E) → ℝ) :
    Tendsto (fun p : Σ n, Fin n → E => p.1) (distinctHistories m) atTop :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_left)

theorem tendsto_statistic (m : ∀ n, (Fin n → E) → ℝ) :
    Tendsto (fun p : Σ n, Fin n → E => m p.1 p.2) (distinctHistories m) (𝓝 0) :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_right)

theorem eventually_injective (m : ∀ n, (Fin n → E) → ℝ) :
    ∀ᶠ p : Σ n, Fin n → E in distinctHistories m, Function.Injective p.2 :=
  mem_inf_of_right (mem_principal_self _)




theorem tendsto_measure_of_eventually {R : (Σ n, Fin n → E) → Prop}
    (h : ∀ᶠ p in distinctHistories m, R p) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Fin n → E}
    (hinj : ∀ n, ∀ᵐ ω ∂(μ n), Function.Injective (X n ω))
    (hm : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η ≤ |m n (X n ω)|}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ¬R ⟨n, X n ω⟩}) atTop (𝓝 0) := by
  rw [distinctHistories, eventually_inf_principal] at h
  obtain ⟨⟨n₀, η⟩, ⟨-, hη⟩, hR⟩ :=
    ((atTop_basis.comap _).inf (Metric.nhds_basis_ball.comap _)).eventually_iff.1 h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hm η hη)
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  calc μ n {ω | ¬R ⟨n, X n ω⟩}
      ≤ μ n ({ω | ¬Function.Injective (X n ω)} ∪ {ω | η ≤ |m n (X n ω)|}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        rw [mem_union, not_or] at hc
        have h1 : Function.Injective (X n ω) := not_not.1 hc.1
        have h2 : |m n (X n ω)| < η := not_le.1 hc.2
        refine hω (hR ⟨hn, ?_⟩ h1)
        rw [mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact h2
    _ ≤ μ n {ω | ¬Function.Injective (X n ω)} + μ n {ω | η ≤ |m n (X n ω)|} := measure_union_le _ _
    _ = μ n {ω | η ≤ |m n (X n ω)|} := by rw [ae_iff.1 (hinj n), zero_add]

end Histories

section Errors

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {c : ι → ℝ} {a : ℝ}

 
theorem tendsto_sineError (ha : 0 < a) (θ z : ℝ) (hN : Tendsto N l atTop)
    (hc : Tendsto c l (𝓝 0)) :
    Tendsto (fun i => HarmonicRule.sineError a θ z (N i) (c i)) l (𝓝 0) := by
  have h1 (C : ℝ) : Tendsto (fun i => C / (a + N i)) l (𝓝 0) :=
    (tendsto_const_div_add_nat C).comp hN
  have h2 : Tendsto (fun i => √(N i : ℝ) / (a + N i)) l (𝓝 0) := by
    have h := (tendsto_const_mul_sqrt_div ha 1).comp hN
    refine h.congr fun i => ?_
    rw [Function.comp_apply, one_mul]
  have h3 : Tendsto (fun i => clockStep a (N i) (N i)) l (𝓝 0) := by
    refine squeeze_zero (fun i => clockStep_nonneg ha (Nat.cast_nonneg _) le_rfl)
      (fun i => clockStep_le ha (Nat.cast_nonneg _) le_rfl) ?_
    refine (h1 1).congr fun i => ?_
    rw [one_div]
  have h4 : Tendsto (fun i => 2 * z ^ 2 / (N i : ℝ)) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * z ^ 2)).comp hN
  have h5 : Tendsto (fun i => 2 * c i ^ 2) l (𝓝 0) := by
    have h := (hc.pow 2).const_mul 2
    simpa using h
  have hf : Tendsto (fun i => HarmonicRule.firstError a θ (N i)) l (𝓝 0) := by
    have h := ((h3.const_mul (θ ^ 2 / 2)).add ((h2.const_mul 2).const_mul |θ|)).add (h1 a)
    simpa only [HarmonicRule.firstError, mul_zero, add_zero] using h
  have he : Tendsto (fun i => HarmonicRule.exitError a θ z (N i) (c i)) l (𝓝 0) := by
    have h := ((((h1 (a + 1)).add (h5.add h4)).const_mul (θ ^ 2 / 2)).add
      (h1 ((θ ^ 2 / 2) ^ 2))).add (h2.const_mul (32 * |θ| ^ 3)) |>.add
        (((h2.const_mul 2).const_mul |θ|).const_mul (θ ^ 2 / 2))
    simpa only [HarmonicRule.exitError, mul_zero, add_zero] using h
  have h := (hf.add he).add (h1 a)
  simpa only [HarmonicRule.sineError, add_zero] using h

end Errors

section Moments

variable {ι : Type*} {l : Filter ι}

 
theorem tendsto_lintegral_sq_of_wassersteinTwo {νs : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (νs i)] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Tendsto (fun i => wassersteinTwo (νs i) ν) l (𝓝 0))
    (hν : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ∞) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(νs i)) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν)) := by
  have hν' : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hν
  have h1 : Tendsto (fun i => (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(νs i)) ^ (1 / 2 : ℝ)) l
      (𝓝 ((∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun i => (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ) - wassersteinTwo (νs i) ν)
      (h := fun i => (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ) + wassersteinTwo (νs i) ν)
      ?_ ?_ (fun i => ?_) fun i => second_moment_rpow_le (νs i) ν
    · have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds
        (x := (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ)) (f := l)) h (Or.inl hν')
      rwa [tsub_zero] at h2
    · have h2 := (tendsto_const_nhds
        (x := (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν) ^ (1 / 2 : ℝ)) (f := l)).add h
      rwa [add_zero] at h2
    · have h2 := second_moment_rpow_le ν (νs i)
      rw [wassersteinTwo_comm] at h2
      exact tsub_le_iff_right.2 h2
  have h2 := (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp h1
  have h3 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simpa only [Function.comp_def, h3] using h2

end Moments

section Laws

variable {E : Type u} [MeasurableSpace E] {κ : ∀ n, Kernel (Fin n → E) ℝ}
  [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0} {z : ℝ} {ν : Measure ℝ} {l : Filter (Σ n, Fin n → E)}

 
theorem integral_centredErrorLaw
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ w, w ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K) (n : ℕ)
    (x : Fin n → E) : ∫ y, y ∂(centredErrorLaw κ n x) = 0 := by
  have hm : Measurable fun y : ℝ => √n * (y - ∫ w, w ∂(κ n x)) := by fun_prop
  rw [centredErrorLaw, integral_map hm.aemeasurable (by fun_prop)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    (integrable_sq_centred hK n x)).integrable one_le_two
  have hs : √(n : ℝ) ≠ 0 := by positivity
  have h2 : Integrable (fun y : ℝ => y) (κ n x) := by
    refine ((h1.const_mul (√(n : ℝ))⁻¹).add (integrable_const (∫ w, w ∂(κ n x)))).congr
      (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [integral_const_mul, integral_sub h2 (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, mul_zero]



theorem tendsto_centredErrorLaw_of_sine
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ w, w ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K) {C₂ : ℝ}
    (h2 : ∀ n x, ∫ y, (√n * (y - ∫ w, w ∂(κ n x))) ^ 2 ∂(κ n x) ≤ C₂) (hz : 0 < z)
    (hν : IsExitLaw z ν) [IsProbabilityMeasure ν]
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun p : Σ n, Fin n → E =>
      (κ p.1 p.2).real {t | z + δ < |√p.1 * (t - ∫ w, w ∂(κ p.1 p.2))|}) l (𝓝 0))
    (hsin : ∀ k : ℕ, Tendsto (fun p : Σ n, Fin n → E =>
      ∫ t, Real.sin (k * π / (2 * z) * (√p.1 * (t - ∫ w, w ∂(κ p.1 p.2)) + z)) ∂(κ p.1 p.2)) l
        (𝓝 (Real.exp (-((k * π / (2 * z)) ^ 2 / 2)) * Real.sin (k * π / (2 * z) * z)))) :
    Tendsto (fun p : Σ n, Fin n → E => (centredErrorLaw κ p.1 p.2).toProbabilityMeasure) l
      (𝓝 ν.toProbabilityMeasure) := by
  have hm : ∀ n (x : Fin n → E), Measurable fun y : ℝ => √n * (y - ∫ w, w ∂(κ n x)) :=
    fun n x => by fun_prop
  refine tendsto_of_sine_integrals (C₂ := C₂) hz hν.abs_le (fun p => ?_) (fun p => ?_)
    (fun δ hδ => ?_) ?_ fun k => ?_
  · exact (integrable_map_measure (by fun_prop) (hm p.1 p.2).aemeasurable).2
      (integrable_sq_centred hK p.1 p.2)
  · exact (integral_map (hm p.1 p.2).aemeasurable (by fun_prop)).le.trans (h2 p.1 p.2)
  · refine (htail δ hδ).congr fun p => ?_
    have hs : MeasurableSet {t : ℝ | z + δ < |t|} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact (map_measureReal_apply (hm p.1 p.2) hs).symm
  · have h1 : ∫ x, x ∂(ν.toProbabilityMeasure : Measure ℝ) = 0 := hν.integral_id
    rw [h1]
    exact tendsto_const_nhds.congr fun p => (integral_centredErrorLaw hK p.1 p.2).symm
  · have h1 : ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂(ν.toProbabilityMeasure : Measure ℝ) =
        Real.exp (-((k * π / (2 * z)) ^ 2 / 2)) * Real.sin (k * π / (2 * z) * z) :=
      hν.integral_sin k
    rw [h1]
    exact (hsin k).congr fun p => (integral_map (hm p.1 p.2).aemeasurable (by fun_prop)).symm

 
theorem IsExitLaw.lintegral_pow_four_le (hν : IsExitLaw z ν) :
    ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν ≤ ENNReal.ofReal (z ^ 4) := by
  have := hν.isProbabilityMeasure
  have h1 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν ≤ ∫⁻ _, ENNReal.ofReal (z ^ 4) ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [hν.abs_le] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg x) hx 4
    rwa [Even.pow_abs (by decide)] at h2
  rwa [lintegral_const, measure_univ, mul_one] at h1

 
theorem IsExitLaw.integrable_sq (hν : IsExitLaw z ν) : Integrable (fun x => x ^ 2) ν := by
  have := hν.isProbabilityMeasure
  refine Integrable.of_bound (C := z ^ 2) (by fun_prop) ?_
  filter_upwards [hν.abs_le] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hx 2



theorem tendsto_wassersteinTwo_centredErrorLaw [l.IsCountablyGenerated]
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ w, w ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    [IsProbabilityMeasure ν] {C : ℝ≥0} (hν : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν ≤ C)
    (h : Tendsto (fun p : Σ n, Fin n → E => (centredErrorLaw κ p.1 p.2).toProbabilityMeasure) l
      (𝓝 ν.toProbabilityMeasure)) :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo (centredErrorLaw κ p.1 p.2) ν) l (𝓝 0) := by
  have hmem : ∀ p : Σ n, Fin n → E,
      (centredErrorLaw κ p.1 p.2).toProbabilityMeasure ∈ fourthMomentBall (max K C) := by
    intro p
    refine le_trans ?_ ((hK p.1 p.2).trans (ENNReal.coe_le_coe.2 (le_max_left _ _)))
    exact (lintegral_map (by fun_prop) (by fun_prop)).le
  have hνmem : ν.toProbabilityMeasure ∈ fourthMomentBall (max K C) :=
    hν.trans (ENNReal.coe_le_coe.2 (le_max_right _ _))
  refine tendsto_of_seq_tendsto fun s hs => ?_
  exact tendsto_wassersteinTwo (νs := fun n => ⟨_, hmem (s n)⟩) (ν := ⟨_, hνmem⟩)
    (tendsto_subtype_rng.2 (h.comp hs))

end Laws

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ} (hg : Measurable g) {z : ℝ}




noncomputable abbrev urnExitRule (z : ℝ) : HarmonicRule E a :=
  (polyaRule Q₀ ha).exitRule ha.le hg z

variable {ν : Measure ℝ}

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem abs_le_one_of_sq_eq_one (hg1 : ∀ x, g x ^ 2 = 1) (x : E) : |g x| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).1 (hg1 x).le

 
theorem integral_sq_terminalLaw_le_one (Q : HarmonicRule E a) (ha : 0 < a) (hg : Measurable g)
    (hB : ∀ x, |g x| ≤ 1) (n : ℕ) (x : Fin n → E) :
    ∫ y, (√n * (y - ∫ w, w ∂(Q.terminalLaw g n x))) ^ 2 ∂(Q.terminalLaw g n x) ≤ 1 := by
  have hT := Q.terminalBounds ha hg hB n x
  have := Q.markov_opinion n
  have h2 := variance_le_sq_of_abs_le (P := Q.opinion n x) hg hB
  have h3 := hT.loss_nonneg
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h6 : (n : ℝ) / (a + n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h7 : (n : ℝ) / (a + n + 1) * Var[g; Q.opinion n x] ≤ 1 * 1 :=
    mul_le_mul h6 (by simpa using h2) (variance_nonneg _ _) zero_le_one
  rw [hT.variance_identity]
  linarith



theorem tendsto_centredErrorLaw_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 < z)
    (hν : IsExitLaw z ν) [IsProbabilityMeasure ν]
    [hmk : ∀ n, IsMarkovKernel ((urnExitRule Q₀ ha hg z).terminalLaw g n)] :
    Tendsto (fun p : Σ n, Fin n → E =>
        (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) p.1 p.2).toProbabilityMeasure)
      (distinctHistories ((urnExitRule Q₀ ha hg z).predictiveMean g))
      (𝓝 ν.toProbabilityMeasure) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have htail := fun n (x : Fin n → E) => terminalLaw_tail_le (n := n) (x := x) Q₀ ha hg hg1 hz.le
  have hsin := fun (k : ℕ) n (x : Fin n → E) (hn : 0 < n) =>
    abs_integral_sin_terminalLaw_sub_le (n := n) (x := x) Q₀ ha hg hg1 hz.le
      (sin_frequency_eq_zero hz k) hn
  revert hmk
  generalize hQ : (polyaRule Q₀ ha).exitRule ha.le hg z = Q at htail hsin
  rw [urnExitRule, hQ]
  intro hmk
  have hT := Q.terminalBounds ha hg hB
  have h4 := fourth_moment_le_of_terminalBounds hT
  have hmean : ∀ n x, ∫ y, y ∂(Q.terminalLaw g n x) = Q.predictiveMean g n x := fun n x =>
    Q.integral_terminalLaw ha hg hB n x
  have hN := tendsto_length (Q.predictiveMean g)
  have hinj := eventually_injective (Q.predictiveMean g)
  refine tendsto_centredErrorLaw_of_sine h4 (Q.integral_sq_terminalLaw_le_one ha hg hB) hz hν
    (fun δ hδ => ?_) fun k => ?_
  · have h1 : ∀ᶠ p : Σ n, Fin n → E in distinctHistories (Q.predictiveMean g),
        2 * (√(p.1 : ℝ) / (a + p.1)) ≤ δ :=
      ((tendsto_const_mul_sqrt_div ha 2).comp hN).eventually_le_const hδ
    refine squeeze_zero' (Eventually.of_forall fun p => measureReal_nonneg) ?_
      ((tendsto_const_div_add_nat (a := a) a).comp hN)
    filter_upwards [h1, hinj] with p hp hi
    refine le_trans (measureReal_mono fun t ht => ?_) (htail p.1 p.2 hi)
    rw [mem_ofPred_eq, hmean] at ht
    rw [mem_ofPred_eq]
    linarith
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun p => dist_nonneg) ?_
      (tendsto_sineError ha (k * π / (2 * z)) z hN (tendsto_statistic (Q.predictiveMean g)))
    filter_upwards [hinj, hN.eventually_gt_atTop 0] with p hi hp
    rw [Real.dist_eq, hmean]
    exact hsin k p.1 p.2 hp hi



theorem tendsto_wassersteinTwo_urnExitRule (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 < z)
    (hν : IsExitLaw z ν) :
    Tendsto (fun p : Σ n, Fin n → E =>
        wassersteinTwo (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) p.1 p.2) ν)
      (distinctHistories ((urnExitRule Q₀ ha hg z).predictiveMean g)) (𝓝 0) := by
  have := hν.isProbabilityMeasure
  have hmk : ∀ n, IsMarkovKernel ((urnExitRule Q₀ ha hg z).terminalLaw g n) :=
    (urnExitRule Q₀ ha hg z).isMarkovKernel_terminalLaw hg
  exact tendsto_wassersteinTwo_centredErrorLaw (fourth_moment_le_of_terminalBounds
    ((urnExitRule Q₀ ha hg z).terminalBounds ha hg (abs_le_one_of_sq_eq_one hg1)))
    hν.lintegral_pow_four_le (tendsto_centredErrorLaw_urnExitRule Q₀ ha hg hg1 hz hν)

end HarmonicRule

end CovarianceLoss.GaussianInterval
