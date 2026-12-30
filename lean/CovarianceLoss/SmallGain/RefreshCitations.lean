import CovarianceLoss.SmallGain.LaiRobbins
import CovarianceLoss.SmallGain.MajorRevesz
import CovarianceLoss.SpectralCollapse.GainCoupling
import CovarianceLoss.SpectralCollapse.RefreshLimit





















namespace CovarianceLoss.SmallGain

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal

section Scheme

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {f : E → ℝ} {a c σ : ℝ}

 
noncomputable def harmonicScheme (a c x₀ : ℝ) (f : E → ℝ) (i : ℕ) (ω : ℕ → E) : ℝ :=
  recursion (fun i => c / (a + i + 1)) x₀ (fun i => f (ω i)) (i - 1)

 
noncomputable def harmonicGain (E : Type*) (a c : ℝ) (i : ℕ) (_ : ℕ → E) : ℝ := (a + i) / (c * i)

 
noncomputable def harmonicError (P : Measure E) (f : E → ℝ) (i : ℕ) (ω : ℕ → E) : ℝ :=
  ∫ y, f y ∂P - f (ω (i - 1))

variable [IsProbabilityMeasure P]

 
theorem indep_next (i : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → E => ω i) inferInstance) (prefixFiltration E i)
      (Measure.infinitePi fun _ : ℕ => P) := by
  have h1 : HasLaw (fun ω : ℕ → E => ω i) P (Measure.infinitePi fun _ : ℕ => P) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).hasLaw
  have h2 := (indepFun_iff_hasCondDistrib_const_of_hasLaw
    (measurable_samplePrefix i).aemeasurable h1).2 (hasCondDistrib_next P i)
  exact ((IndepFun_iff_Indep _ _ _).1 h2).symm

 
theorem isIidNoise_harmonicError (hf : Measurable f) (h2 : MemLp f 2 P) (hσ : σ ^ 2 = Var[f; P]) :
    IsIidNoise (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) (harmonicError P f) σ := by
  have hg : Measurable fun y => ∫ y, f y ∂P - f y := measurable_const.sub hf
  have hev (i : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω i)
      (Measure.infinitePi fun _ : ℕ => P) P := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hm (i : ℕ) : Measurable (harmonicError P f (i + 1)) := hg.comp (measurable_pi_apply i)
  have hlaw (i : ℕ) : (Measure.infinitePi fun _ : ℕ => P).map (harmonicError P f (i + 1)) =
      P.map fun y => ∫ y, f y ∂P - f y :=
    (Measure.map_map hg (measurable_pi_apply i)).symm.trans
      (congrArg (Measure.map _) (hev i).map_eq)
  have hL : MemLp (fun y => ∫ y, f y ∂P - f y) 2 P := (memLp_const _).sub h2
  refine ⟨fun i => ?_, fun i => ?_, fun i => ⟨(hm i).aemeasurable, (hm 0).aemeasurable, ?_⟩, ?_,
    ?_, ?_⟩
  · exact hg.comp (measurable_snd.comp (measurable_prefix_next i.lt_succ_self))
  · refine indep_of_indep_of_le_left (indep_next i) ?_
    exact (hg.comp (comap_measurable fun ω : ℕ → E => ω i)).comap_le
  · rw [hlaw i, hlaw 0]
  · exact hL.comp_measurePreserving (hev 0)
  · refine ((hev 0).hasLaw.integral_comp (f := fun y => ∫ y, f y ∂P - f y)
      hg.aestronglyMeasurable).trans ?_
    rw [integral_sub (integrable_const _) (h2.integrable one_le_two), integral_const, probReal_univ,
      one_smul, sub_self]
  · refine ((hev 0).hasLaw.integral_comp (f := fun y => (∫ y, f y ∂P - f y) ^ 2)
      (hg.pow_const 2).aestronglyMeasurable).trans ?_
    rw [hσ, variance_eq_integral hf.aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun y => sub_sq_comm _ _)

theorem laiRobbinsScheme_harmonic (ha : 0 ≤ a) (hc : 0 < c) (hf : Measurable f) (h2 : MemLp f 2 P)
    (hσ : σ ^ 2 = Var[f; P]) (x₀ : ℝ) :
    LaiRobbinsScheme (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun x => x - ∫ y, f y ∂P) (1 / c) σ (harmonicScheme a c x₀ f) (harmonicGain E a c)
      (harmonicError P f) where
  noise := isIidNoise_harmonicError hf h2 hσ
  measurable_regression := measurable_id.sub_const _
  start := measurable_const
  gain _ := measurable_const
  gain_pos i ω := by
    rw [harmonicGain]
    push_cast
    positivity
  gain_lim := by
    refine ae_of_all _ fun ω => ?_
    have h1 : Tendsto (fun i : ℕ => a / c * (1 / (i : ℝ)) + 1 / c) atTop (𝓝 (1 / c)) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (a / c)).add_const (1 / c)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have h3 : (0 : ℝ) < i := by exact_mod_cast hi
    rw [harmonicGain]
    field_simp
  step i ω := by
    have h1 : (0 : ℝ) < a + i + 1 := by positivity
    have h3 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    simp only [harmonicScheme, harmonicGain, harmonicError, Nat.add_sub_cancel]
    rw [show i + 2 - 1 = i + 1 from rfl, recursion_succ]
    push_cast
    field_simp
    ring

 
theorem regressionFunction_sub (θ : ℝ) : RegressionFunction (fun x : ℝ => x - θ) θ 1 where
  separated δ hδ _ := ⟨δ ^ 2, by positivity, fun x h1 _ => by
    rw [← pow_two, ← sq_abs (x - θ)]
    exact pow_le_pow_left₀ hδ.le h1 2⟩
  growth := ⟨1, |θ|, fun x => by
    rw [one_mul]
    exact abs_sub x θ⟩
  root := sub_self θ
  slope := (hasDerivAt_id θ).sub_const θ
  slope_pos := one_pos

theorem hasHolderSlope_sub (θ : ℝ) : HasHolderSlope (fun x : ℝ => x - θ) θ 1 1 := by
  simpa only [HasHolderSlope, one_mul, sub_self] using isBigO_zero _ _

omit [MeasurableSpace E] in
 
theorem harmonicGain_sub (hc : 0 < c) {i : ℕ} (hi : 0 < i) (ω : ℕ → E) :
    harmonicGain E a c i ω - 1 / c = a / c * (i : ℝ)⁻¹ := by
  have h3 : (0 : ℝ) < i := by exact_mod_cast hi
  rw [harmonicGain]
  field_simp
  ring

theorem hasGainRate_harmonicGain (hc : 0 < c) {μ : Measure (ℕ → E)} :
    HasGainRate μ (harmonicGain E a c) (1 / c) (1 / 2) := by
  refine ae_of_all _ fun ω => ?_
  have h1 : (fun i : ℕ => harmonicGain E a c i ω - 1 / c) =ᶠ[atTop]
      fun i : ℕ => a / c * (i : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact harmonicGain_sub hc hi ω
  refine h1.trans_isLittleO (IsLittleO.const_mul_left ?_ _)
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with i hi h2
    have h3 : (0 : ℝ) < i := by exact_mod_cast hi
    exact absurd h2 (by positivity)
  · refine ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have h3 : (0 : ℝ) < i := by exact_mod_cast hi
    rw [Function.comp_apply, ← Real.rpow_neg_one, ← Real.rpow_sub h3]
    norm_num

 
theorem tendsto_sqrt_div_log_ratio :
    Tendsto (fun n : ℕ => √((n : ℝ) / Real.log n) / √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
    have h3 := (Real.tendsto_log_nat_add_one_sub_log.div_atTop h1).const_add 1
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0] with n hn
    field_simp
    ring
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h5 := (Real.continuous_sqrt.tendsto _).comp (h4.mul h2)
  rw [mul_one, Real.sqrt_one] at h5
  refine h5.congr fun n => ?_
  rw [Function.comp_apply, ← Real.sqrt_div' _ (div_nonneg (by positivity)
    (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])))]
  congr 1
  rw [div_mul_div_comm, div_div_div_eq, mul_comm (Real.log n)]

 
theorem tendsto_rpow_mul_of_succ {z : ℝ} {y : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ c * y n) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ c * y n) atTop (𝓝 z) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ c) atTop (𝓝 1) := by
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (p := c) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h2
  have h3 := h1.mul h
  rw [one_mul] at h3
  refine h3.congr fun n => ?_
  have h4 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.div_rpow n.cast_nonneg h4.le, ← mul_assoc]
  push_cast
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos h4 c).ne']



theorem tendstoInDistribution_rescale {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    {X : ℕ → Ω → ℝ} (h : TendstoInDistribution (fun (n : ℕ) ω =>
      √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) * X n ω) atTop Z (fun _ => μ) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => √((n : ℝ) / Real.log n) * X n ω) atTop Z
      (fun _ => μ) ν := by
  have h1 := h.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ => p.1 * p.2)
    (Y := fun (n : ℕ) _ => √((n : ℝ) / Real.log n) / √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)))
    (c := 1)
    (by fun_prop) (tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_sqrt_div_log_ratio)) fun n => aemeasurable_const
  simp only [mul_one] at h1
  have h2 : (fun (n : ℕ) ω => √((n : ℝ) / Real.log n) * X n ω) = fun (n : ℕ) ω =>
      √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) * X n ω *
        (√((n : ℝ) / Real.log n) / √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))) := by
    funext n ω
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have h3 : (1 : ℝ) < (n : ℝ) + 1 := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        linarith
      have h4 : √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) ≠ 0 :=
        (Real.sqrt_pos.2 (div_pos (by linarith) (Real.log_pos h3))).ne'
      field_simp
  rw [h2]
  exact h1



theorem harmonic_critical_limit (ha : 0 ≤ a) (hf : Measurable f) (h2 : MemLp f 2 P) (x₀ : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[f; P] / 4).toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => √((n : ℝ) / Real.log n) *
      (recursion (fun i => 1 / 2 / (a + i + 1)) x₀ (fun i => f (ω i)) n - ∫ y, f y ∂P)) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have hσ : √(Var[f; P]) ^ 2 = Var[f; P] := Real.sq_sqrt (variance_nonneg _ _)
  refine tendstoInDistribution_rescale ?_
  refine (laiRobbinsScheme_harmonic ha (one_half_pos (α := ℝ)) hf h2 hσ x₀).theorem4_iii
    (regressionFunction_sub _) (by norm_num) one_pos (hasHolderSlope_sub _) one_half_pos
    (hasGainRate_harmonicGain one_half_pos) ?_
  rw [hσ]
  convert hZ using 3
  norm_num



theorem harmonic_subcritical_limit (ha : 0 ≤ a) (hc0 : 0 < c) (hc : c < 1 / 2) (hf : Measurable f)
    (h2 : MemLp f 2 P) (x₀ : ℝ) :
    ∃ z : (ℕ → E) → ℝ, Measurable z ∧ ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (n : ℝ) ^ c *
        (recursion (fun i => c / (a + i + 1)) x₀ (fun i => f (ω i)) n - ∫ y, f y ∂P)) atTop
        (𝓝 (z ω)) := by
  have hσ : √(Var[f; P]) ^ 2 = Var[f; P] := Real.sq_sqrt (variance_nonneg _ _)
  obtain ⟨z, hz, h3, -⟩ := (laiRobbinsScheme_harmonic ha hc0 hf h2 hσ x₀).theorem4_ii
    (regressionFunction_sub _) (by rw [mul_one, lt_div_iff₀ hc0]; linarith) one_pos
    (hasHolderSlope_sub _) one_half_pos (hasGainRate_harmonicGain hc0)
  refine ⟨z, hz, ?_⟩
  filter_upwards [h3] with ω hω
  have h4 := (tendsto_add_atTop_iff_nat 1).2 hω
  rw [one_div_one_div] at h4
  exact tendsto_rpow_mul_of_succ h4

end Scheme

section Refresh

open PersistentSmoother

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {a c : ℝ}

 
theorem sum_state_refresh (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : 0 < a) (q₀ : openSimplex E) (u : E → ℝ)
    (n : ℕ) (ω : ℕ → E) :
    ∑ x, u x * ((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) x =
      recursion (fun i => c / (a + i + 1)) (∑ x, u x * (q₀ : EuclideanSpace ℝ E) x)
        (fun i => u (ω i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recursion_succ, ← ih, samplePrefix_succ, state_snoc, step_refresh]
    set q := (refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω)
    set t := c / (a + n + 1)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply]
    have h2 : ∑ x, u x * (if x = ω n then (1 : ℝ) else 0) = u (ω n) := by simp
    rw [← h2, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sum_state_refresh_sub (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : 0 < a) (q₀ p : openSimplex E)
    (u : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    ∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) =
      recursion (fun i => c / (a + i + 1)) (∑ x, u x * (q₀ : EuclideanSpace ℝ E) x)
        (fun i => u (ω i)) n - ∫ y, u y ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
  rw [← sum_state_refresh h0 h1 ha, integral_vecLaw, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => mul_sub _ _ _




theorem refresh_critical_limit_of_laiRobbins (h0 : (0 : ℝ) ≤ 1 / 2) (h1 : (1 / 2 : ℝ) ≤ 1)
    (ha : 0 < a) (q₀ p : openSimplex E) (u : E → ℝ) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[u; vecLaw (p : EuclideanSpace ℝ E)] / 4).toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n / Real.log n) *
        ∑ x, u x * (((refresh (E := E) (1 / 2) h0 h1).state ha q₀ n (samplePrefix n ω) :
          EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x))
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) ν := by
  simp only [sum_state_refresh_sub]
  exact harmonic_critical_limit ha.le (measurable_of_countable u) (MemLp.of_discrete) _ hZ




theorem refresh_subcritical_limit_of_laiRobbins (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc0 : 0 < c)
    (hc : c < 1 / 2) (ha : 0 < a) (q₀ p : openSimplex E) {u : E → ℝ} (hu : ∃ x y, u x ≠ u y) :
    ∃ z : (ℕ → E) → ℝ, Measurable z ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
        Tendsto (fun n : ℕ => (n : ℝ) ^ c * ∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n
          (samplePrefix n ω) : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)) atTop
            (𝓝 (z ω))) ∧
      ∀ t, (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
        {ω | z ω = t} = 0 := by
  obtain ⟨z, hz, h2⟩ := harmonic_subcritical_limit (P := vecLaw (p : EuclideanSpace ℝ E)) ha.le hc0
    hc (measurable_of_countable u) MemLp.of_discrete (∑ x, u x * (q₀ : EuclideanSpace ℝ E) x)
  simp only [← sum_state_refresh_sub h0 h1 ha] at h2
  refine ⟨z, hz, h2, fun t => ?_⟩
  obtain ⟨S, h3, h4, -⟩ := refresh_subcritical_limit h0 h1 hc0 hc ha q₀ p hu
  have hD := decayConst_pos ha h1
  have h5 := measure_eq_zero_iff_ae_notMem.1 (h4 (t / decayConst a c))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h2, h3, h5] with ω h6 h7 h8 h9
  refine h8 (?_ : S ω = t / decayConst a c)
  have h10 : z ω = decayConst a c * S ω := by
    refine tendsto_nhds_unique h6 (((tendsto_rpow_mul_decay ha h1).mul h7).congr fun n => ?_)
    have := (decay_pos ha h1 n).ne'
    field_simp
  rw [← (h9 : z ω = t), h10, mul_div_cancel_left₀ _ hD.ne']

end Refresh

section Unshifted

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {c : ℝ}

 
noncomputable def scaledErrorLaw (P : Measure E) (f : E → ℝ) (c : ℝ) : Measure ℝ :=
  P.map fun y => c * (∫ y, f y ∂P - f y)

omit [IsProbabilityMeasure P] in
theorem measurable_scaledError (hf : Measurable f) (c : ℝ) :
    Measurable fun y => c * (∫ y, f y ∂P - f y) := (measurable_const.sub hf).const_mul c

theorem isProbabilityMeasure_scaledErrorLaw (hf : Measurable f) (c : ℝ) :
    IsProbabilityMeasure (scaledErrorLaw P f c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaledError hf c).aemeasurable).2 inferInstance

theorem memLp_scaledErrorLaw (hf : Measurable f) (h2 : MemLp f 2 P) (c : ℝ) :
    MemLp (fun t : ℝ => t) 2 (scaledErrorLaw P f c) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_scaledError hf c).aemeasurable).2 (((memLp_const _).sub h2).const_mul c)

theorem variance_scaledErrorLaw (hf : Measurable f) (c : ℝ) :
    Var[fun t : ℝ => t; scaledErrorLaw P f c] = c ^ 2 * Var[f; P] := by
  rw [scaledErrorLaw, variance_map (X := fun t : ℝ => t) measurable_id.aemeasurable
    (measurable_scaledError hf c).aemeasurable]
  exact (variance_const_mul c (fun y => ∫ y, f y ∂P - f y) P).trans
    (by rw [variance_const_sub hf.aestronglyMeasurable])

theorem integral_scaledErrorLaw (hf : Measurable f) (h2 : MemLp f 2 P) (c : ℝ) :
    ∫ t, t ∂(scaledErrorLaw P f c) = 0 := by
  rw [scaledErrorLaw, integral_map (f := fun t : ℝ => t)
    (measurable_scaledError hf c).aemeasurable measurable_id.aestronglyMeasurable,
    integral_const_mul,
    integral_sub (integrable_const _) (h2.integrable one_le_two), integral_const, probReal_univ,
    one_smul, sub_self, mul_zero]

 
theorem majorReveszModel_linear (hc : 0 < c) (hf : Measurable f) (h2 : MemLp f 2 P) :
    MajorReveszModel (Kernel.const ℝ (scaledErrorLaw P f c)) (fun x => c * x)
      (c * √(Var[f; P])) where
  measurable := measurable_id.const_mul c
  centred _ := integral_scaledErrorLaw hf h2 c
  growth := ⟨0, |c|, fun x => by rw [zero_add, abs_mul]⟩
  secondMoment _ := by
    have := isProbabilityMeasure_scaledErrorLaw (P := P) hf c
    rw [Kernel.const_apply, mul_pow, Real.sq_sqrt (variance_nonneg _ _),
      ← variance_scaledErrorLaw hf c, variance_of_integral_eq_zero (X := fun t : ℝ => t)
        measurable_id.aemeasurable (integral_scaledErrorLaw hf h2 c)]
    exact (ofReal_integral_eq_lintegral_ofReal (memLp_scaledErrorLaw hf h2 c).integrable_sq
      (ae_of_all _ fun t => sq_nonneg t)).symm.le
  neg x hx := mul_neg_of_pos_of_neg hc hx
  pos x hx := mul_pos hc hx
  separated δ₁ _ h1 _ := ⟨c * δ₁, mul_pos hc h1, fun x h3 _ => by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left h3 hc.le⟩
  differentiable := Eventually.of_forall fun x => (differentiableAt_id).const_mul c
  twice := by
    have h3 : deriv (fun x : ℝ => c * x) = fun _ => c := by
      funext x
      simp
    rw [h3]
    exact differentiableAt_const c

theorem deriv_linear (c : ℝ) : deriv (fun x : ℝ => c * x) 0 = c := by simp

omit [IsProbabilityMeasure P] in
 
theorem measurable_unshifted_prefix (hf : Measurable f) (z₀ : ℝ) (n : ℕ) :
    Measurable[prefixFiltration E n] (unshifted c z₀ f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((ih.mono ((prefixFiltration E).mono n.le_succ) le_rfl).const_mul _).add
      ((hf.comp (measurable_snd.comp (measurable_prefix_next n.lt_succ_self))).const_mul _)



theorem majorReveszScheme_unshifted (hf : Measurable f) (z₀ : ℝ) :
    MajorReveszScheme (Measure.infinitePi fun _ : ℕ => P)
      (Kernel.const ℝ (scaledErrorLaw P f c)) (fun x => c * x)
      (fun i ω => unshifted c z₀ f (i - 1) ω - ∫ y, f y ∂P)
      (fun i ω => c * harmonicError P f i ω) where
  measurable n := (measurable_unshifted c z₀ hf n).sub_const _
  law n := by
    have h3 : HasLaw (fun ω => c * harmonicError P f (n + 1) ω) (scaledErrorLaw P f c)
        (Measure.infinitePi fun _ : ℕ => P) := by
      have h4 := (measurePreserving_eval_infinitePi (fun _ : ℕ => P) n).hasLaw
      exact ⟨((measurable_scaledError hf c).comp (measurable_pi_apply n)).aemeasurable,
        (Measure.map_map (measurable_scaledError hf c) (measurable_pi_apply n)).symm.trans
          (congrArg (Measure.map _) h4.map_eq)⟩
    have h5 : Measurable[prefixFiltration E n] fun (ω : ℕ → E) (i : Fin (n + 1)) =>
        unshifted c z₀ f i ω - ∫ y, f y ∂P := @Measurable.of_eval _ _ _ (_) _ _ fun i =>
      ((measurable_unshifted_prefix hf z₀ i).mono
        ((prefixFiltration E).mono (Nat.lt_succ_iff.1 i.2)) le_rfl).sub_const _
    refine (indepFun_iff_hasCondDistrib_const_of_hasLaw
      (h5.mono ((prefixFiltration E).le n) le_rfl).aemeasurable h3).1 ?_
    refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_next n).symm ?_) h5.comap_le)
    exact ((measurable_scaledError hf c).comp
      (comap_measurable fun ω : ℕ → E => ω n)).comap_le
  step n := ae_of_all _ fun ω => by
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [harmonicError, Nat.add_sub_cancel, unshifted]
    rw [show n + 2 - 1 = n + 1 from rfl, recursion_succ]
    field_simp
    ring

 
theorem tendsto_setLIntegral_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∫⁻ t, ENNReal.ofReal (t ^ 2) ∂ν ≠ ∞) :
    Tendsto (fun A : ℝ => ∫⁻ t in {t | A ≤ |t|}, ENNReal.ofReal (t ^ 2) ∂ν) atTop (𝓝 0) := by
  refine tendsto_setLIntegral_zero h ?_
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := fun A : ℝ => {t : ℝ | A ≤ |t|})
    (fun A => (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet)
    (fun A A' h2 t h3 => le_trans h2 h3) ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ A : ℝ, {t : ℝ | A ≤ |t|} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ht => ?_
    have h3 : |t| + 1 ≤ |t| := Set.mem_iInter.1 ht (|t| + 1)
    linarith
  rwa [h2, measure_empty] at h1



theorem unshifted_critical_limit_of_majorRevesz (hf : Measurable f) (h2 : MemLp f 2 P) (z₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[f; P] / 4).toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => √((n : ℝ) / Real.log n) *
      (unshifted (1 / 2) z₀ f n ω - ∫ y, f y ∂P)) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have := isProbabilityMeasure_scaledErrorLaw (P := P) hf (1 / 2)
  have hc : (0 : ℝ) < 1 / 2 := one_half_pos
  have hσ : (1 / 2 * √(Var[f; P])) ^ 2 = Var[f; P] / 4 := by
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)]
    ring
  refine tendstoInDistribution_rescale ?_
  refine MajorReveszScheme.theorem1 (majorReveszModel_linear hc hf h2)
    (majorReveszScheme_unshifted hf z₀) (deriv_linear _) (σ := 1 / 2 * √(Var[f; P])) ?_ ?_
    (by rwa [hσ])
  · simp only [Kernel.const_apply, variance_scaledErrorLaw hf, mul_pow,
      Real.sq_sqrt (variance_nonneg f P)]
    exact tendsto_const_nhds
  · simp only [Kernel.const_apply, limsup_const]
    exact tendsto_setLIntegral_sq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((majorReveszModel_linear hc hf h2).secondMoment 0))



theorem unshifted_subcritical_limit_of_majorRevesz (hc0 : 0 < c) (hc : c < 1 / 2)
    (hf : Measurable f) (h2 : MemLp f 2 P) (z₀ : ℝ) :
    ∃ z : (ℕ → E) → ℝ, Measurable z ∧ ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (n : ℝ) ^ c * (unshifted c z₀ f n ω - ∫ y, f y ∂P)) atTop
        (𝓝 (z ω)) := by
  have := isProbabilityMeasure_scaledErrorLaw (P := P) hf c
  obtain ⟨z, hz, h3⟩ := MajorReveszScheme.theorem2 (majorReveszModel_linear hc0 hf h2)
    (majorReveszScheme_unshifted hf z₀) (by rwa [deriv_linear]) (by rwa [deriv_linear])
  refine ⟨z, hz, ?_⟩
  filter_upwards [h3] with ω hω
  have h4 := (tendsto_add_atTop_iff_nat 1).2 hω
  rw [deriv_linear] at h4
  exact tendsto_rpow_mul_of_succ h4

end Unshifted

end CovarianceLoss.SmallGain
