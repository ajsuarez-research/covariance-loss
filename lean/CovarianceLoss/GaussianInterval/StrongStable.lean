import CovarianceLoss.GaussianInterval.BlockMaximal
import CovarianceLoss.GaussianInterval.NestedRowLimit
import CovarianceLoss.GeneralGains.StableVector















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open CovarianceLoss.GeneralGains (VectorStableLimit)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Definitions

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]



def StronglyStableLimit (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (Y : ℕ → Ω → S)
    (κ : Kernel Ω S) : Prop :=
  ∀ φ : S →ᵇ ℝ, TendstoInMeasure μ (fun n => μ[fun ω => φ (Y n ω) | 𝒢 n]) atTop
    fun ω => ∫ z, φ z ∂κ ω

end Definitions

section Conditional

variable [IsProbabilityMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω} {X R : ℕ → Ω → ℝ}
  {K : Ω → ProbabilityMeasure ℝ}

omit [IsProbabilityMeasure μ] in


theorem ConvergesConditionally.tendsto_condExp_comp [IsFiniteMeasure μ]
    (h : ConvergesConditionally μ 𝒢 X K) (h𝒢 : ∀ n, 𝒢 n ≤ m₀) (hX : ∀ n, AEMeasurable (X n) μ)
    (φ : ℝ →ᵇ ℝ) : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω' => φ (X n ω') | 𝒢 n]) ω) atTop
      (𝓝 (∫ z, φ z ∂(K ω : Measure ℝ))) := by
  choose κ hκ using fun n => exists_isCondLaw (h𝒢 n) (hX n)
  have h1 (n : ℕ) := (hκ n).condExp_comp (h𝒢 n) (hX n) (f := φ) φ.continuous.stronglyMeasurable
    (Integrable.of_bound (φ.continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable
      ‖φ‖ (ae_of_all _ fun ω => φ.norm_coe_le_norm _))
  filter_upwards [h κ hκ, ae_all_iff.2 h1] with ω h2 h3
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2) φ).congr fun n => (h3 n).symm

omit [IsProbabilityMeasure μ] in
 
theorem ConvergesConditionally.stronglyStableLimit_normal [IsFiniteMeasure μ] {V : Ω → ℝ}
    (hV : Measurable V) (h : ConvergesConditionally μ 𝒢 X (randomNormal 0 V))
    (h𝒢 : ∀ n, 𝒢 n ≤ m₀) (hX : ∀ n, AEMeasurable (X n) μ) :
    StronglyStableLimit μ 𝒢 X (normalKernel hV) := fun φ =>
  tendstoInMeasure_of_tendsto_ae (fun _ => integrable_condExp.aestronglyMeasurable)
    (h.tendsto_condExp_comp h𝒢 hX φ)



theorem ConvergesConditionally.add_negligible {𝒰 : MeasurableSpace Ω}
    (h : ConvergesConditionally μ 𝒢 X K) (h𝒢 : ∀ n, 𝒢 n ≤ m₀) (hF : AsymptoticField μ 𝒢 𝒰)
    (h𝒰 : 𝒰 ≤ m₀) (hK : Measurable[m₀] K) (hX : ∀ n, AEMeasurable[m₀] (X n) μ)
    (hR : ∀ n, AEMeasurable[m₀] (R n) μ)
    (hR0 : ∀ᵐ ω ∂μ, Tendsto (fun n => R n ω) atTop (𝓝 0)) :
    ConvergesConditionally μ 𝒢 (fun n ω => X n ω + R n ω) K := by
  have hE (t : ℝ) : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hEm (t : ℝ) {V : Ω → ℝ} (hV : AEMeasurable[m₀] V μ) : AEStronglyMeasurable[m₀]
      (fun ω => Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I)) μ :=
    ((hE t).measurable.comp_aemeasurable hV).aestronglyMeasurable
  have hEi (t : ℝ) {V : Ω → ℝ} (hV : AEMeasurable[m₀] V μ) :
      Integrable (fun ω => Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (hEm t hV) 1 (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  refine (convergesConditionally_iff_condExp_exp h𝒢 (fun n => (hX n).add (hR n)) hK).2 fun t => ?_
  have h1 := (convergesConditionally_iff_condExp_exp h𝒢 hX hK).1 h t
  have h2 := hF.tendsto_condExp_zero_on h𝒰 (Y := fun n =>
    (fun ω => Complex.exp (((t * (X n ω + R n ω) : ℝ) : ℂ) * Complex.I)) -
      fun ω => Complex.exp (((t * X n ω : ℝ) : ℂ) * Complex.I)) (integrable_const (2 : ℝ))
    (fun n => (hEm t ((hX n).add (hR n))).sub (hEm t (hX n))) (ae_of_all _ fun ω n => by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      norm_num) (A := Set.univ) MeasurableSet.univ (by
      filter_upwards [hR0] with ω hω _
      have h3 : Tendsto (fun n => ‖Complex.exp (((t * R n ω : ℝ) : ℂ) * Complex.I) - 1‖) atTop
          (𝓝 0) := by
        have h4 := (((hE t).tendsto 0).comp hω).sub_const 1
        rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self] at h4
        simpa using h4.norm
      refine squeeze_zero_norm (fun n => le_of_eq ?_) h3
      have h5 : ((t * (X n ω + R n ω) : ℝ) : ℂ) * Complex.I =
          ((t * X n ω : ℝ) : ℂ) * Complex.I + ((t * R n ω : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [Pi.sub_apply, h5, Complex.exp_add, ← mul_sub_one, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have h3 : ∀ᵐ ω ∂μ, ∀ n, (μ[(fun ω => Complex.exp (((t * (X n ω + R n ω) : ℝ) : ℂ) * Complex.I)) -
      (fun ω => Complex.exp (((t * X n ω : ℝ) : ℂ) * Complex.I)) | 𝒢 n]) ω =
      (μ[fun ω => Complex.exp (((t * (X n ω + R n ω) : ℝ) : ℂ) * Complex.I) | 𝒢 n]) ω -
        (μ[fun ω => Complex.exp (((t * X n ω : ℝ) : ℂ) * Complex.I) | 𝒢 n]) ω :=
    ae_all_iff.2 fun n => condExp_sub (hEi t ((hX n).add (hR n))) (hEi t (hX n)) (𝒢 n)
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  have h4 := (h2 (Set.mem_univ ω)).add h1
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  rw [h3 n]
  exact sub_add_cancel _ _



theorem stronglyStableLimit_of_subseq (h𝒢 : ∀ n, 𝒢 n ≤ m₀) {κ : Kernel Ω ℝ} [IsMarkovKernel κ]
    (hX : ∀ n, AEMeasurable (X n) μ) (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ks : ℕ → ℕ,
      StrictMono ks ∧ ConvergesConditionally μ (fun i => 𝒢 (ns (ks i))) (fun i => X (ns (ks i)))
        fun ω => ⟨κ ω, inferInstance⟩) : StronglyStableLimit μ 𝒢 X κ := by
  intro φ
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n =>
    integrable_condExp.aestronglyMeasurable).2 fun ns hns => ?_
  obtain ⟨ks, hks, h1⟩ := h ns hns
  exact ⟨ks, hks, h1.tendsto_condExp_comp (fun i => h𝒢 _) (fun i => hX _) φ⟩

end Conditional

 
theorem condExp_re_add_im {𝒰 : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : μ[fun ω => (f ω : ℂ) + (g ω : ℂ) * Complex.I | 𝒰] =ᵐ[μ]
      fun ω => (((μ[f | 𝒰]) ω : ℝ) : ℂ) + (((μ[g | 𝒰]) ω : ℝ) : ℂ) * Complex.I := by
  let T : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp Complex.ofRealCLM
  have h1 := Complex.ofRealCLM.comp_condExp_comm (m := 𝒰) hf
  have h2 := T.comp_condExp_comm (m := 𝒰) hg
  have h3 := condExp_add (m := 𝒰) (Complex.ofRealCLM.integrable_comp hf) (T.integrable_comp hg)
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  refine h3.trans ?_
  rw [Pi.add_apply]
  exact congrArg₂ (· + ·) h1.symm h2.symm

section Strong

variable [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ} {κ : Kernel Ω ℝ}



theorem StronglyStableLimit.vectorStableLimit {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {Y : ℕ → Ω → S} {κ : Kernel Ω S}
    (h : StronglyStableLimit μ (fun n => 𝒢 n) Y κ) (hY : ∀ n, Measurable[⨆ n, 𝒢 n] (Y n)) :
    VectorStableLimit μ Y κ := by
  intro Z hZ D hD φ
  have hZi : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable D (ae_of_all _ hD)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ks, hks, h1⟩ := ((h φ).comp hns).exists_seq_tendsto_ae
  exact ⟨ks, tendsto_integral_smul_of_condExp (𝒢 := 𝒢) (hns.comp hks.tendsto_atTop)
    (Y := fun i ω => φ (Y (ns (ks i)) ω)) (C := ‖φ‖)
    (fun i => (φ.continuous.measurable.comp (hY _)).stronglyMeasurable)
    (fun i ω => φ.norm_coe_le_norm _) h1 hZi⟩

theorem StronglyStableLimit.stableLimit (h : StronglyStableLimit μ (fun n => 𝒢 n) Y κ)
    (hY : ∀ n, StronglyMeasurable[⨆ n, 𝒢 n] (Y n)) : StableLimit μ Y κ :=
  h.vectorStableLimit fun n => (hY n).measurable

 
theorem StronglyStableLimit.exists_seq_condExp_exp [IsMarkovKernel κ]
    (h : StronglyStableLimit μ (fun n => 𝒢 n) Y κ) (hY : ∀ n, AEMeasurable (Y n) μ) (t : ℝ)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) : ∃ ks : ℕ → ℕ, StrictMono ks ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => (μ[fun ω' =>
        Complex.exp (((t * Y (ns (ks i)) ω' : ℝ) : ℂ) * Complex.I) | 𝒢 (ns (ks i))]) ω) atTop
          (𝓝 (charFun (κ ω) t)) := by
  let φc : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (t * x))
    (by fun_prop) 1 fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  let φs : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.sin (t * x))
    (by fun_prop) 1 fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  obtain ⟨as, has, h1⟩ := ((h φc).comp hns).exists_seq_tendsto_ae
  obtain ⟨bs, hbs, h2⟩ := ((h φs).comp (hns.comp has.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun i => as (bs i), has.comp hbs, ?_⟩
  have hexp (x : ℝ) : Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) = (φc x : ℂ) + (φs x : ℂ) *
      Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rfl
  have hφm (φ : ℝ →ᵇ ℝ) (n : ℕ) : Integrable (fun ω => φ (Y n ω)) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp_aemeasurable (hY n)).aestronglyMeasurable
      ‖φ‖ (ae_of_all _ fun ω => φ.norm_coe_le_norm _)
  have hsplit (n : ℕ) : μ[fun ω' => Complex.exp (((t * Y n ω' : ℝ) : ℂ) * Complex.I) | 𝒢 n] =ᵐ[μ]
      fun ω => (((μ[fun ω' => φc (Y n ω') | 𝒢 n]) ω : ℝ) : ℂ) +
        (((μ[fun ω' => φs (Y n ω') | 𝒢 n]) ω : ℝ) : ℂ) * Complex.I := by
    have h3 := condExp_re_add_im (𝒰 := 𝒢 n) (hφm φc n) (hφm φs n)
    simp only [← hexp] at h3
    exact h3
  have hlim (ω : Ω) : charFun (κ ω) t =
      ((∫ z, φc z ∂κ ω : ℝ) : ℂ) + ((∫ z, φs z ∂κ ω : ℝ) : ℂ) * Complex.I := by
    have hi (φ : ℝ →ᵇ ℝ) : Integrable (fun z => (φ z : ℂ)) (κ ω) := (φ.integrable _).ofReal
    rw [charFun_apply_real, ← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_mul_const, ← integral_add (hi φc) ((hi φs).mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [← hexp, Complex.ofReal_mul]
  filter_upwards [h1, h2, ae_all_iff.2 hsplit] with ω h1 h2 h3
  rw [hlim ω]
  refine ((((Complex.continuous_ofReal.tendsto _).comp (h1.comp hbs.tendsto_atTop))).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)).congr fun i => ?_
  rw [h3]
  rfl

end Strong

section Tail

variable [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀} {L : ℕ → Ω → ℝ} {L' : Ω → ℝ}




theorem convergesConditionally_martingale_tail_along {U W : Ω → ℝ} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {b : ℕ → ℝ} (hL : Martingale L 𝒢 μ) (hL' : Integrable L' μ)
    (hlim : Tendsto (fun n => eLpNorm (L n - L') 1 μ) atTop (𝓝 0)) (hW : Integrable W μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ i j, |b i * (L (m i + j) ω - L (m i + j + 1) ω)| ≤ W ω)
    (hsmall : ∀ᵐ ω ∂μ, Tendsto (fun i => ⨆ j, |b i * (L (m i + j) ω - L (m i + j + 1) ω)|)
      atTop (𝓝 0)) (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hsq : ∀ᵐ ω ∂μ, Tendsto (fun i =>
      ∑' j, ENNReal.ofReal ((b i * (L (m i + j) ω - L (m i + j + 1) ω)) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (U ω)))) :
    ConvergesConditionally μ (fun i => 𝒢 (m i)) (fun i ω => b i * (L (m i) ω - L' ω))
      (randomNormal 0 U) := by
  have hLm (n : ℕ) : Measurable[⨆ n, 𝒢 n] (L n) :=
    ((hL.stronglyAdapted n).mono (le_iSup (fun n => 𝒢 n) n)).measurable
  obtain ⟨U', hU'm, hUU'⟩ := exists_measurable_version (𝒰 := ⨆ n, 𝒢 n) (μ := μ) (fun i =>
    measurable_tsum_ofReal_sq fun j =>
      ((hLm (m i + j)).sub (hLm (m i + j + 1))).const_mul (b i)) hU0 hsq
  refine ConvergesConditionally.congr_limit ?_
    (randomNormal_congr (EventuallyEq.refl _ (0 : Ω → ℝ)) hUU'.symm)
  refine ArrayConditions.convergesConditionally (F := fun i => laterFiltration 𝒢 (m i))
    (k := fun _ => 0) (ψ := fun i j ω => b i * (L (m i + j) ω - L (m i + j + 1) ω)) (W := W)
    (𝒰 := ⨆ n, 𝒢 n)
    { field_le := iSup_le 𝒢.le
      asymptotic := fun Y hY => (asymptoticField_iSup 𝒢 Y hY).mono fun ω hω => hω.comp hm
      adapted := fun i j => (((hL.stronglyAdapted (m i + j)).mono (𝒢.mono (Nat.le_succ _))).sub
        (hL.stronglyAdapted (m i + j + 1))).const_mul (b i)
      integrable := fun i j =>
        ((hL.integrable (m i + j)).sub (hL.integrable (m i + j + 1))).const_mul (b i)
      centred := fun i j => ?_
      sum_meas := fun i => (((hL.integrable (m i)).sub hL').const_mul (b i)).aestronglyMeasurable
      sum_limit := fun i => ?_
      dominating := hW
      dominated := hdom
      small := hsmall
      small_start := ae_of_all _ fun ω => by simp
      squares := ?_
      limit_field := hU'm
      limit_nonneg := ?_ }
  · have h1 := condExp_sub (hL.integrable (m i + j)) (hL.integrable (m i + j + 1)) (𝒢 (m i + j))
    have h2 := condExp_smul (μ := μ) (b i) (L (m i + j) - L (m i + j + 1)) (𝒢 (m i + j))
    filter_upwards [h1, h2, hL.condExp_ae_eq (le_refl (m i + j)),
      hL.condExp_ae_eq (Nat.le_succ (m i + j))] with ω h3 h4 h5 h6
    refine h4.trans ?_
    rw [Pi.smul_apply, h3, Pi.sub_apply, h5, h6, sub_self, smul_zero, Pi.zero_apply]
  · refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h1 (h : ℕ) : (fun ω => ∑ j ∈ range h, b i * (L (m i + j) ω - L (m i + j + 1) ω)) -
        (fun ω => b i * (L (m i) ω - L' ω)) = (-b i) • (L (m i + h) - L') := by
      funext ω
      have h2 := sum_range_sub' (fun j => L (m i + j) ω) h
      rw [Pi.sub_apply, ← mul_sum, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      simp only [← add_assoc, add_zero] at h2
      rw [h2]
      ring
    simp only [h1, eLpNorm_const_smul]
    have h2 : Tendsto (fun h => eLpNorm (L (m i + h) - L') 1 μ) atTop (𝓝 0) :=
      hlim.comp (tendsto_add_atTop_nat (m i) |>.congr fun h => add_comm h (m i))
    have h3 := ENNReal.Tendsto.const_mul (a := ‖-b i‖ₑ) h2 (Or.inr (by simp))
    rwa [mul_zero] at h3
  · filter_upwards [hsq, hUU'] with ω h1 h2
    rwa [← h2]
  · filter_upwards [hU0, hUU'] with ω h1 h2
    rwa [← h2]





theorem stronglyStableLimit_martingale_tail {b : ℕ → ℝ} (hL : Martingale L 𝒢 μ)
    (hL' : Integrable L' μ) (hlim : Tendsto (fun n => eLpNorm (L n - L') 1 μ) atTop (𝓝 0))
    {V : Ω → ℝ} (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω) {R : ℕ → Ω → ℝ}
    (hR : ∀ n, AEMeasurable (R n) μ) (hR0 : TendstoInMeasure μ R atTop fun _ => 0)
    (hmax : Tendsto (fun n => ∫⁻ ω, ⨆ j, ENNReal.ofReal
      |b n * (L (n + j) ω - L (n + j + 1) ω)| ∂μ) atTop (𝓝 0))
    (hsq : TendstoInMeasure μ (fun n ω => ∑' j, ENNReal.ofReal
      ((b n * (L (n + j) ω - L (n + j + 1) ω)) ^ 2)) atTop fun ω => ENNReal.ofReal (V ω)) :
    StronglyStableLimit μ (fun n => 𝒢 n) (fun n ω => b n * (L n ω - L' ω) + R n ω)
      (normalKernel hV) := by
  have hLm (n : ℕ) : Measurable (L n) := ((hL.stronglyAdapted n).mono (𝒢.le n)).measurable
  have hD (n : ℕ) : AEMeasurable (fun ω => b n * (L n ω - L' ω)) μ :=
    ((hLm n).aemeasurable.sub hL'.aemeasurable).const_mul _
  refine stronglyStableLimit_of_subseq 𝒢.le (fun n => (hD n).add (hR n)) fun ns hns => ?_
  obtain ⟨as, has, h1⟩ := exists_seq_tendsto_ae_edist (hsq.comp hns.tendsto_atTop)
  have hq₁ := hns.tendsto_atTop.comp has.tendsto_atTop
  obtain ⟨bs, hbs, h2⟩ := (hR0.comp hq₁).exists_seq_tendsto_ae
  have hq₂ := hq₁.comp hbs.tendsto_atTop
  obtain ⟨cs, hcs, h3⟩ := exists_fast_subseq (hmax.comp hq₂)
  refine ⟨fun i => as (bs (cs i)), has.comp (hbs.comp hcs), ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun i => ns (as (bs (cs i))) := ⟨_, rfl⟩
  have hpt : Tendsto p atTop atTop := by
    rw [hp]
    exact hq₂.comp hcs.tendsto_atTop
  obtain ⟨W, hW, hWb, hW0, -⟩ := exists_row_bound (μ := μ)
    (ψ := fun i j ω => b (p i) * (L (p i + j) ω - L (p i + j + 1) ω))
    (fun i j => ((hLm _).sub (hLm _)).const_mul _) (by rw [hp]; exact h3)
  have h4 := convergesConditionally_martingale_tail_along (b := fun i => b (p i)) hpt hL hL' hlim hW
    hWb hW0 (ae_of_all _ hV0) (by
      filter_upwards [h1] with ω hω
      rw [hp]
      exact hω.comp (hbs.tendsto_atTop.comp hcs.tendsto_atTop))
  have h5 := h4.add_negligible (𝒰 := ⨆ n, 𝒢 n) (fun i => 𝒢.le _)
    (fun Y hY => (asymptoticField_iSup 𝒢 Y hY).mono fun ω hω => hω.comp hpt) (iSup_le 𝒢.le)
    (measurable_randomNormal measurable_zero hV) (fun i => hD (p i)) (fun i => hR (p i)) (by
      filter_upwards [h2] with ω hω
      rw [hp]
      exact hω.comp hcs.tendsto_atTop)
  rw [hp] at h5
  exact h5

end Tail

end CovarianceLoss.GaussianInterval
