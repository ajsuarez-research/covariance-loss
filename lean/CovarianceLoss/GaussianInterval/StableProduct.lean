import CovarianceLoss.GaussianInterval.ProductLimits
import CovarianceLoss.GaussianInterval.QuasiMartingale
import CovarianceLoss.GaussianInterval.StrongStable














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open CovarianceLoss.GeneralGains (VectorStableLimit)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Determining

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]

 
theorem integral_comp_boundedContinuous {ρ : Measure Ω} [IsFiniteMeasure ρ] {κ : Kernel Ω S}
    [IsMarkovKernel κ] (φ : S →ᵇ ℝ) : ∫ z, φ z ∂(κ ∘ₘ ρ) = ∫ ω, ∫ z, φ z ∂κ ω ∂ρ := by
  have h := HilbertCoupling.setIntegral_feature_mean (M := κ) (μ := ρ) (Φ := φ)
    (φ.integrable _) Set.univ
  rw [Measure.restrict_univ] at h
  exact h.symm

 
theorem vectorStableLimit_of_determining [IsProbabilityMeasure μ] {F : Set (S →ᵇ ℝ)}
    (hF : ∀ (Q : ℕ → ProbabilityMeasure S) (Q' : ProbabilityMeasure S),
      (∀ φ ∈ F, Tendsto (fun n => ∫ z, φ z ∂(Q n : Measure S)) atTop
        (𝓝 (∫ z, φ z ∂(Q' : Measure S)))) → Tendsto Q atTop (𝓝 Q'))
    {Y : ℕ → Ω → S} (hY : ∀ n, Measurable (Y n)) {κ : Kernel Ω S} [IsMarkovKernel κ]
    (h : ∀ Z : Ω → ℝ, Measurable Z → ∀ D : ℝ, (∀ ω, |Z ω| ≤ D) → ∀ φ ∈ F,
      Tendsto (fun n => ∫ ω, Z ω * φ (Y n ω) ∂μ) atTop (𝓝 (∫ ω, Z ω * ∫ z, φ z ∂κ ω ∂μ))) :
    VectorStableLimit μ Y κ := by
  have hκm (φ : S →ᵇ ℝ) : Measurable fun ω => ∫ z, φ z ∂κ ω :=
    (φ.continuous.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hκb (φ : S →ᵇ ℝ) (ω : Ω) : |∫ z, φ z ∂κ ω| ≤ ‖φ‖ :=
    abs_integral_le_of_abs_le fun z => φ.norm_coe_le_norm z
  have hmul {Z W : Ω → ℝ} (hZ : Measurable Z) {D : ℝ} (hD : ∀ ω, |Z ω| ≤ D) (hW : Measurable W)
      {L : ℝ} (hL : ∀ ω, |W ω| ≤ L) : Integrable (fun ω => Z ω * W ω) μ := by
    refine Integrable.of_bound (hZ.mul hW).aestronglyMeasurable (D * L) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hD ω) (hL ω) (abs_nonneg _) ((abs_nonneg _).trans (hD ω))
  have key : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → ∀ D : ℝ, (∀ ω, |Z ω| ≤ D) →
      ∀ φ : S →ᵇ ℝ, Tendsto (fun n => ∫ ω, Z ω * φ (Y n ω) ∂μ) atTop
        (𝓝 (∫ ω, Z ω * ∫ z, φ z ∂κ ω ∂μ)) := by
    intro Z hZ hZ0 D hD φ
    have hZi : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable D (ae_of_all _ hD)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ ω, Z ω ∂μ := ⟨_, rfl⟩
    rcases (integral_nonneg hZ0).eq_or_lt with h0 | h0
    · have h1 := (integral_eq_zero_iff_of_nonneg hZ0 hZi).1 h0.symm
      have h2 (W : Ω → ℝ) : ∫ ω, Z ω * W ω ∂μ = 0 := by
        rw [← integral_zero Ω ℝ (μ := μ)]
        refine integral_congr_ae ?_
        filter_upwards [h1] with ω hω
        rw [hω, Pi.zero_apply, zero_mul]
      simp only [h2]
      exact tendsto_const_nhds
    · rw [← hc] at h0
      obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure Ω, ρ = μ.withDensity fun ω => ENNReal.ofReal (Z ω / c) :=
        ⟨_, rfl⟩
      have hZc : Measurable fun ω => ENNReal.ofReal (Z ω / c) := (hZ.div_const c).ennreal_ofReal
      have hρp : IsProbabilityMeasure ρ := by
        refine ⟨?_⟩
        rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (hZi.div_const c)
            (ae_of_all _ fun ω => div_nonneg (hZ0 ω) h0.le), integral_div, ← hc, div_self h0.ne',
          ENNReal.ofReal_one]
      have hint (W : Ω → ℝ) : ∫ ω, W ω ∂ρ = c⁻¹ * ∫ ω, Z ω * W ω ∂μ := by
        rw [hρ, integral_withDensity_eq_integral_toReal_smul hZc
          (ae_of_all _ fun ω => ENNReal.ofReal_lt_top), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        beta_reduce
        rw [ENNReal.toReal_ofReal (div_nonneg (hZ0 ω) h0.le), smul_eq_mul]
        ring
      let Q : ℕ → ProbabilityMeasure S := fun n => ⟨ρ.map (Y n), inferInstance⟩
      let Q' : ProbabilityMeasure S := ⟨κ ∘ₘ ρ, inferInstance⟩
      have h1 (n : ℕ) (ψ : S →ᵇ ℝ) : ∫ z, ψ z ∂(Q n : Measure S) =
          c⁻¹ * ∫ ω, Z ω * ψ (Y n ω) ∂μ := by
        change ∫ z, ψ z ∂(ρ.map (Y n)) = _
        rw [integral_map (hY n).aemeasurable
          ψ.continuous.measurable.stronglyMeasurable.aestronglyMeasurable, hint]
      have h2 (ψ : S →ᵇ ℝ) : ∫ z, ψ z ∂(Q' : Measure S) =
          c⁻¹ * ∫ ω, Z ω * ∫ z, ψ z ∂κ ω ∂μ := by
        change ∫ z, ψ z ∂(κ ∘ₘ ρ) = _
        rw [integral_comp_boundedContinuous, hint]
      have hQ : Tendsto Q atTop (𝓝 Q') := by
        refine hF Q Q' fun ψ hψ => ?_
        simp only [h1, h2]
        exact (h Z hZ D hD ψ hψ).const_mul _
      have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ) φ
      simp only [h1, h2] at h3
      have h4 := h3.const_mul c
      simp only [mul_inv_cancel_left₀ h0.ne'] at h4
      exact h4
  intro Z hZ D hD φ
  have hZ' : Measurable fun ω => Z ω + D := hZ.add_const D
  have hD0 (ω : Ω) : 0 ≤ D := (abs_nonneg _).trans (hD ω)
  have h1 := key (fun ω => Z ω + D) hZ' (fun ω => by linarith [(abs_le.1 (hD ω)).1]) (D + D)
    (fun ω => abs_le.2 ⟨by linarith [(abs_le.1 (hD ω)).1, hD0 ω],
      by linarith [(abs_le.1 (hD ω)).2]⟩) φ
  have hcb (ω : Ω) : |(fun _ : Ω => |D|) ω| ≤ |D| := (abs_abs D).le
  have h2 := key (fun _ => |D|) measurable_const (fun _ => abs_nonneg D) |D| hcb φ
  have hφY (n : ℕ) : Measurable fun ω => φ (Y n ω) := φ.continuous.measurable.comp (hY n)
  have h3 := h1.sub h2
  have hsub {W : Ω → ℝ} (hW : Measurable W) (hWb : ∀ ω, |W ω| ≤ ‖φ‖) :
      ∫ ω, (Z ω + D) * W ω ∂μ - ∫ ω, |D| * W ω ∂μ = ∫ ω, Z ω * W ω ∂μ := by
    rw [← integral_sub (hmul hZ' (fun ω => (abs_add_le _ _).trans (add_le_add (hD ω) le_rfl)) hW
      hWb) (hmul measurable_const hcb hW hWb)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [abs_of_nonneg (hD0 ω)]
    ring
  rw [hsub (hκm φ) (hκb φ)] at h3
  exact h3.congr fun n => hsub (hφY n) fun ω => φ.norm_coe_le_norm _

 
theorem vectorStableLimit_of_prod_mul [IsProbabilityMeasure μ] {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] [MeasurableSpace S] [MeasurableSpace T] [OpensMeasurableSpace S]
    [OpensMeasurableSpace T] [SecondCountableTopology S] [SecondCountableTopology T]
    [HasOuterApproxClosed S] [HasOuterApproxClosed T] {Y : ℕ → Ω → S × T}
    (hY : ∀ n, Measurable (Y n)) {κ : Kernel Ω (S × T)} [IsMarkovKernel κ]
    (h : ∀ Z : Ω → ℝ, Measurable Z → ∀ D : ℝ, (∀ ω, |Z ω| ≤ D) → ∀ (f : S →ᵇ ℝ) (g : T →ᵇ ℝ),
      Tendsto (fun n => ∫ ω, Z ω * (f (Y n ω).1 * g (Y n ω).2) ∂μ) atTop
        (𝓝 (∫ ω, Z ω * ∫ z, f z.1 * g z.2 ∂κ ω ∂μ))) : VectorStableLimit μ Y κ := by
  refine vectorStableLimit_of_determining (F := {φ | ∃ f g, φ = prodFun f g}) (fun Q Q' hQ => ?_) hY
    fun Z hZ D hD φ hφ => ?_
  · exact tendsto_of_integral_prod_mul fun f g => hQ (prodFun f g) ⟨f, g, rfl⟩
  · obtain ⟨f, g, rfl⟩ := hφ
    exact h Z hZ D hD f g

end Determining

section Joint

variable [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀}




theorem tendsto_integral_mul_sub {c d : ℕ → Ω → ℝ} {ν : Ω → ℝ} {a b : ℝ}
    (hc : ∀ n, StronglyMeasurable[𝒢 n] (c n)) (hca : ∀ n ω, |c n ω| ≤ a)
    (hd : ∀ n, StronglyMeasurable[⨆ n, 𝒢 n] (d n)) (hdb : ∀ n ω, |d n ω| ≤ b)
    (hνb : ∀ ω, |ν ω| ≤ b) (h : TendstoInMeasure μ (fun n => μ[d n | 𝒢 n]) atTop ν) {Z : Ω → ℝ}
    (hZ : Integrable Z μ) :
    Tendsto (fun n => ∫ ω, Z ω * (c n ω * d n ω) ∂μ - ∫ ω, Z ω * (c n ω * ν ω) ∂μ) atTop
      (𝓝 0) := by
  have h𝒰 : (⨆ n, 𝒢 n) ≤ m₀ := iSup_le 𝒢.le
  obtain ⟨ω₀⟩ : Nonempty Ω := μ.nonempty_of_neZero
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hνb ω₀)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hca 0 ω₀)
  obtain ⟨ν', hν', hνν'⟩ : ∃ ν' : Ω → ℝ, (StronglyMeasurable[⨆ n, 𝒢 n] ν' ∧ ∀ ω, |ν' ω| ≤ b) ∧
      ν =ᵐ[μ] ν' := by
    obtain ⟨ks, hks, h1⟩ := h.exists_seq_tendsto_ae
    obtain ⟨w, hw, h2⟩ := exists_measurable_limit_version (𝒰 := ⨆ n, 𝒢 n)
      (fun i => ((stronglyMeasurable_condExp (μ := μ) (f := d (ks i))).mono
        (le_iSup (fun n => 𝒢 n) (ks i))).measurable) h1
    refine ⟨fun ω => max (-b) (min (w ω) b), ⟨(measurable_const.max
      (hw.min measurable_const)).stronglyMeasurable, fun ω => abs_le.2 ⟨le_max_left _ _,
        max_le (by linarith) (min_le_right _ _)⟩⟩, ?_⟩
    filter_upwards [h2] with ω hω
    rw [← hω, min_eq_left (abs_le.1 (hνb ω)).2, max_eq_right (abs_le.1 (hνb ω)).1]
  have hdm (n : ℕ) : AEStronglyMeasurable (d n) μ := ((hd n).mono h𝒰).aestronglyMeasurable
  have hν'm : AEStronglyMeasurable ν' μ := (hν'.1.mono h𝒰).aestronglyMeasurable
  have hcm (n : ℕ) : AEStronglyMeasurable (c n) μ := ((hc n).mono (𝒢.le n)).aestronglyMeasurable
  have hdi (n : ℕ) : Integrable (d n) μ := Integrable.of_bound (hdm n) b (ae_of_all _ (hdb n))
  have hν'i : Integrable ν' μ := Integrable.of_bound hν'm b (ae_of_all _ hν'.2)
  have hlevy : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[ν' | 𝒢 n]) ω) atTop (𝓝 (ν' ω)) := by
    have h1 := MeasureTheory.tendsto_ae_condExp (μ := μ) (ℱ := 𝒢) ν'
    rw [condExp_of_stronglyMeasurable h𝒰 hν'.1 hν'i] at h1
    exact h1
  have hprod (n : ℕ) {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ) {L : ℝ} (hwb : ∀ ω, |w ω| ≤ L) :
      Integrable (fun ω => Z ω * (c n ω * w ω)) μ := by
    refine (hZ.norm.mul_const (a * L)).mono' (hZ.aestronglyMeasurable.mul ((hcm n).mul hw))
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hca n ω) (hwb ω) (norm_nonneg _) ha0)
      (norm_nonneg _)
  have hsplit (n : ℕ) : ∫ ω, Z ω * (c n ω * d n ω) ∂μ - ∫ ω, Z ω * (c n ω * ν ω) ∂μ =
      ∫ ω, Z ω • (c n ω * (d n ω - ν' ω)) ∂μ := by
    have h1 : ∫ ω, Z ω * (c n ω * ν ω) ∂μ = ∫ ω, Z ω * (c n ω * ν' ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hνν'] with ω hω
      rw [hω]
    rw [h1, ← integral_sub (hprod n (hdm n) (hdb n)) (hprod n hν'm hν'.2)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [smul_eq_mul]
    ring
  have hb (n : ℕ) (ω : Ω) : ‖c n ω * (d n ω - ν' ω)‖ ≤ a * (b + b) := by
    rw [norm_mul]
    exact mul_le_mul (hca n ω) ((norm_sub_le _ _).trans (add_le_add (hdb n ω) (hν'.2 ω)))
      (norm_nonneg _) ha0
  have hpull : ∀ᵐ ω ∂μ, ∀ n, (μ[fun ω => c n ω * (d n ω - ν' ω) | 𝒢 n]) ω =
      c n ω * ((μ[d n | 𝒢 n]) ω - (μ[ν' | 𝒢 n]) ω) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := condExp_smul_of_aestronglyMeasurable_left (m := 𝒢 n) (f := c n) (g := d n - ν')
      (hc n).aestronglyMeasurable (Integrable.of_bound ((hcm n).mul ((hdm n).sub hν'm))
        (a * (b + b)) (ae_of_all _ (hb n))) ((hdi n).sub hν'i)
    filter_upwards [h1, condExp_sub (hdi n) hν'i (𝒢 n)] with ω h2 h3
    refine h2.trans ?_
    rw [Pi.smul_apply', h3, Pi.sub_apply, smul_eq_mul]
  simp only [hsplit]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ks, hks, h1⟩ := (h.comp hns).exists_seq_tendsto_ae
  have hm : Tendsto (fun i => ns (ks i)) atTop atTop := hns.comp hks.tendsto_atTop
  refine ⟨ks, ?_⟩
  have h2 := tendsto_integral_smul_of_condExp (μ := μ) (𝒢 := 𝒢) hm
    (Y := fun i ω => c (ns (ks i)) ω * (d (ns (ks i)) ω - ν' ω)) (Y' := fun _ => 0)
    (C := a * (b + b)) (fun i => ((hc _).mono (le_iSup (fun n => 𝒢 n) _)).mul ((hd _).sub hν'.1))
    (fun i => hb _) ?_ hZ
  · simpa only [smul_zero, integral_zero] using h2
  · filter_upwards [h1, hpull, hlevy, hνν'] with ω h1 h3 h4 h5
    have h6 : Tendsto (fun i => (μ[d (ns (ks i)) | 𝒢 (ns (ks i))]) ω -
        (μ[ν' | 𝒢 (ns (ks i))]) ω) atTop (𝓝 0) := by
      have h7 := h1.sub (h4.comp hm)
      rw [h5, sub_self] at h7
      exact h7
    refine squeeze_zero_norm (fun i => ?_) (by simpa using h6.norm.const_mul a)
    rw [h3, norm_mul]
    exact mul_le_mul_of_nonneg_right (hca _ ω) (norm_nonneg _)

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace S]
  [MeasurableSpace T] [OpensMeasurableSpace S] [OpensMeasurableSpace T]




theorem vectorStableLimit_prodMk [SecondCountableTopology S] [SecondCountableTopology T]
    [HasOuterApproxClosed S] [HasOuterApproxClosed T] {C : ℕ → Ω → S} {D : ℕ → Ω → T}
    {K : Kernel Ω S} {N : Kernel Ω T} [IsMarkovKernel K] [IsMarkovKernel N]
    (hC : ∀ n, Measurable[𝒢 n] (C n)) (hD : ∀ n, Measurable[⨆ n, 𝒢 n] (D n))
    (h : VectorStableLimit μ C K) (h' : StronglyStableLimit μ (fun n => 𝒢 n) D N) :
    VectorStableLimit μ (fun n ω => (C n ω, D n ω)) (K ×ₖ N) := by
  have h𝒰 : (⨆ n, 𝒢 n) ≤ m₀ := iSup_le 𝒢.le
  refine vectorStableLimit_of_prod_mul (fun n => ((hC n).mono (𝒢.le n) le_rfl).prodMk
    ((hD n).mono h𝒰 le_rfl)) fun Z hZ L hL f g => ?_
  have hν : Measurable fun ω => ∫ y, g y ∂N ω :=
    (g.continuous.measurable.stronglyMeasurable.integral_kernel (κ := N)).measurable
  have hνb (ω : Ω) : |∫ y, g y ∂N ω| ≤ ‖g‖ :=
    abs_integral_le_of_abs_le fun z => g.norm_coe_le_norm z
  have h1 := tendsto_integral_mul_sub (μ := μ) (𝒢 := 𝒢) (c := fun n ω => f (C n ω))
    (d := fun n ω => g (D n ω)) (ν := fun ω => ∫ y, g y ∂N ω) (a := ‖f‖) (b := ‖g‖)
    (fun n => (f.continuous.measurable.comp (hC n)).stronglyMeasurable)
    (fun n ω => f.norm_coe_le_norm _)
    (fun n => (g.continuous.measurable.comp (hD n)).stronglyMeasurable)
    (fun n ω => g.norm_coe_le_norm _) hνb (h' g)
    (Integrable.of_bound hZ.aestronglyMeasurable L (ae_of_all _ hL))
  have h2 := h (fun ω => Z ω * ∫ y, g y ∂N ω) (hZ.mul hν) (L * ‖g‖) (fun ω => by
    rw [abs_mul]
    exact mul_le_mul (hL ω) (hνb ω) (abs_nonneg _) ((abs_nonneg _).trans (hL ω))) f
  have h3 := h1.add h2
  rw [zero_add] at h3
  have h4 : ∫ ω, Z ω * ∫ z, f z.1 * g z.2 ∂(K ×ₖ N) ω ∂μ =
      ∫ ω, Z ω * (∫ y, g y ∂N ω) * ∫ x, f x ∂K ω ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [Kernel.prod_apply, integral_prod_mul (fun x => f x) fun y => g y]
    ring
  rw [h4]
  refine h3.congr fun n => ?_
  have h5 : ∫ ω, Z ω * (f (C n ω) * ∫ y, g y ∂N ω) ∂μ =
      ∫ ω, Z ω * (∫ y, g y ∂N ω) * f (C n ω) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [h5, sub_add_cancel]

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace S] in
 
theorem vectorStableLimit_comp_continuous {Y : ℕ → Ω → S} {κ : Kernel Ω S}
    (h : VectorStableLimit μ Y κ) {g : S → T} (hg : Continuous g) (hgm : Measurable g) :
    VectorStableLimit μ (fun n ω => g (Y n ω)) (κ.map g) := by
  intro Z hZ D hD φ
  have h1 := h Z hZ D hD (φ.compContinuous ⟨g, hg⟩)
  have h2 (ω : Ω) : ∫ z, φ z ∂(κ.map g) ω = ∫ z, φ.compContinuous ⟨g, hg⟩ z ∂κ ω := by
    rw [Kernel.map_apply _ hgm, integral_map hgm.aemeasurable
      φ.continuous.measurable.stronglyMeasurable.aestronglyMeasurable]
    rfl
  simp only [h2]
  exact h1

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace S] in
 
theorem vectorStableLimit_congr {Y Y' : ℕ → Ω → S} {κ : Kernel Ω S} (h : VectorStableLimit μ Y κ)
    (hY : ∀ n, Y n =ᵐ[μ] Y' n) : VectorStableLimit μ Y' κ := by
  intro Z hZ D hD φ
  refine (h Z hZ D hD φ).congr fun n => integral_congr_ae ?_
  filter_upwards [hY n] with ω hω
  rw [hω]

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace S] in
 
theorem vectorStableLimit_congr_limit {Y : ℕ → Ω → S} {κ κ' : Kernel Ω S}
    (h : VectorStableLimit μ Y κ) (hκ : ∀ᵐ ω ∂μ, κ ω = κ' ω) : VectorStableLimit μ Y κ' := by
  intro Z hZ D hD φ
  have h1 : ∫ ω, Z ω * ∫ z, φ z ∂κ ω ∂μ = ∫ ω, Z ω * ∫ z, φ z ∂κ' ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hκ] with ω hω
    rw [hω]
  rw [← h1]
  exact h Z hZ D hD φ

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace S] in
theorem StronglyStableLimit.congr {𝒢 : ℕ → MeasurableSpace Ω} {Y Y' : ℕ → Ω → S} {κ : Kernel Ω S}
    (h : StronglyStableLimit μ 𝒢 Y κ) (hY : ∀ n, Y n =ᵐ[μ] Y' n) :
    StronglyStableLimit μ 𝒢 Y' κ := by
  intro φ
  refine (h φ).congr_left fun n => condExp_congr_ae ?_
  filter_upwards [hY n] with ω hω
  rw [hω]

end Joint

section Normal

theorem toNNReal_max_zero (x : ℝ) : (max x 0).toNNReal = x.toNNReal :=
  NNReal.eq (by rw [Real.coe_toNNReal', Real.coe_toNNReal', max_assoc, max_self])

 
theorem normalKernel_max_zero {U : Ω → ℝ} (hU : Measurable U)
    (hU' : Measurable fun ω => max (U ω) 0) : normalKernel hU' = normalKernel hU := by
  refine Kernel.ext fun ω => ?_
  rw [normalKernel_apply, normalKernel_apply, toNNReal_max_zero]

 
theorem map_add_normalKernel_prod {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) {ω : Ω}
    (hU0 : 0 ≤ U ω) (hV0 : 0 ≤ V ω) :
    (normalKernel hU ×ₖ normalKernel hV).map (fun z => z.1 + z.2) ω =
      normalKernel (hU.add hV) ω := by
  have h1 : Measurable fun z : ℝ × ℝ => z.1 + z.2 := measurable_fst.add measurable_snd
  have h2 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := (U ω).toNNReal)
    (v₂ := (V ω).toNNReal)
  rw [add_zero, ← Real.toNNReal_add hU0 hV0] at h2
  rw [Kernel.map_apply _ h1, Kernel.prod_apply]
  exact h2

 
theorem stableLimit_add_normal {C D : ℕ → Ω → ℝ} {U V : Ω → ℝ} {hU : Measurable U}
    {hV : Measurable V}
    (h : VectorStableLimit μ (fun n ω => (C n ω, D n ω)) (normalKernel hU ×ₖ normalKernel hV))
    (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω) (hV0 : ∀ᵐ ω ∂μ, 0 ≤ V ω) :
    StableLimit μ (fun n ω => C n ω + D n ω) (normalKernel (hU.add hV)) := by
  have h1 : VectorStableLimit μ (fun n ω => C n ω + D n ω)
      ((normalKernel hU ×ₖ normalKernel hV).map fun z : ℝ × ℝ => z.1 + z.2) :=
    vectorStableLimit_comp_continuous (g := fun z : ℝ × ℝ => z.1 + z.2) h
      (continuous_fst.add continuous_snd) (measurable_fst.add measurable_snd)
  have h2 : ∀ᵐ ω ∂μ, (normalKernel hU ×ₖ normalKernel hV).map (fun z : ℝ × ℝ => z.1 + z.2) ω =
      normalKernel (hU.add hV) ω := by
    filter_upwards [hU0, hV0] with ω h3 h4
    exact map_add_normalKernel_prod hU hV h3 h4
  exact vectorStableLimit_congr_limit h1 h2

end Normal

end CovarianceLoss.GaussianInterval
