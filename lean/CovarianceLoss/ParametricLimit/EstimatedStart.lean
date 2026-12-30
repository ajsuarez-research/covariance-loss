import CovarianceLoss.ParametricLimit.GaussianLimit






















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open CovarianceLoss.GeneralGains
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

universe u

section Consistency

variable {F : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]



def IsWeaklyConsistent [TopologicalSpace F] (μ : ∀ n, Measure (Ω n)) (Θ : Set F)
    (ϑ : ∀ n, Ω n → F) (θs : F) : Prop :=
  ∀ V ∈ 𝓝[Θ] θs, Tendsto (fun n => μ n {ω | ϑ n ω ∉ V}) atTop (𝓝 0)

variable {μ : ∀ n, Measure (Ω n)} {Θ : Set F} {ϑ : ∀ n, Ω n → F} {θs : F}




theorem IsWeaklyConsistent.tendsto_measure_notMem [TopologicalSpace F]
    (h : IsWeaklyConsistent μ Θ ϑ θs) {X : Type*} {l : Filter X} {g : ℕ × F → X}
    (hg : Tendsto g (atTop ×ˢ 𝓝[Θ] θs) l) {U : Set X} (hU : U ∈ l) :
    Tendsto (fun n => μ n {ω | g (n, ϑ n ω) ∉ U}) atTop (𝓝 0) := by
  obtain ⟨s, hs, V, hV, hsV⟩ := mem_prod_iff.1 (hg hU)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h V hV)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hs] with n hn
  exact measure_mono fun ω hω hmem => hω (hsV ⟨hn, hmem⟩)




theorem tendsto_joint_of_forall_seq [TopologicalSpace F] [FirstCountableTopology F] {X : Type*}
    {l : Filter X} {g : ℕ → F → X}
    (h : ∀ ϑ : ℕ → F, Tendsto ϑ atTop (𝓝[Θ] θs) → Tendsto (fun n => g n (ϑ n)) atTop l) :
    Tendsto (fun p : ℕ × F => g p.1 p.2) (atTop ×ˢ 𝓝[Θ] θs) l := by
  classical
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 hu
  obtain ⟨φ, hφ, hN⟩ := strictMono_subseq_of_tendsto_atTop h1
  let N : ℕ → ℕ := fun j => (u (φ j)).1
  have hN' : StrictMono N := hN
  have hex (n : ℕ) : ∃ j, n ≤ N j := ⟨n, hN'.le_apply⟩
  let J : ℕ → ℕ := fun n => Nat.find (hex n)
  have hJ : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_gt_atTop (N m)] with n hn
    by_contra hlt
    have h3 : n ≤ N (J n) := Nat.find_spec (hex n)
    exact (h3.trans (hN'.monotone (not_le.1 hlt).le)).not_gt hn
  have hJN (j : ℕ) : J (N j) = j :=
    (Nat.find_min' (hex (N j)) le_rfl).antisymm (hN'.le_iff_le.1 (Nat.find_spec (hex (N j))))
  have h4 : Tendsto (fun n => (u (φ (J n))).2) atTop (𝓝[Θ] θs) :=
    (h2.comp hφ.tendsto_atTop).comp hJ
  refine ⟨φ, ((h _ h4).comp hN'.tendsto_atTop).congr fun j => ?_⟩
  simp only [Function.comp_apply, hJN]
  rfl




theorem IsWeaklyConsistent.tendsto_measure_notMem_of_forall_seq [TopologicalSpace F]
    [FirstCountableTopology F] (h : IsWeaklyConsistent μ Θ ϑ θs) {X : Type*} {l : Filter X}
    {g : ℕ → F → X}
    (hg : ∀ x : ℕ → F, Tendsto x atTop (𝓝[Θ] θs) → Tendsto (fun n => g n (x n)) atTop l)
    {U : Set X} (hU : U ∈ l) :
    Tendsto (fun n => μ n {ω | g n (ϑ n ω) ∉ U}) atTop (𝓝 0) :=
  h.tendsto_measure_notMem (tendsto_joint_of_forall_seq hg) hU



theorem isWeaklyConsistent_of_dist [PseudoMetricSpace F]
    (hmem : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ϑ n ω ∈ Θ)
    (h : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ n {ω | δ ≤ dist (ϑ n ω) θs}) atTop (𝓝 0)) :
    IsWeaklyConsistent μ Θ ϑ θs := by
  intro V hV
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hmem] with n hn
  refine measure_mono_ae ?_
  filter_upwards [hn] with ω h2 h3
  by_contra h4
  exact h3 (h1 ⟨Metric.mem_ball.2 (not_le.1 h4), h2⟩)

end Consistency

namespace GradientModel

variable {F E : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [MeasurableSpace E] [BorelSpace F] [FiniteDimensional ℝ F] {M : GradientModel F E} {Θ : Set F}
  {B C c : ℝ} {α b : ℕ → ℝ} {t θ θs : F} [StandardBorelSpace E] [Nonempty E]

namespace IsRegular

 
theorem lintegral_posterior_sq_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : Summable fun k => α k ^ 2) (hθ : θ ∈ Θ) {R : ℝ} (hR : ‖θ‖ ≤ R) (n : ℕ) (θs : F) :
    ∫⁻ x, ‖x - θs‖ₑ ^ 2 ∂(M.posterior (laterSteps α n) θ) ≤
      ENNReal.ofReal (2 * ((1 + gradientBound B C (∑' k, α k ^ 2) R) *
        ∑' k, laterSteps α n k ^ 2) + 2 * ‖θ - θs‖ ^ 2) := by
  have hG : 0 ≤ 1 + gradientBound B C (∑' k, α k ^ 2) R :=
    add_nonneg zero_le_one (h.gradientBound_nonneg _ R)
  have hT : 0 ≤ ∑' k, laterSteps α n k ^ 2 := tsum_nonneg fun k => sq_nonneg _
  have hm : Measurable fun x : F => ‖x - θs‖ₑ ^ 2 := (measurable_id.sub_const θs).eNorm.pow_const 2
  rw [M.posterior_apply, lintegral_map hm (M.measurable_limit _ θ)]
  have h1 (x : F) : ‖x - θs‖ₑ ^ 2 ≤ 2 * ‖x - θ‖ₑ ^ 2 + ENNReal.ofReal (2 * ‖θ - θs‖ ^ 2) := by
    have h2 : ‖x - θs‖ ^ 2 ≤ 2 * ‖x - θ‖ ^ 2 + 2 * ‖θ - θs‖ ^ 2 := by
      have h3 : ‖x - θs‖ ≤ ‖x - θ‖ + ‖θ - θs‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith [norm_nonneg (x - θs), sq_nonneg (‖x - θ‖ - ‖θ - θs‖)]
    rw [enorm_pow_eq_ofReal, enorm_pow_eq_ofReal, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  refine (lintegral_mono fun y => h1 _).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (add_le_add_left (mul_le_mul_right (h.lintegral_limit_sub_sq_le (hs.later n) hθ hR
    (sum_laterSteps_sq_le hα n)) _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]




theorem tendsto_posterior_compl (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : Summable fun k => α k ^ 2) {U : Set F} (hU : U ∈ 𝓝 θs) :
    Tendsto (fun p : ℕ × F => M.posterior (laterSteps α p.1) p.2 Uᶜ) (atTop ×ˢ 𝓝[Θ] θs)
      (𝓝 0) := by
  refine tendsto_joint_of_seq (g := fun n θ => M.posterior (laterSteps α n) θ Uᶜ)
    fun n ϑ hn hϑ hmem => ?_
  obtain ⟨R, hR⟩ := hϑ.norm.bddAbove_range
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 hU
  have h2 : Tendsto (fun j => ENNReal.ofReal (2 * ((1 + gradientBound B C (∑' k, α k ^ 2) R) *
      ∑' k, laterSteps α (n j) k ^ 2) + 2 * ‖ϑ j - θs‖ ^ 2) / ENNReal.ofReal (δ ^ 2)) atTop
        (𝓝 0) := by
    have h3 : Tendsto (fun j => 2 * ((1 + gradientBound B C (∑' k, α k ^ 2) R) *
        ∑' k, laterSteps α (n j) k ^ 2) + 2 * ‖ϑ j - θs‖ ^ 2) atTop (𝓝 0) := by
      have h4 := (((tendsto_tsum_laterSteps_sq α).comp hn).const_mul
        (1 + gradientBound B C (∑' k, α k ^ 2) R)).const_mul 2 |>.add
          ((((hϑ.sub_const θs).norm).pow 2).const_mul 2)
      simpa using h4
    have h5 := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal h3)
      (b := ENNReal.ofReal (δ ^ 2)) (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
    simpa using h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun j => ?_
  have hm : Measurable fun x : F => ‖x - θs‖ₑ ^ 2 := (measurable_id.sub_const θs).eNorm.pow_const 2
  refine le_trans (measure_mono fun x hx => ?_) ((meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity : 0 < δ ^ 2)).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (h.lintegral_posterior_sq_le hs hα (hmem j) (hR ⟨j, rfl⟩) (n j) θs)
        _))
  rw [Set.mem_ofPred_eq, enorm_pow_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le ?_ 2)
  by_contra h3
  exact hx (h1 (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h3))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϑ : ℕ → Ω → F}



theorem ae_tendsto_posterior_compl (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : Summable fun k => α k ^ 2)
    (hϑ : ∀ᵐ ω ∂P, Tendsto (fun n => ϑ n ω) atTop (𝓝[Θ] θs)) :
    ∀ᵐ ω ∂P, ∀ U ∈ 𝓝 θs,
      Tendsto (fun n => M.posterior (laterSteps α n) (ϑ n ω) Uᶜ) atTop (𝓝 0) := by
  filter_upwards [hϑ] with ω hω U hU
  have h1 : Tendsto (fun n => (n, ϑ n ω)) atTop (atTop ×ˢ 𝓝[Θ] θs) := tendsto_id.prodMk hω
  simpa only [Function.comp_def] using (h.tendsto_posterior_compl hs hα hU).comp h1



theorem ae_tendsto_rescaledPosterior (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ∀ t, ContinuousWithinAt (M.form t) Θ θs)
    {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ))
    (hϑ : ∀ᵐ ω ∂P, Tendsto (fun n => ϑ n ω) atTop (𝓝[Θ] θs)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => M.rescaledPosterior (laterSteps α n) (b n) (ϑ n ω)) atTop (𝓝 G) :=
  hϑ.mono fun _ hω => h.tendsto_rescaledPosterior_of_tendsto hs hα hb hc hG hω

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {ϑ : ∀ n, Ω n → F}



theorem tendsto_measure_posterior_compl (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : Summable fun k => α k ^ 2) (hϑ : IsWeaklyConsistent μ Θ ϑ θs) {U : Set F}
    (hU : U ∈ 𝓝 θs) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ M.posterior (laterSteps α n) (ϑ n ω) Uᶜ}) atTop (𝓝 0) := by
  simpa only [Set.mem_Iio, not_lt] using
    hϑ.tendsto_measure_notMem (h.tendsto_posterior_compl hs hα hU) (Iio_mem_nhds hε)




theorem tendsto_measure_rescaledPosterior (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ∀ t, ContinuousWithinAt (M.form t) Θ θs)
    {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ))
    (hϑ : IsWeaklyConsistent μ Θ ϑ θs) {U : Set (ProbabilityMeasure F)} (hU : U ∈ 𝓝 G) :
    Tendsto (fun n => μ n {ω | M.rescaledPosterior (laterSteps α n) (b n) (ϑ n ω) ∉ U}) atTop
      (𝓝 0) :=
  hϑ.tendsto_measure_notMem (h.tendsto_rescaledPosterior hs hα hb hc hG) hU



theorem tendsto_measure_integral_rescaledPosterior (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ∀ t, ContinuousWithinAt (M.form t) Θ θs)
    {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ))
    (hϑ : IsWeaklyConsistent μ Θ ϑ θs) (f : F →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤
      |∫ x, f x ∂(M.rescaledPosterior (laterSteps α n) (b n) (ϑ n ω) : Measure F) -
        ∫ x, f x ∂(G : Measure F)|}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Q : ProbabilityMeasure F => ∫ x, f x ∂(Q : Measure F)) (𝓝 G)
      (𝓝 (∫ x, f x ∂(G : Measure F))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id f
  have h2 := h.tendsto_measure_rescaledPosterior hs hα hb hc hG hϑ
    (h1 (Metric.ball_mem_nhds _ hε))
  simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, not_lt] using h2

end IsRegular

end GradientModel

end CovarianceLoss.ParametricLimit
