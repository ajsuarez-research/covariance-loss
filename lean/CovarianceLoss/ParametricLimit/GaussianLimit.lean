import CovarianceLoss.ParametricLimit.RowBounds
import CovarianceLoss.GeneralGains.Recursion




















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open CovarianceLoss.GeneralGains
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

 
def laterSteps (α : ℕ → ℝ) (n k : ℕ) : ℝ := α (n + k)

section Steps

variable {α b : ℕ → ℝ} {c : ℝ}

theorem sum_laterSteps_sq_le (h : Summable fun k => α k ^ 2) (n m : ℕ) :
    ∑ j ∈ Finset.range m, laterSteps α n j ^ 2 ≤ ∑' k, α k ^ 2 := by
  have h1 : ∑ j ∈ Finset.range m, laterSteps α n j ^ 2 ≤ ∑ j ∈ Finset.range (n + m), α j ^ 2 := by
    rw [Finset.sum_range_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)
  exact h1.trans (h.sum_le_tsum _ fun j _ => sq_nonneg _)

theorem tendsto_tsum_laterSteps_sq (α : ℕ → ℝ) :
    Tendsto (fun n => ∑' k, laterSteps α n k ^ 2) atTop (𝓝 0) := by
  simpa only [laterSteps, add_comm] using tendsto_sum_nat_add fun k => α k ^ 2

theorem laterSteps_le_iSup (h : Summable fun k => α k ^ 2) (n k : ℕ) :
    laterSteps α n k ≤ ⨆ k, α (n + k) := by
  refine le_ciSup (f := fun k => α (n + k)) ⟨1 + ∑' k, α k ^ 2, ?_⟩ k
  rintro _ ⟨j, rfl⟩
  have h1 := h.le_tsum (n + j) fun _ _ => sq_nonneg _
  simp only at h1 ⊢
  nlinarith [sq_nonneg (α (n + j) - 1), sq_nonneg (α (n + j))]

end Steps



theorem tendsto_joint_of_seq {F X : Type*} [TopologicalSpace F] [FirstCountableTopology F]
    {Θ : Set F} {θs : F} {l : Filter X} {g : ℕ → F → X}
    (h : ∀ (n : ℕ → ℕ) (ϑ : ℕ → F), Tendsto n atTop atTop → Tendsto ϑ atTop (𝓝 θs) →
      (∀ j, ϑ j ∈ Θ) → Tendsto (fun j => g (n j) (ϑ j)) atTop l) :
    Tendsto (fun p : ℕ × F => g p.1 p.2) (atTop ×ˢ 𝓝[Θ] θs) l := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually self_mem_nhdsWithin)
  have h3 : Tendsto (fun j => (u (j + N)).1) atTop atTop := h1.comp (tendsto_add_atTop_nat N)
  have h4 : Tendsto (fun j => (u (j + N)).2) atTop (𝓝 θs) :=
    (h2.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  exact (tendsto_add_atTop_iff_nat (f := fun j => g (u j).1 (u j).2) N).1
    (h (fun j => (u (j + N)).1) (fun j => (u (j + N)).2) h3 h4 fun j => hN _ (Nat.le_add_left N j))

namespace GradientModel

variable {F E : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [MeasurableSpace E] [BorelSpace F] [FiniteDimensional ℝ F] {M : GradientModel F E} {Θ : Set F}
  {B C c : ℝ} {α b : ℕ → ℝ} {t θ θs : F}

omit [BorelSpace F] [FiniteDimensional ℝ F] in
theorem Stays.later (hs : M.Stays Θ α) (n : ℕ) : M.Stays Θ (laterSteps α n) := fun k => hs (n + k)

variable [StandardBorelSpace E] [Nonempty E]



noncomputable def rescaledPosterior (M : GradientModel F E) (a : ℕ → ℝ) (b : ℝ) (θ : F) :
    ProbabilityMeasure F :=
  ⟨(M.posterior a θ).map fun x => b • (x - θ), inferInstance⟩

 
noncomputable def directionPosterior (M : GradientModel F E) (a : ℕ → ℝ) (t θ : F) : Measure ℝ :=
  (M.posterior a θ).map fun x => ⟪t, x⟫

instance (M : GradientModel F E) (a : ℕ → ℝ) (t θ : F) :
    IsProbabilityMeasure (M.directionPosterior a t θ) := by
  unfold directionPosterior
  infer_instance

 
theorem directionPosterior_map (M : GradientModel F E) (a : ℕ → ℝ) (b : ℝ) (t θ : F) :
    (M.directionPosterior a t θ).map (fun x => b * (x - ⟪t, θ⟫)) =
      (M.resampling a θ).map fun y => b * ⟪t, M.limit a θ y - θ⟫ := by
  have ht : Measurable fun x : F => ⟪t, x⟫ := (innerSL ℝ t).continuous.measurable
  rw [directionPosterior, M.posterior_apply, Measure.map_map ht (M.measurable_limit a θ),
    Measure.map_map (by fun_prop) (ht.comp (M.measurable_limit a θ))]
  congr 1
  ext y
  simp only [Function.comp_apply, inner_sub_right]

namespace IsRegular



theorem tendsto_lintegral_predVar (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hb : IsScale α b c) (hc : ContinuousWithinAt (M.form t) Θ θs) {n : ℕ → ℕ} {ϑ : ℕ → F}
    (hn : Tendsto n atTop atTop) (hϑ : Tendsto ϑ atTop (𝓝 θs)) (hmem : ∀ j, ϑ j ∈ Θ) :
    Tendsto (fun j => ∫⁻ y, ‖∑' k, b (n j) ^ 2 * laterSteps α (n j) k ^ 2 *
      M.form t (M.path (laterSteps α (n j)) (ϑ j) k y) - c * M.form t θs‖ₑ
        ∂(M.resampling (laterSteps α (n j)) (ϑ j))) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hϑ.norm.bddAbove_range
  have hc0 : 0 ≤ c := hb.nonneg
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  obtain ⟨K, hK, hm⟩ := h.exists_form_majorant hc (ε := δ / (c + 1)) (by positivity)
  set S : ℝ := ∑' k, α k ^ 2 with hS
  set T : ℕ → ℝ := fun j => ∑' k, laterSteps α (n j) k ^ 2 with hT
  have hT0 : Tendsto T atTop (𝓝 0) := (tendsto_tsum_laterSteps_sq α).comp hn
  have hT1 : Tendsto (fun j => b (n j) ^ 2 * T j) atTop (𝓝 c) := hb.variance.comp hn
  have hd : Tendsto (fun j => ‖ϑ j - θs‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hϑ.sub_const θs).norm).pow 2
  set q : ℕ → ℝ := fun j => b (n j) ^ 2 * T j * (δ / (c + 1) + 2 * K * ‖ϑ j - θs‖ ^ 2 +
    2 * K * ((1 + gradientBound B C S R) * T j)) + |b (n j) ^ 2 * T j - c| * M.form t θs with hq
  have hqt : Tendsto q atTop (𝓝 (c * (δ / (c + 1)))) := by
    have h1 := (hT1.mul ((tendsto_const_nhds (x := (δ : ℝ) / (c + 1))).add (hd.const_mul (2 * K))
      |>.add ((hT0.const_mul (1 + gradientBound B C S R)).const_mul (2 * K)))).add
        ((hT1.sub_const c).abs.mul_const (M.form t θs))
    simpa using h1
  have hlt : c * (δ / (c + 1)) < (δ : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hqt.eventually_lt_const hlt] with j hj
  have hform := M.form_nonneg t θs
  have hTj : 0 ≤ T j := tsum_nonneg fun k => sq_nonneg _
  have hG := h.gradientBound_nonneg S R
  have h1 := h.lintegral_predVar_sub_le (hs.later (n j)) (hmem j) (hR ⟨j, rfl⟩)
    (sum_laterSteps_sq_le hb.summable (n j)) (by positivity) hK hm (b (n j))
  have h2 (y : ℕ → E) : ‖∑' k, b (n j) ^ 2 * laterSteps α (n j) k ^ 2 *
      M.form t (M.path (laterSteps α (n j)) (ϑ j) k y) - c * M.form t θs‖ₑ ≤
        ‖∑' k, b (n j) ^ 2 * laterSteps α (n j) k ^ 2 *
          M.form t (M.path (laterSteps α (n j)) (ϑ j) k y) -
            b (n j) ^ 2 * T j * M.form t θs‖ₑ +
              ENNReal.ofReal (|b (n j) ^ 2 * T j - c| * M.form t θs) := by
    have h3 : ENNReal.ofReal (|b (n j) ^ 2 * T j - c| * M.form t θs) =
        ‖(b (n j) ^ 2 * T j - c) * M.form t θs‖ₑ := by
      rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hform]
    rw [h3]
    refine le_of_eq_of_le ?_ (eNorm_add_le _ _)
    congr 1
    ring
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_left h1 _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hj.le).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  exact hδ.le

 
theorem tendstoInDistribution_inner (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ContinuousWithinAt (M.form t) Θ θs) {n : ℕ → ℕ}
    {ϑ : ℕ → F} (hn : Tendsto n atTop atTop) (hϑ : Tendsto ϑ atTop (𝓝 θs)) (hmem : ∀ j, ϑ j ∈ Θ) :
    TendstoInDistribution
      (fun j y => b (n j) * ⟪t, M.limit (laterSteps α (n j)) (ϑ j) y - ϑ j⟫) atTop id
      (fun j => M.resampling (laterSteps α (n j)) (ϑ j))
      (gaussianReal 0 (c * M.form t θs).toNNReal) := by
  have hw : ((c * M.form t θs).toNNReal : ℝ) = c * M.form t θs :=
    Real.coe_toNNReal _ (mul_nonneg hb.nonneg (M.form_nonneg t θs))
  have hsum (j : ℕ) := sum_laterSteps_sq_le hb.summable (n j)
  obtain ⟨R, hR⟩ := hϑ.norm.bddAbove_range
  refine tendstoInDistribution_of_lindeberg
    (A := fun j y => ∑' k, b (n j) ^ 2 * laterSteps α (n j) k ^ 2 *
      M.form t (M.path (laterSteps α (n j)) (ϑ j) k y))
    (fun j => h.differenceRow (hs.later (n j)) (hmem j) (hsum j) (b (n j)) t) (fun j => ?_)
    (fun j => ?_) (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [h.ae_tendsto_path (hs.later (n j)) (hmem j) (hsum j)] with y hy
    simp only [sum_updates]
    exact (((innerSL ℝ t).continuous.tendsto _).comp (hy.sub_const (ϑ j))).const_mul (b (n j))
  · filter_upwards [ae_all_iff.2 fun k => h.predVar_eq (hs.later (n j)) (hmem j) (hsum j) (b (n j))
      t k, h.ae_summable_predVar (hs.later (n j)) (hmem j) (hsum j) (b (n j)) t] with y h1 h2
    exact h2.hasSum.tendsto_sum_nat.congr fun m => Finset.sum_congr rfl fun k _ => (h1 k).symm
  · have h1 := ENNReal.Tendsto.div_const (h.tendsto_lintegral_predVar hs hb hc hn hϑ hmem)
      (b := ENNReal.ofReal ε) (Or.inr (ENNReal.ofReal_pos.2 hε).ne')
    rw [ENNReal.zero_div] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun j => ?_
    have hm : AEMeasurable (fun y => ∑' k, b (n j) ^ 2 * laterSteps α (n j) k ^ 2 *
        M.form t (M.path (laterSteps α (n j)) (ϑ j) k y))
          (M.resampling (laterSteps α (n j)) (ϑ j)) := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun m y => ∑ k ∈ Finset.range m,
        b (n j) ^ 2 * laterSteps α (n j) k ^ 2 *
          M.form t (M.path (laterSteps α (n j)) (ϑ j) k y)) (fun m => ?_) ?_
      · exact (Finset.measurable_fun_sum _ fun k _ => ((M.stronglyMeasurable_form t).measurable.comp
          (M.measurable_path _ _ k)).const_mul _).aemeasurable
      · filter_upwards [h.ae_summable_predVar (hs.later (n j)) (hmem j) (hsum j) (b (n j)) t]
          with y h2
        exact h2.hasSum.tendsto_sum_nat
    refine le_trans (measure_mono fun y hy => ?_) (meas_ge_le_lintegral_div
      (hm.sub_const (c * M.form t θs)).eNorm (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top)
    simp only [Set.mem_ofPred_eq, hw] at hy ⊢
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hy
  · set K : ℝ := (ε ^ 2)⁻¹ * ‖t‖ ^ 4 * gradientBound B C (∑' k, α k ^ 2) R with hK
    have h1 : Tendsto (fun j => K * (|b (n j)| * ⨆ k, α (n j + k)) ^ 2 *
        (b (n j) ^ 2 * ∑' k, laterSteps α (n j) k ^ 2)) atTop (𝓝 0) := by
      have h2 := (((hb.negligible.comp hn).pow 2).const_mul K).mul (hb.variance.comp hn)
      simpa [laterSteps] using h2
    have h3 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun j => ?_
    exact h.lindebergSum_le (hs.later (n j)) (hmem j) (hR ⟨j, rfl⟩) (hsum j)
      (fun k => (abs_of_nonneg (hα _)).trans_le (laterSteps_le_iSup hb.summable (n j) k)) hε
        (b (n j)) t




theorem tendsto_directionPosterior (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ContinuousWithinAt (M.form t) Θ θs) :
    Tendsto (fun p : ℕ × F => ((M.directionPosterior (laterSteps α p.1) t p.2).map
      fun x => b p.1 * (x - ⟪t, p.2⟫)).toProbabilityMeasure) (atTop ×ˢ 𝓝[Θ] θs)
        (𝓝 (gaussianReal 0 (c * M.form t θs).toNNReal).toProbabilityMeasure) := by
  refine tendsto_joint_of_seq (g := fun n θ => ((M.directionPosterior (laterSteps α n) t θ).map
    fun x => b n * (x - ⟪t, θ⟫)).toProbabilityMeasure) fun n ϑ hn hϑ hmem => ?_
  have h1 := (h.tendstoInDistribution_inner hs hα hb hc hn hϑ hmem).tendsto
  simp only [Measure.map_id] at h1
  refine h1.congr fun j => ?_
  exact Subtype.ext (M.directionPosterior_map _ _ _ _).symm

 
theorem _root_.CovarianceLoss.ParametricLimit.GradientModel.charFun_rescaledPosterior
    (M : GradientModel F E) (a : ℕ → ℝ) (b : ℝ) (θ t : F) :
    charFun (M.rescaledPosterior a b θ : Measure F) t =
      charFun ((M.resampling a θ).map fun y => b * ⟪t, M.limit a θ y - θ⟫) 1 := by
  have h1 : (M.rescaledPosterior a b θ : Measure F) =
      (M.resampling a θ).map fun y => b • (M.limit a θ y - θ) := by
    change (M.posterior a θ).map _ = _
    rw [M.posterior_apply, Measure.map_map (by fun_prop) (M.measurable_limit a θ)]
    rfl
  rw [h1, charFun_map_eq_charFun_map_inner_one (Y := fun y => b • (M.limit a θ y - θ))
    (((M.measurable_limit a θ).sub_const θ).const_smul b).aemeasurable]
  congr 2
  ext y
  rw [real_inner_smul_left, real_inner_comm]




theorem tendsto_rescaledPosterior_seq (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ∀ t, ContinuousWithinAt (M.form t) Θ θs)
    {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ)) {n : ℕ → ℕ}
    {ϑ : ℕ → F} (hn : Tendsto n atTop atTop) (hϑ : Tendsto ϑ atTop (𝓝 θs)) (hmem : ∀ j, ϑ j ∈ Θ) :
    Tendsto (fun j => M.rescaledPosterior (laterSteps α (n j)) (b (n j)) (ϑ j)) atTop (𝓝 G) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 := (h.tendstoInDistribution_inner hs hα hb (hc t) hn hϑ hmem).tendsto_charFun (t := 1)
  have h2 : charFun ((gaussianReal 0 (c * M.form t θs).toNNReal).map id) 1 =
      charFun (G : Measure F) t := by
    rw [Measure.map_id, hG t, charFun_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg hb.nonneg (M.form_nonneg t θs))]
    push_cast
    congr 1
    ring
  rw [h2] at h1
  exact h1.congr fun j => (M.charFun_rescaledPosterior _ _ _ t).symm



theorem tendsto_rescaledPosterior (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ∀ t, ContinuousWithinAt (M.form t) Θ θs)
    {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ)) :
    Tendsto (fun p : ℕ × F => M.rescaledPosterior (laterSteps α p.1) (b p.1) p.2)
      (atTop ×ˢ 𝓝[Θ] θs) (𝓝 G) :=
  tendsto_joint_of_seq (g := fun n θ => M.rescaledPosterior (laterSteps α n) (b n) θ)
    fun _ _ hn hϑ hmem => h.tendsto_rescaledPosterior_seq hs hα hb hc hG hn hϑ hmem

 
theorem tendsto_rescaledPosterior_of_tendsto (h : M.IsRegular Θ B C) (hs : M.Stays Θ α)
    (hα : ∀ n, 0 ≤ α n) (hb : IsScale α b c) (hc : ∀ t, ContinuousWithinAt (M.form t) Θ θs)
    {G : ProbabilityMeasure F}
    (hG : ∀ t, charFun (G : Measure F) t = (Real.exp (-(c * M.form t θs / 2)) : ℂ)) {ϑ : ℕ → F}
    (hϑ : Tendsto ϑ atTop (𝓝[Θ] θs)) :
    Tendsto (fun n => M.rescaledPosterior (laterSteps α n) (b n) (ϑ n)) atTop (𝓝 G) := by
  have h1 : Tendsto (fun n => (n, ϑ n)) atTop (atTop ×ˢ 𝓝[Θ] θs) := tendsto_id.prodMk hϑ
  simpa only [Function.comp_def] using (h.tendsto_rescaledPosterior hs hα hb hc hG).comp h1

end IsRegular

end GradientModel

end CovarianceLoss.ParametricLimit
