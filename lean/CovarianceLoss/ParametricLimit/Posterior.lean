import CovarianceLoss.ParametricLimit.Moments
import CovarianceLoss.MartingaleArray.ArrayLimit















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

namespace GradientModel

section Definitions

variable {F E : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] (M : GradientModel F E) (a : ℕ → ℝ)

 
noncomputable def limit (θ : F) (y : ℕ → E) : F := limUnder atTop fun k => M.path a θ k y

theorem measurable_limit_uncurry : Measurable fun q : F × (ℕ → E) => M.limit a q.1 q.2 := by
  have := FiniteDimensional.completeSpace ℝ F
  exact (StronglyMeasurable.limUnder fun k =>
    (M.measurable_path_uncurry a k).stronglyMeasurable).measurable

@[fun_prop]
theorem measurable_limit (θ : F) : Measurable (M.limit a θ) :=
  (M.measurable_limit_uncurry a).comp measurable_prodMk_left

variable [StandardBorelSpace E] [Nonempty E]



noncomputable def posterior : Kernel F F :=
  (Kernel.id ×ₖ M.resampling a).map fun q => M.limit a q.1 q.2

instance : IsMarkovKernel (M.posterior a) :=
  Kernel.IsMarkovKernel.map _ (M.measurable_limit_uncurry a)

theorem posterior_apply (θ : F) :
    M.posterior a θ = (M.resampling a θ).map (M.limit a θ) := by
  rw [posterior, Kernel.map_apply _ (M.measurable_limit_uncurry a), Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_map (M.measurable_limit_uncurry a)
      measurable_prodMk_left]
  rfl

end Definitions

variable {F E : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [MeasurableSpace E]



noncomputable def form (M : GradientModel F E) (t θ : F) : ℝ :=
  ∫ y, ⟪t, M.gradient (θ, y)⟫ ^ 2 ∂(M.law θ)

theorem form_nonneg (M : GradientModel F E) (t θ : F) : 0 ≤ M.form t θ :=
  integral_nonneg fun _ => sq_nonneg _

variable [BorelSpace F] [FiniteDimensional ℝ F] {M : GradientModel F E} {Θ : Set F} {B C S R : ℝ}
  {a : ℕ → ℝ} {θ : F}

omit [FiniteDimensional ℝ F] in
theorem measurable_inner_gradient (M : GradientModel F E) (t : F) :
    Measurable fun q : F × E => ⟪t, M.gradient q⟫ :=
  (innerSL ℝ t).continuous.measurable.comp M.measurable_gradient

omit [FiniteDimensional ℝ F] in
theorem stronglyMeasurable_form (M : GradientModel F E) (t : F) : StronglyMeasurable (M.form t) :=
  (((M.measurable_inner_gradient t).pow_const 2).stronglyMeasurable).integral_kernel_prod_right'
    (κ := M.law)

namespace IsRegular

variable [StandardBorelSpace E] [Nonempty E]

theorem memLp_gradient_path (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (k : ℕ) :
    MemLp (fun y => M.gradient (M.path a θ k y, y k)) 2 (M.resampling a θ) :=
  memLp_two_of_fourth
    (M.measurable_gradient.comp (M.measurable_path_next a θ k)).aestronglyMeasurable
    (h.lintegral_gradient_le hs hθ le_rfl ha k)

 
theorem differenceRow (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (b : ℝ) (t : F) :
    DifferenceRow (M.resampling a θ) (futureFiltration E θ)
      fun k y => b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫ where
  adapted k := by
    have h1 : StronglyMeasurable[futureFiltration E θ (k + 1)] (M.path a θ (k + 1)) :=
      M.stronglyMeasurable_path a θ (k + 1)
    have h2 : Measurable[futureFiltration E θ (k + 1)] fun y : ℕ → E => (M.path a θ k y, y k) :=
      ((M.stronglyMeasurable_path a θ k).mono
        ((futureFiltration E θ).mono k.le_succ)).measurable.prodMk
          ((measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp
            (Measurable.of_comap_le (le_rfl : _ ≤ futureFiltration E θ (k + 1)))))
    exact (((M.measurable_inner_gradient t).comp h2).const_mul (b * a k)).stronglyMeasurable
  memLp k := ((h.memLp_gradient_path hs hθ ha k).const_inner t).const_mul (b * a k)
  centred k := by
    have h1 := M.condExp_step a θ k (g := fun q => b * a k * ⟪t, M.gradient q⟫)
      ((M.measurable_inner_gradient t).const_mul _).stronglyMeasurable
      (((h.memLp_gradient_path hs hθ ha k).const_inner t).const_mul (b * a k)
        |>.integrable one_le_two)
    have := FiniteDimensional.completeSpace ℝ F
    filter_upwards [h1, h.ae_path_mem hs hθ k] with y hy hm
    rw [hy, integral_const_mul, integral_inner ((h.memLp_gradient hm).integrable one_le_two),
      h.mean_zero _ hm, inner_zero_right, mul_zero, Pi.zero_apply]

omit [BorelSpace F] [FiniteDimensional ℝ F] [StandardBorelSpace E] [Nonempty E] in
 
theorem sum_updates (b : ℝ) (t : F) (m : ℕ) (y : ℕ → E) :
    ∑ k ∈ Finset.range m, b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫ =
      b * ⟪t, M.path a θ m y - θ⟫ := by
  induction m with
  | zero => simp [path_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, path_succ, add_sub_right_comm, inner_add_right, inner_smul_right]
    ring

 
theorem ae_exists_tendsto_inner (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (t : F) :
    ∀ᵐ y ∂(M.resampling a θ), ∃ c, Tendsto (fun k => ⟪t, M.path a θ k y⟫) atTop (𝓝 c) := by
  have hu (k : ℕ) : AEStronglyMeasurable (fun y => ⟪t, M.path a θ k y⟫) (M.resampling a θ) :=
    ((innerSL ℝ t).continuous.measurable.comp (M.measurable_path a θ k)).aestronglyMeasurable
  have hb (k : ℕ) : eLpNorm (fun y => ⟪t, M.path a θ k y⟫) 1 (M.resampling a θ) ≤
      ‖t‖ₑ * ENNReal.ofReal (pathBound B C S ‖θ‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hu k)]
    refine (lintegral_mono fun y => ?_).trans ((lintegral_const_mul' _ _ eNorm_ne_top).trans_le
      (mul_le_mul_right (h.lintegral_path_le_bound hs hθ le_rfl ha k) _))
    have h1 : ‖M.path a θ k y‖ₑ ≤ 1 + ‖M.path a θ k y‖ₑ ^ 4 := by
      rcases le_total ‖M.path a θ k y‖ₑ 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  have hf : ‖t‖ₑ * ENNReal.ofReal (pathBound B C S ‖θ‖) < ∞ :=
    ENNReal.mul_lt_top eNorm_lt_top ENNReal.ofReal_lt_top
  have hm : Martingale (fun k y => ⟪t, M.path a θ k y⟫) (futureFiltration E θ)
      (M.resampling a θ) := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun k => ?_) (fun k => ?_) fun k => ?_
    · exact (innerSL ℝ t).continuous.comp_stronglyMeasurable (M.stronglyMeasurable_path a θ k)
    · exact memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
        ((hb k).trans_lt hf))
    · have h1 : (fun y => ⟪t, M.path a θ (k + 1) y⟫) - (fun y => ⟪t, M.path a θ k y⟫) =
          fun y => 1 * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫ := by
        ext y
        simp only [Pi.sub_apply, path_succ, inner_add_right, inner_smul_right, add_sub_cancel_left,
          one_mul]
      rw [h1]
      exact (h.differenceRow hs hθ ha 1 t).centred k
  exact hm.submartingale.exists_ae_tendsto_of_bdd ((iSup_le hb).trans_lt hf)

 
theorem ae_tendsto_path (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) :
    ∀ᵐ y ∂(M.resampling a θ), Tendsto (fun k => M.path a θ k y) atTop (𝓝 (M.limit a θ y)) := by
  let e := stdOrthonormalBasis ℝ F
  filter_upwards [ae_all_iff.2 fun i => h.ae_exists_tendsto_inner hs hθ ha (e i)] with y hy
  choose c hc using hy
  have h1 : Tendsto (fun k => ∑ i, ⟪e i, M.path a θ k y⟫ • e i) atTop (𝓝 (∑ i, c i • e i)) :=
    tendsto_finsetSum _ fun i _ => (hc i).smul_const (e i)
  simp only [e.sum_repr'] at h1
  exact tendsto_nhds_limUnder ⟨_, h1⟩

 
theorem lintegral_limit_sub_sq_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) :
    ∫⁻ y, ‖M.limit a θ y - θ‖ₑ ^ 2 ∂(M.resampling a θ) ≤
      ENNReal.ofReal ((1 + gradientBound B C S R) * ∑' j, a j ^ 2) := by
  have hK : 0 ≤ 1 + gradientBound B C S R := add_nonneg zero_le_one (h.gradientBound_nonneg S R)
  have hsum : Summable fun j => a j ^ 2 := summable_of_sum_range_le (fun j => sq_nonneg _) ha
  have h1 : ∫⁻ y, ‖M.limit a θ y - θ‖ₑ ^ 2 ∂(M.resampling a θ) ≤
      ∫⁻ y, liminf (fun k => ‖M.path a θ k y - θ‖ₑ ^ 2) atTop ∂(M.resampling a θ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.ae_tendsto_path hs hθ ha] with y hy
    have h2 : Tendsto (fun k => ‖M.path a θ k y - θ‖ₑ ^ 2) atTop
        (𝓝 (‖M.limit a θ y - θ‖ₑ ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp
        (hy.sub_const θ))
    exact h2.liminf_eq.ge
  refine h1.trans ((lintegral_liminf_le fun k =>
    ((M.measurable_path a θ k).sub_const θ).eNorm.pow_const 2).trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
  obtain ⟨k, hk⟩ := hc.exists
  refine hk.trans ((h.lintegral_path_sub_sq_le hs hθ hR ha k).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun j _ => sq_nonneg _) hK

 
theorem predVar_eq (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (b : ℝ) (t : F) (k : ℕ) :
    (M.resampling a θ)[fun y => (b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫) ^ 2 |
      futureFiltration E θ k] =ᵐ[M.resampling a θ]
        fun y => b ^ 2 * a k ^ 2 * M.form t (M.path a θ k y) := by
  have h1 := M.condExp_step a θ k (g := fun q => (b * a k * ⟪t, M.gradient q⟫) ^ 2)
    (((M.measurable_inner_gradient t).const_mul _).pow_const 2).stronglyMeasurable
    ((h.differenceRow hs hθ ha b t).memLp k).integrable_sq
  filter_upwards [h1] with y hy
  rw [hy, form, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

end IsRegular

end GradientModel

end CovarianceLoss.ParametricLimit
