import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.SpectralCollapse.MaximalNorm
import CovarianceLoss.SpectralCollapse.RadiusMoment













namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal

universe u

section Tail

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {ℱ : Filtration ℕ m₀}
  {S : ℕ → Ω → F} {b : ℕ → ℝ}

omit [IsProbabilityMeasure μ] [CompleteSpace F] in
 
theorem boundedMartingale_shift (h : BoundedMartingale μ ℱ S b) (m : ℕ) :
    BoundedMartingale μ ⟨fun k => ℱ (m + k), fun _ _ hij => ℱ.mono (Nat.add_le_add_left hij m),
      fun k => ℱ.le (m + k)⟩ (fun k ω => S (m + k) ω - S m ω) fun k => b (m + k) where
  start := ae_of_all _ fun ω => by simp
  adapted k := (h.adapted (m + k)).sub ((h.adapted m).mono (ℱ.mono (Nat.le_add_right m k)))
  bound k := (h.bound (m + k)).mono fun ω hω => by
    rwa [sub_sub_sub_cancel_right]
  centred k := by
    simp only [sub_sub_sub_cancel_right]
    exact h.centred (m + k)

 
theorem integral_norm_sq_limit_sub_le (h : BoundedMartingale μ ℱ S b) {T : Ω → F}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k => S k ω) atTop (𝓝 (T ω))) (hb : Summable fun k => b k ^ 2)
    (m : ℕ) : ∫ ω, ‖T ω - S m ω‖ ^ 2 ∂μ ≤ ∑' k : ℕ, b (m + k) ^ 2 := by
  have hs : Summable fun k => b (m + k) ^ 2 := by
    have h1 := (summable_nat_add_iff m).2 hb
    simpa only [add_comm] using h1
  have h0 : 0 ≤ ∑' k : ℕ, b (m + k) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hm := boundedMartingale_shift h m
  have hk (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (‖S (m + k) ω - S m ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (∑' k : ℕ, b (m + k) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hm.memLp k 2).norm.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hm.second_moment_le k).trans
      (hs.sum_le_tsum _ fun _ _ => sq_nonneg _))
  have hTm : AEStronglyMeasurable T μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => h.aestronglyMeasurable k) hT
  have hl : ∫⁻ ω, ENNReal.ofReal (‖T ω - S m ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (∑' k : ℕ, b (m + k) ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal (‖T ω - S m ω‖ ^ 2) ∂μ
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (‖S (m + k) ω - S m ω‖ ^ 2)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hT] with ω hω
          have h1 : Tendsto (fun k => S (m + k) ω) atTop (𝓝 (T ω)) :=
            hω.comp ((tendsto_add_atTop_nat m).congr fun k => add_comm k m)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (((h1.sub_const (S m ω)).norm).pow 2)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (‖S (m + k) ω - S m ω‖ ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun k =>
            ((hm.memLp k 2).norm.integrable_sq.1.aemeasurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal (∑' k : ℕ, b (m + k) ^ 2) := by
          refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
          obtain ⟨k, hk'⟩ := hc.exists
          exact hk'.trans (hk k)
  have hd : AEStronglyMeasurable (fun ω => ‖T ω - S m ω‖ ^ 2) μ :=
    (hTm.sub (h.aestronglyMeasurable m)).norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hd]
  exact ENNReal.toReal_le_of_le_ofReal h0 hl

 
theorem lintegral_iSup_norm_sq_le (h : BoundedMartingale μ ℱ S b)
    (hb : Summable fun k => b k ^ 2) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (‖S k ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (4 * ∑' k : ℕ, b k ^ 2) := by
  exact h.lintegral_iSup_norm_sq_le_of_moment_le fun n =>
    (h.second_moment_le n).trans (hb.sum_le_tsum _ fun _ _ => sq_nonneg _)

end Tail

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History X E k × E) E} [∀ k, IsMarkovKernel (r k)] {s B : ℝ} {Φ : E → F}



noncomputable def pathVector (q : (k : ℕ) → Kernel (History X E k) E) (Φ : E → F) (h : X) (k : ℕ)
    (y : ℕ → E) : F :=
  ∫ z, Φ z ∂(q k (withStart h k y))

omit [∀ k, IsMarkovKernel (q k)] in
theorem pathVector_zero (h : X) (y : ℕ → E) :
    pathVector q Φ h 0 y = ∫ z, Φ z ∂(q 0 (start h)) := by
  have h1 : withStart h 0 y = start h := Prod.ext rfl (Subsingleton.elim _ _)
  rw [pathVector, h1]

theorem norm_integral_le_of_norm_le (hB : ∀ z, ‖Φ z‖ ≤ B) (p : Measure E)
    [IsProbabilityMeasure p] : ‖∫ z, Φ z ∂p‖ ≤ B :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ hB)).trans (by simp)

omit [∀ k, IsMarkovKernel (r k)] in
 
theorem pathVector_step (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) (k : ℕ) (y : ℕ → E) :
    pathVector q Φ h (k + 1) y - pathVector q Φ h k y =
      (s + k + 1)⁻¹ • (∫ z, Φ z ∂(r k (withStart h k y, y k)) - pathVector q Φ h k y) := by
  have h1 : 1 ≤ s + k + 1 := le_add_of_nonneg_left (by positivity)
  have hi (p : Measure E) [IsProbabilityMeasure p] : Integrable Φ p :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 := harmonic_feature_step (Φ := Φ) (g := (s + k + 1)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ h1) (hq.update k (withStart h k y) (y k)) (hi _) (hi _)
  rwa [← withStart_succ] at h2

 
theorem norm_pathVector_step_le (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) (k : ℕ) (y : ℕ → E) :
    ‖pathVector q Φ h (k + 1) y - pathVector q Φ h k y‖ ≤ 2 * B / (s + k + 1) := by
  have h1 : 0 < s + k + 1 := by positivity
  rw [pathVector_step hq hs hΦ hB, norm_smul, Real.norm_of_nonneg (inv_pos.2 h1).le,
    div_eq_inv_mul, two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_integral_le_of_norm_le hB _) (norm_integral_le_of_norm_le hB _))) (inv_pos.2 h1).le

omit [∀ k, IsMarkovKernel (q k)] in
theorem stronglyMeasurable_pathVector (hΦ : StronglyMeasurable Φ) (h : X) (k : ℕ) :
    StronglyMeasurable[futureFiltration E h k] (pathVector q Φ h k) :=
  (hΦ.integral_kernel (κ := q k)).comp_measurable
    (show Measurable[futureFiltration E h k] (withStart h k : (ℕ → E) → _) from
      Measurable.of_comap_le le_rfl)

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace F]



theorem boundedMartingale_pathVector (hq : HarmonicSteps q r s) (hs : 0 ≤ s)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) :
    BoundedMartingale (continuation q h) (futureFiltration E h)
      (fun k y => pathVector q Φ h k y - ∫ z, Φ z ∂(q 0 (start h)))
      fun k => 2 * B / (s + k + 1) where
  start := ae_of_all _ fun y => by rw [pathVector_zero, sub_self]
  adapted k := (stronglyMeasurable_pathVector hΦ h k).sub stronglyMeasurable_const
  bound k := ae_of_all _ fun y => by
    rw [sub_sub_sub_cancel_right]
    exact norm_pathVector_step_le hq hs hΦ hB h k y
  centred k := by
    simp only [sub_sub_sub_cancel_right]
    obtain ⟨G, hG⟩ : ∃ G : History X E k × E → F, G = fun p =>
        (s + k + 1)⁻¹ • (∫ z, Φ z ∂(r k p) - ∫ z, Φ z ∂(q k p.1)) := ⟨_, rfl⟩
    have hm : StronglyMeasurable G := by
      rw [hG]
      exact ((hΦ.integral_kernel (κ := r k)).sub
        ((hΦ.integral_kernel (κ := q k)).comp_measurable measurable_fst)).const_smul _
    have he (y : ℕ → E) : pathVector q Φ h (k + 1) y - pathVector q Φ h k y =
        G (withStart h k y, y k) := by
      rw [pathVector_step hq hs hΦ hB, hG, pathVector]
    have hi : Integrable (fun y : ℕ → E => G (withStart h k y, y k)) (continuation q h) := by
      refine Integrable.of_bound (hm.comp_measurable
        ((measurable_withStart h k).prodMk (measurable_pi_apply k))).aestronglyMeasurable
          (2 * B / (s + k + 1)) (ae_of_all _ fun y => ?_)
      rw [← he y]
      exact norm_pathVector_step_le hq hs hΦ hB h k y
    have h1 := condExp_prod_ae_eq_integral_condDistrib (measurable_withStart h k)
      (measurable_pi_apply k).aemeasurable hm hi
    have h2 := ae_of_ae_map (measurable_withStart h k).aemeasurable
      ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_withStart h k).aemeasurable
        (measurable_pi_apply k).aemeasurable).mp (continuation_draw q h k))
    refine (condExp_congr_ae (ae_of_all _ he)).trans (h1.trans ?_)
    filter_upwards [h2] with y hy
    have hΦi (p : Measure E) [IsProbabilityMeasure p] : Integrable Φ p :=
      Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
    have h3 := invariant_average (hq.invariant k (withStart h k y)) (hΦi _)
    have h4 : Integrable (fun x => ∫ z, Φ z ∂(r k (withStart h k y, x))) (q k (withStart h k y)) :=
      Integrable.of_bound ((hΦ.integral_kernel (κ := r k)).comp_measurable
        measurable_prodMk_left).aestronglyMeasurable B
          (ae_of_all _ fun x => norm_integral_le_of_norm_le hB _)
    simp only [Kernel.sectR_apply] at h3
    rw [hy, hG, Pi.zero_apply]
    simp only
    rw [integral_smul, integral_sub h4 (integrable_const _), h3, integral_const, probReal_univ,
      one_smul, sub_self, smul_zero]

 
theorem integral_norm_sq_pathVector_sub_le (hq : HarmonicSteps q r s) (hs : 0 < s)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) (k : ℕ) :
    ∫ y, ‖pathVector q Φ h k y - ∫ z, Φ z ∂(q 0 (start h))‖ ^ 2 ∂(continuation q h) ≤
      4 * B ^ 2 / s :=
  ((boundedMartingale_pathVector hq hs.le hΦ hB h).second_moment_le k).trans
    (HarmonicPath.sum_mean_bound_le hs k)

 
theorem measureReal_le_norm_pathVector_sub (hq : HarmonicSteps q r s) (hs : 0 < s)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (continuation q h).real {y | δ ≤ ‖pathVector q Φ h k y - ∫ z, Φ z ∂(q 0 (start h))‖} ≤
      4 * B ^ 2 / s / δ ^ 2 := by
  have hi := ((boundedMartingale_pathVector hq hs.le hΦ hB h).memLp k 2).norm.integrable_sq
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hi (δ ^ 2)
  have h2 : {y | δ ≤ ‖pathVector q Φ h k y - ∫ z, Φ z ∂(q 0 (start h))‖} ⊆
      {y | δ ^ 2 ≤ ‖pathVector q Φ h k y - ∫ z, Φ z ∂(q 0 (start h))‖ ^ 2} :=
    fun y hy => pow_le_pow_left₀ hδ.le hy 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h2 (measure_ne_top _ _))
    (sq_nonneg δ)).trans (h1.trans (integral_norm_sq_pathVector_sub_le hq hs hΦ hB h k))

theorem summable_sq_step (hs : 0 < s) (B : ℝ) :
    Summable fun k : ℕ => (2 * B / (s + k + 1)) ^ 2 := by
  have h1 := (SpectralCollapse.tsum_inv_sq_bounds hs).1.mul_left (4 * B ^ 2)
  refine h1.congr fun k => ?_
  rw [div_pow, div_eq_mul_inv]
  ring

theorem tsum_sq_step (s B : ℝ) : ∑' k : ℕ, (2 * B / (s + k + 1)) ^ 2 =
    4 * B ^ 2 * ∑' k : ℕ, ((s + k + 1) ^ 2)⁻¹ := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [div_pow, div_eq_mul_inv]
  ring

 
theorem lintegral_iSup_norm_sq_pathVector_le (hq : HarmonicSteps q r s) (hs : 0 < s)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) :
    ∫⁻ y, ⨆ k, ENNReal.ofReal (‖pathVector q Φ h k y - ∫ z, Φ z ∂(q 0 (start h))‖ ^ 2)
        ∂(continuation q h) ≤
      ENNReal.ofReal (16 * B ^ 2 * ∑' k : ℕ, ((s + k + 1) ^ 2)⁻¹) := by
  refine (lintegral_iSup_norm_sq_le (boundedMartingale_pathVector hq hs.le hΦ hB h)
    (summable_sq_step hs B)).trans (le_of_eq ?_)
  rw [tsum_sq_step]
  ring_nf

 
theorem integral_norm_sq_limit_sub_pathVector_le (hq : HarmonicSteps q r s) (hs : 0 < s)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ z, ‖Φ z‖ ≤ B) (h : X) {T : (ℕ → E) → F}
    (hT : ∀ᵐ y ∂(continuation q h), Tendsto (fun k => pathVector q Φ h k y) atTop (𝓝 (T y)))
    (m : ℕ) :
    ∫ y, ‖T y - pathVector q Φ h m y‖ ^ 2 ∂(continuation q h) ≤
      4 * B ^ 2 * ∑' k : ℕ, ((s + (m + k : ℕ) + 1) ^ 2)⁻¹ := by
  have h1 := integral_norm_sq_limit_sub_le (boundedMartingale_pathVector hq hs.le hΦ hB h)
    (T := fun y => T y - ∫ z, Φ z ∂(q 0 (start h))) (hT.mono fun y hy => hy.sub_const _)
    (summable_sq_step hs B) m
  simp only [sub_sub_sub_cancel_right] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [div_pow, div_eq_mul_inv]
  ring

end CovarianceLoss.ContinuationLimit
