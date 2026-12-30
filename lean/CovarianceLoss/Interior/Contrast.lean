import CovarianceLoss.Interior.Contiguity
import CovarianceLoss.Interior.VanishingDisplacement












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Statistics

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]



theorem convergesInProbability_of_sqrt_mul {X Y : ∀ n, (Fin n → E) → ℝ} {c C : ℝ}
    (hY : BoundedInProbability P fun n x => √n * Y n x)
    (h : ∀ n x, |X n x - c| ≤ C * |Y n x|) : ConvergesInProbability P X c := by
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm]
  intro ε hε
  rw [← ENNReal.tendsto_toReal_zero_iff fun n => measure_ne_top _ _]
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n =>
    hu.trans_le ENNReal.toReal_nonneg, fun u hu => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hY.exists_nonneg (half_pos hu)
  set D := max C 1 with hD
  have hD0 : 0 < D := lt_max_of_lt_right one_pos
  have h1 : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  filter_upwards [hM, h1.eventually_gt_atTop (D * M)] with n hn h2
  refine ((measureReal_mono fun ω hω => ?_).trans hn).trans_lt (half_lt_self hu)
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
  rw [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 : ε ≤ D * |Y n (samplePrefix n ω)| := (hω.trans (h n _)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
  have h4 : D * M < D * (√(n : ℝ) * |Y n (samplePrefix n ω)|) := by
    calc D * M < ε * √(n : ℝ) := h2
      _ ≤ D * |Y n (samplePrefix n ω)| * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h4 hD0.le

end Statistics

section Finite

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
  {a : ℝ} {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P]



theorem converges_opinion_integral
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) (g : E → ℝ) :
    ConvergesInProbability P (fun n x => ∫ y, g y ∂(R.opinion n x)) (∫ y, g y ∂P) := by
  refine convergesInProbability_of_sqrt_mul (C := ∑ y, |g y|) ht fun n x => ?_
  rw [integral_eq_sum_massVec, integral_eq_sum_massVec, ← sum_sub_distrib, abs_norm, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [smul_eq_mul, smul_eq_mul, ← sub_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := PiLp.norm_apply_le (R.stateVec n x - massVec P) y
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at h1

 
theorem converges_opinion_variance
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) (f : E → ℝ) :
    ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P] := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun y => |f y|).bddAbove
  exact converges_variance_of_moments (measurable_of_countable f) (fun y => hB ⟨y, rfl⟩)
    (converges_opinion_integral ht f) (converges_opinion_integral ht fun y => f y ^ 2)

variable [Nonempty E]



theorem windowContiguity_of_bounded (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y})
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) {τ : ℝ}
    (hτ : 1 ≤ τ) : WindowContiguity R P τ := by
  intro A hA h
  have hA' (n : ℕ) : ∃ S : Set (Fin ⌊τ * n⌋₊ → E),
      MeasurableSet S ∧ samplePrefix ⌊τ * n⌋₊ ⁻¹' S = A n := hA n
  choose S hS hSA using hA'
  have h1 (μ : Measure (ℕ → E)) (n : ℕ) :
      ∫ ω, (S n).indicator (fun _ => (1 : ℝ)) (samplePrefix ⌊τ * n⌋₊ ω) ∂μ = (μ (A n)).toReal := by
    have h2 : (fun ω : ℕ → E => (S n).indicator (fun _ => (1 : ℝ)) (samplePrefix ⌊τ * n⌋₊ ω)) =
        (A n).indicator fun _ => (1 : ℝ) := by
      rw [← hSA n]
      rfl
    rw [h2, integral_indicator_const _ ((prefixFiltration E).le _ _ (hA n)), smul_eq_mul, mul_one,
      measureReal_def]
  have h3 := window_tendsto_iff (F := fun n => (S n).indicator fun _ => (1 : ℝ)) (b := 1) ha hP hτ
    ht (fun n z => Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    fun n z => Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
  simp only [h1] at h3
  rw [← ENNReal.tendsto_toReal_zero_iff fun n => measure_ne_top _ _] at h ⊢
  exact h3.2 h

 
theorem futureLoss_vanishes_of_centering (ha : 0 < a) (hP : ∀ y, 0 < P.real {y})
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) (f : E → ℝ)
    (hc : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0) :
    ConvergesInProbability P (R.futureLoss f) 0 := by
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y => |f y|
  have hf : StronglyMeasurable f := .of_discrete
  rw [convergesInProbability_iff] at hc
  have h1 := tendsto_featureLoss_of_centering (R := R) (Φ := f) (B := |f y₀|) ha.le hf
    (abs_nonneg _) hy₀ hc fun τ hτ => windowContiguity_of_bounded ha.le hP ht hτ.le
  refine h1.mono (Eventually.of_forall fun n x => ENNReal.ofReal_le_ofReal ?_)
  have h2 := R.futureLoss_inner_le ha.le hf hy₀ (1 : ℝ) n x
  have h3 : (fun y => ⟪(1 : ℝ), f y⟫) = f := by
    ext y
    simp
  rw [h3, norm_one, one_pow, one_mul] at h2
  rw [sub_zero, sub_zero, abs_of_nonneg (R.terminalBounds ha hf.measurable hy₀ n x).loss_nonneg]
  exact h2.trans (le_abs_self _)







theorem contrast_calibration (ha : 0 < a) (hP : ∀ y, 0 < P.real {y})
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) (f : E → ℝ)
    (hv : 0 < Var[f; P])
    (hc : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0) :
    ConvergesInProbability P (R.futureLoss f) 0 ∧
      (VanishesInProbability P fun n x => wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x)
        (gaussianReal 0 Var[f; P].toNNReal)) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
        {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop
        (𝓝 (ENNReal.ofReal (1 - α))) := by
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y => |f y|
  have hf : Measurable f := measurable_of_countable f
  have hV := converges_opinion_variance ht f
  have hΩ := futureLoss_vanishes_of_centering ha hP ht f hc
  exact ⟨hΩ, (R.futureLoss_vanishes_iff ha hf hy₀ hV).1 hΩ,
    fun α hα => R.tendsto_coverage ha hf hy₀ hv hV hΩ hc hα⟩

end Finite

end CovarianceLoss.Interior
