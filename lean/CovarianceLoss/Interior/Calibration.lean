import CovarianceLoss.Interior.Tracking













namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Sums

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem tendstoInMeasure_sum {X : ι → ℕ → Ω → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop 0) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, X i n ω) atTop 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp [hε.ne']
  | insert i s hi ih =>
    simp only [sum_insert hi]
    refine tendstoInMeasure_of_norm_le_add (c := fun _ => 0) tendsto_const_nhds
      (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))
      (Eventually.of_forall fun n ω => ?_)
    rw [zero_add]
    exact norm_add_le _ _

end Sums

section Contrasts

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
 
theorem converges_sqrt_mul_norm_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : ∀ n, (Fin n → E) → F} : ConvergesInProbability P (fun n x => √n * ‖Y n x‖) 0 ↔
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n • Y n (samplePrefix n ω)) atTop 0 := by
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm, tendstoInMeasure_iff_norm]
  simp only [Pi.zero_apply, sub_zero, norm_smul, norm_mul, norm_norm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [MeasurableSpace E] in
theorem inner_empiricalMean (Φ : E → H) (ℓ : H) (n : ℕ) (x : Fin n → E) :
    ⟪ℓ, empiricalMean Φ n x⟫ = empMean (fun y => ⟪ℓ, Φ y⟫) n x := by
  rw [empiricalMean, inner_smul_right, inner_sum]
  rfl

variable {a : ℝ} {R : HarmonicRule E a} [CompleteSpace H] {Φ : E → H} {B : ℝ}

omit [IsProbabilityMeasure P] in


theorem converges_centering_inner (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) (ℓ : H) :
    ConvergesInProbability P (fun n x => √n * (∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n x) -
      empMean (fun y => ⟪ℓ, Φ y⟫) n x)) 0 := by
  rw [convergesInProbability_iff]
  refine tendstoInMeasure_of_norm_le_mul_add (D := ‖ℓ‖) (c := fun _ => 0) tendsto_const_nhds hc
    (Eventually.of_forall fun n ω => ?_)
  have h1 := integral_inner (𝕜 := ℝ)
    (integrable_of_norm_le hΦ hB (R.opinion n (samplePrefix n ω))) ℓ
  rw [h1, ← inner_empiricalMean, ← inner_sub_right, ← real_inner_smul_right, add_zero]
  exact norm_inner_le_norm _ _

end Contrasts

variable {E : Type u} [MeasurableSpace E] [Fintype E] [DecidableEq E] [MeasurableSingletonClass E]
  {a : ℝ} {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P]

section Coordinates

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem inner_coordinate (f : E → ℝ) (y : E) : ⟪WithLp.toLp 2 f, coordinate E y⟫ = f y := by
  simp [coordinate, EuclideanSpace.inner_single_right]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem empiricalVec_apply (n : ℕ) (x : Fin n → E) (y : E) :
    empiricalVec n x y = empMean (({y} : Set E).indicator fun _ => (1 : ℝ)) n x := by
  have h1 := inner_empiricalMean (coordinate E) (EuclideanSpace.single y (1 : ℝ)) n x
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h1
  refine h1.trans (congrArg (fun g => empMean g n x) (funext fun z => ?_))
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, coordinate_apply, Matrix.one_apply]
  simp [Set.indicator_apply]

omit [MeasurableSingletonClass E] in
theorem norm_stateVec_sub_empiricalVec_le (n : ℕ) (x : Fin n → E) :
    ‖R.stateVec n x - empiricalVec n x‖ ≤ ∑ y, |(R.opinion n x).real {y} -
      empMean (({y} : Set E).indicator fun _ => (1 : ℝ)) n x| := by
  have h1 : R.stateVec n x - empiricalVec n x = ∑ y,
      EuclideanSpace.single y ((R.opinion n x).real {y} -
        empMean (({y} : Set E).indicator fun _ => (1 : ℝ)) n x) := by
    ext z
    simp [empiricalVec_apply, Finset.sum_apply, Pi.single_apply, R.stateVec_apply]
  rw [h1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => le_of_eq ?_)
  simp

omit [IsProbabilityMeasure P] in
 
theorem converges_tracking_iff : ConvergesInProbability P
      (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0 ↔
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, coordinate E y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean (coordinate E) n (samplePrefix n ω))) atTop 0 := by
  simp only [integral_coordinate]
  exact converges_sqrt_mul_norm_iff

theorem boundedInProbability_empiricalVec [Nonempty E] :
    BoundedInProbability P fun n x => √n * ‖empiricalVec n x - massVec P‖ := by
  have h1 := boundedInProbability_empiricalMean (P := P) (Φ := coordinate E) .of_discrete
    fun y => (norm_coordinate y).le
  rwa [integral_coordinate] at h1

omit [IsProbabilityMeasure P] [Fintype E] [DecidableEq E] [MeasurableSingletonClass E] in
theorem boundedInProbability_triangle {F : Type*} [NormedAddCommGroup F] [IsProbabilityMeasure P]
    {u v w : ∀ n, (Fin n → E) → F}
    (h1 : BoundedInProbability P fun n x => √n * ‖u n x - v n x‖)
    (h2 : BoundedInProbability P fun n x => √n * ‖v n x - w n x‖) :
    BoundedInProbability P fun n x => √n * ‖u n x - w n x‖ := by
  refine h1.of_le_add h2 (c := 0) (Eventually.of_forall fun n x => ?_)
  rw [add_zero, abs_mul, abs_mul, abs_mul, abs_norm, abs_norm, abs_norm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (abs_nonneg _)

 
theorem boundedInProbability_of_tracking [Nonempty E]
    (hc : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) :
    BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖ :=
  boundedInProbability_triangle hc boundedInProbability_empiricalVec

omit [IsProbabilityMeasure P] in
 
theorem converges_contrast_of_tracking
    (hc : ConvergesInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0)
    (f : E → ℝ) : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 := by
  have h1 := converges_centering_inner (R := R) (P := P) (Φ := coordinate E) .of_discrete
    (fun y => (norm_coordinate y).le) (converges_tracking_iff.1 hc) (WithLp.toLp 2 f)
  simpa only [inner_coordinate] using h1

end Coordinates

section Gaps

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [Nonempty E]

omit [IsProbabilityMeasure P] in
 
theorem average_kernelGap_iff_diagonalGap :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) atTop 0 ↔
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ range n, diagonalGap R i (samplePrefix i ω)) atTop 0 := by
  have hK (n : ℕ) (ω : ℕ → E) :
      0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => kernelGap_nonneg R i _)
  have hU (n : ℕ) (ω : ℕ → E) :
      0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, diagonalGap R i (samplePrefix i ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => diagonalGap_nonneg R i _)
  constructor
  · intro h
    refine tendstoInMeasure_of_forall_le fun ε hε => ⟨_, ε⁻¹, h, Eventually.of_forall fun n ω => ?_⟩
    rw [abs_of_nonneg (hK n ω), abs_of_nonneg (hU n ω)]
    have h1 (i : ℕ) : diagonalGap R i (samplePrefix i ω) ≤
        ε⁻¹ * kernelGap R i (samplePrefix i ω) + ε := by
      have h2 := diagonalGap_sq_le R i (samplePrefix i ω)
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
      refine le_trans ?_ (add_le_add h3 le_rfl)
      rw [← sub_nonneg]
      have h4 : ε⁻¹ * diagonalGap R i (samplePrefix i ω) ^ 2 + ε -
          diagonalGap R i (samplePrefix i ω) =
          ε⁻¹ * ((diagonalGap R i (samplePrefix i ω) - ε / 2) ^ 2 + 3 / 4 * ε ^ 2) := by
        field_simp
        ring
      rw [h4]
      positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hε.le]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      calc (n : ℝ)⁻¹ * ∑ i ∈ range n, diagonalGap R i (samplePrefix i ω)
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, (ε⁻¹ * kernelGap R i (samplePrefix i ω) + ε) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h1 i) (by positivity)
        _ = ε⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) + ε := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_add,
              ← mul_assoc (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn', one_mul]
            ring
  · intro h
    refine tendstoInMeasure_of_norm_le_mul_add (D := 2 * Fintype.card E) (c := fun _ => 0)
      tendsto_const_nhds h (Eventually.of_forall fun n ω => ?_)
    rw [Real.norm_of_nonneg (hK n ω), Real.norm_of_nonneg (hU n ω), add_zero, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun i _ => kernelGap_le_linear R i _

end Gaps

section Equivalence

variable [Nontrivial E]

omit [DecidableEq E] [Fintype E] in
theorem measure_singleton_ne_one (hP : ∀ y, 0 < P.real {y}) (y : E) : P {y} ≠ 1 := by
  obtain ⟨z, hz⟩ := exists_ne y
  intro h
  have h1 : P.real {y} = 1 := by rw [measureReal_def, h, ENNReal.toReal_one]
  have h2 := measureReal_union (μ := P) (Set.disjoint_singleton.mpr hz.symm)
    (measurableSet_singleton z)
  have h3 : P.real ({y} ∪ {z}) ≤ 1 := measureReal_le_one
  linarith [hP z]

omit [DecidableEq E] [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P]
  [Nontrivial E] in
theorem measure_singleton_ne_zero (hP : ∀ y, 0 < P.real {y}) (y : E) : P {y} ≠ 0 := by
  intro h
  have h1 := hP y
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  exact lt_irrefl _ h1









theorem calibration_tfae (ha : 0 < a) (hP : ∀ y, 0 < P.real {y}) {D : Set ℝ}
    (hD : D ⊆ Set.Ioo 0 1) (hdense : Set.Ioo 0 1 ⊆ closure D) :
    List.TFAE [
      ∀ y : E, LocalCoverage P (({y} : Set E).indicator fun _ => (1 : ℝ))
        (R.terminalLaw (({y} : Set E).indicator fun _ => (1 : ℝ))) D,
      ConvergesInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0,
      BoundedInProbability P (fun n x => √n * ‖R.stateVec n x - massVec P‖) ∧
        TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
          (n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) atTop 0,
      BoundedInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) ∧
        TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
          (n : ℝ)⁻¹ * ∑ i ∈ range n, diagonalGap R i (samplePrefix i ω)) atTop 0] := by
  have hev (y : E) := R.local_coverage_converse_event (P := P) ha (measurableSet_singleton y)
    (measure_singleton_ne_zero hP y) (measure_singleton_ne_one hP y) hD hdense
  tfae_have 1 → 2 := by
    intro h
    rw [convergesInProbability_iff]
    have h0 (y : E) : ConvergesInProbability P (fun n x => √n * ((R.opinion n x).real {y} -
          empMean (({y} : Set E).indicator fun _ => (1 : ℝ)) n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss (({y} : Set E).indicator fun _ => (1 : ℝ))) 0 :=
      ((hev y).out 1 4).1 (h y)
    have h1 (y : E) : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
        √n * |(R.opinion n (samplePrefix n ω)).real {y} - empMean (({y} : Set E).indicator
          fun _ => (1 : ℝ)) n (samplePrefix n ω)|) atTop 0 := by
      refine tendstoInMeasure_of_norm_le_mul_add (D := 1) (c := fun _ => 0) tendsto_const_nhds
        (convergesInProbability_iff.1 (h0 y).1) (Eventually.of_forall fun n ω => le_of_eq ?_)
      rw [one_mul, add_zero, norm_mul, norm_mul, Real.norm_eq_abs |_|, abs_abs, Real.norm_eq_abs
        (_ - _)]
    refine tendstoInMeasure_of_norm_le_mul_add (D := 1) (c := fun _ => 0) tendsto_const_nhds
      (tendstoInMeasure_sum univ fun y _ => h1 y) (Eventually.of_forall fun n ω => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
      (sum_nonneg fun y _ => by positivity), one_mul, add_zero, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_stateVec_sub_empiricalVec_le n _) (Real.sqrt_nonneg _)
  tfae_have 2 → 1 := by
    intro h y
    have ht := boundedInProbability_of_tracking (boundedInProbability_of_converges h)
    have h1 := converges_contrast_of_tracking h (({y} : Set E).indicator fun _ => (1 : ℝ))
    have h2 : ConvergesInProbability P (fun n x => √n * ((R.opinion n x).real {y} -
          empMean (({y} : Set E).indicator fun _ => (1 : ℝ)) n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss (({y} : Set E).indicator fun _ => (1 : ℝ))) 0 := by
      refine ⟨?_, futureLoss_vanishes_of_centering ha hP ht _ h1⟩
      simpa only [integral_event (measurableSet_singleton y)] using h1
    exact ((hev y).out 1 4).2 h2
  tfae_have 2 → 3 := by
    intro h
    have ht := boundedInProbability_of_tracking (boundedInProbability_of_converges h)
    refine ⟨ht, (tendstoInMeasure_zero_iff_integral (C := 2 * Fintype.card E) (fun n => ?_)
      (fun n ω => ?_) fun n ω => ?_).2 ?_⟩
    · exact ((Finset.measurable_fun_sum _ fun i _ => (measurable_kernelGap i).comp
        (measurable_samplePrefix i)).const_mul _).aestronglyMeasurable
    · exact mul_nonneg (by positivity) (sum_nonneg fun i _ => kernelGap_nonneg R i _)
    · have h1 := sum_le_card_nsmul (range n) (fun i => kernelGap R i (samplePrefix i ω)) _
        fun i _ => kernelGap_le_card R i _
      rw [card_range, nsmul_eq_mul] at h1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rwa [inv_mul_le_iff₀ (by exact_mod_cast hn)]
    · simp only [integral_const_mul, integral_finsetSum _ fun i _ => integrable_kernelGap _ i]
      exact tendsto_average_kernelGap ha.le hP ht (converges_tracking_iff.1 h)
  tfae_have 3 → 2 := fun h =>
    converges_tracking_iff.2 (centering_of_average_kernelGap ha.le h.1 h.2)
  tfae_have 3 → 4 := by
    rintro ⟨h1, h2⟩
    refine ⟨boundedInProbability_triangle h1 ?_, average_kernelGap_iff_diagonalGap.1 h2⟩
    simpa only [norm_sub_rev] using boundedInProbability_empiricalVec (P := P)
  tfae_have 4 → 3 := fun h =>
    ⟨boundedInProbability_of_tracking h.1, average_kernelGap_iff_diagonalGap.2 h.2⟩
  tfae_finish

end Equivalence

section Conclusions

variable [Nonempty E]



theorem average_kernelGap_of_tracking (ha : 0 < a) (hP : ∀ y, 0 < P.real {y})
    (h : ConvergesInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      ∫ ω, kernelGap R i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P))
      atTop (𝓝 0) :=
  tendsto_average_kernelGap ha.le hP
    (boundedInProbability_of_tracking (boundedInProbability_of_converges h))
    (converges_tracking_iff.1 h)



theorem featureLoss_vanishes_of_tracking (ha : 0 < a) (hP : ∀ y, 0 < P.real {y})
    (h : ConvergesInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0) :
    ConvergesInProbability P (R.featureLoss (coordinate E)) 0 :=
  tendsto_featureLoss_of_centering ha.le .of_discrete zero_le_one
    (fun y => (norm_coordinate y).le) (converges_tracking_iff.1 h) fun _ hτ =>
      windowContiguity_of_bounded ha.le hP
        (boundedInProbability_of_tracking (boundedInProbability_of_converges h)) hτ.le

omit [Nonempty E] [DecidableEq E] in
 
theorem variance_pos_of_nonconstant (hP : ∀ y, 0 < P.real {y}) {f : E → ℝ}
    (hf : ∃ y z, f y ≠ f z) : 0 < Var[f; P] := by
  obtain ⟨y, z, hyz⟩ := hf
  have hm : Measurable f := measurable_of_countable f
  rw [variance_eq_integral hm.aemeasurable, integral_eq_sum_massVec]
  refine lt_of_le_of_ne (sum_nonneg fun w _ => mul_nonneg measureReal_nonneg (sq_nonneg _))
    fun h0 => hyz ?_
  have h1 := (sum_eq_zero_iff_of_nonneg fun w _ =>
    mul_nonneg measureReal_nonneg (sq_nonneg _)).1 h0.symm
  have h2 (w : E) : f w = ∫ v, f v ∂P := by
    have h3 := h1 w (mem_univ w)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (hP w).ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  rw [h2 y, h2 z]







theorem contrast_of_tracking (ha : 0 < a) (hP : ∀ y, 0 < P.real {y})
    (h : ConvergesInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0)
    {f : E → ℝ} (hf : ∃ y z, f y ≠ f z) :
    (LocalCoverage P f (R.terminalLaw f) (Set.Ioo 0 1) ∧
      VanishesInProbability P fun n x =>
        ENNReal.ofReal (reportedWidth (R.terminalLaw f n x) Var[f; P] n - 1)) ∧
    (VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal)) ∧
    (VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x)
      (empiricalErrorLaw (bootstrapKernel (measurable_of_countable f)) f n x)) ∧
    (ConvergesInProbability P
        (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P (R.futureLoss f) 0 ∧
      ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P]) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ M : ℝ, Tendsto (fun n => ⨆ t ∈ Set.Icc (-M) M,
      ENNReal.ofReal |(coverageProb P f (R.terminalLaw f) n t α).toReal - (1 - α)|) atTop
      (𝓝 0) := by
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y => |f y|
  have hm : Measurable f := measurable_of_countable f
  have hv := variance_pos_of_nonconstant hP hf
  have ht := boundedInProbability_of_tracking (boundedInProbability_of_converges h)
  have hc := converges_contrast_of_tracking h f
  have hV := converges_opinion_variance ht f
  have hΩ := futureLoss_vanishes_of_centering ha hP ht f hc
  obtain ⟨hwidth, htfae⟩ := R.local_coverage_converse_ceiling ha hm hy₀ hv (Set.Subset.refl _)
    subset_closure (ceiling_of_converges hV)
  have h4 : ConvergesInProbability P
        (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P (R.futureLoss f) 0 ∧
      ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P] := ⟨hc, hΩ, hV⟩
  have h2 := (htfae.out 4 2).1 h4
  exact ⟨⟨(htfae.out 4 1).1 h4, hwidth⟩, h2, (htfae.out 4 3).1 h4, h4,
    fun α hα M => R.uniform_local_coverage hm hy₀ hv h2 hα M⟩

end Conclusions

end CovarianceLoss.Interior
