import CovarianceLoss.GaussianInterval.CeilingConditions
import CovarianceLoss.GaussianInterval.HighLevelConverse
















namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Tail



theorem abs_central_endpoints_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {G u : ℝ} (hG : 0 < G)
    (h : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≤ ENNReal.ofReal (G ^ 2)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    |lawQuantile ν ((1 + u) / 2)| ≤ √2 * G / √(1 - u) ∧
      |lawQuantile ν ((1 - u) / 2)| ≤ √2 * G / √(1 - u) := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have hM : 0 < √2 * G / √(1 - u) := by positivity
  have hC : G ^ 2 / (√2 * G / √(1 - u)) ^ 2 = (1 - u) / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt zero_le_two]
    field_simp
  exact ⟨abs_lawQuantile_le (sq_nonneg G) h hM ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (by rw [hC]; linarith [hu.1]) (by rw [hC]; linarith),
    abs_lawQuantile_le (sq_nonneg G) h hM ⟨by linarith [hu.2], by linarith [hu.1]⟩
      (by rw [hC]) (by rw [hC]; linarith [hu.1])⟩

variable {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {P : ∀ n, Measure (𝒳 n)}
  [∀ n, IsProbabilityMeasure (P n)] {Y : ∀ n, 𝒳 n → ℝ} {μ : ∀ n, 𝒳 n → Measure ℝ}
  [∀ n x, IsProbabilityMeasure (μ n x)]



theorem limsup_measure_abs_gt_le (hY : ∀ n, Measurable (Y n)) {G u : ℝ} (hG : 0 < G)
    (hμ : ∀ n x, ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ n x) ≤ ENNReal.ofReal (G ^ 2))
    (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcov : ENNReal.ofReal u ≤ liminf (fun n =>
      P n {x | |Y n x + lawMidpoint (μ n x) u - 0| ≤ lawHalfWidth (μ n x) u}) atTop) :
    limsup (fun n => P n {x | √2 * G / √(1 - u) < |Y n x|}) atTop ≤ ENNReal.ofReal (1 - u) := by
  have hle : ∀ n, P n {x | √2 * G / √(1 - u) < |Y n x|} ≤
      1 - P n {x | |Y n x + lawMidpoint (μ n x) u - 0| ≤ lawHalfWidth (μ n x) u} := fun n => by
    refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
    have hm : MeasurableSet {x | √2 * G / √(1 - u) < |Y n x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY n))
    rw [← measure_union (disjoint_left.2 fun x hx hx' => ?_) hm]
    · exact prob_le_one
    · have h1 := abs_central_endpoints_le hG (hμ n x) hu
      exact absurd (abs_le_of_cover_zero h1.1 h1.2 hx) (not_le.2 hx')
  calc limsup (fun n => P n {x | √2 * G / √(1 - u) < |Y n x|}) atTop
      ≤ limsup (fun n => 1 -
          P n {x | |Y n x + lawMidpoint (μ n x) u - 0| ≤ lawHalfWidth (μ n x) u}) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = 1 - liminf (fun n =>
          P n {x | |Y n x + lawMidpoint (μ n x) u - 0| ≤ lawHalfWidth (μ n x) u}) atTop :=
        ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top
    _ ≤ 1 - ENNReal.ofReal u := tsub_le_tsub_left hcov 1
    _ = ENNReal.ofReal (1 - u) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hu.1.le]

end Tail

section Mean

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0}




theorem converges_mean_of_high_levels
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} {α₀ : ℝ}
    (hD : D ⊆ Ioo 0 1) (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (hdense : Ioo 0 α₀ ⊆ closure D)
    (hcov : LocalCoverage P f κ D) :
    ConvergesInProbability P (fun n x => ∫ z, z ∂(κ n x)) (∫ y, f y ∂P) := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hall := hcov.of_dense_below hD hα₀.2.le hdense
  have hu₀ : 1 - α₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα₀.2], by linarith [hα₀.1]⟩
  have hYm : ∀ n, Measurable fun x : Fin n → E =>
      √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) := fun n =>
    ((measurable_kernel_mean (κ n)).sub_const _).const_mul _
  have htight := isTightMeasureSet_of_high_level_cover (P := fun n => Measure.pi fun _ : Fin n => P)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] κ hK) hu₀ hYm fun u hu => by
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
      have h1 := hall 0 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sub_sub_cancel] at h1
      refine h1.trans (le_of_eq (liminf_congr ?_))
      filter_upwards [eventually_gt_atTop 0] with n hpos
      have h2 := coverage_event_eq hK hf hB hv hpos (h := 0) (by simp) hu'
      simp only [localTilt_zero] at h2
      simp only [coverageProb, localTilt_zero]
      rw [h2]
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨C, hC, hCη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight η hη
  obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
  have hgrow : Tendsto (fun n : ℕ => √(n : ℝ) / √Var[f; P] * ε) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hs).atTop_mul_const
      hε
  filter_upwards [hgrow.eventually_gt_atTop M] with n hn
  have hset : MeasurableSet {x : Fin n → E | ε ≤ ‖∫ z, z ∂(κ n x) - ∫ y, f y ∂P‖} :=
    measurableSet_le measurable_const ((measurable_kernel_mean (κ n)).sub_const _).norm
  have h1 : (Measure.infinitePi fun _ : ℕ => P)
      {ω | ε ≤ ‖∫ z, z ∂(κ n (samplePrefix n ω)) - ∫ y, f y ∂P‖} =
      (Measure.pi fun _ : Fin n => P) {x | ε ≤ ‖∫ z, z ∂(κ n x) - ∫ y, f y ∂P‖} :=
    measure_samplePrefix P hset
  rw [h1]
  refine le_trans ?_ (hCη _ ⟨n, rfl⟩)
  rw [Measure.map_apply (hYm n) hC.measurableSet.compl]
  refine measure_mono fun x hx hx' => ?_
  have h2 := hM _ hx'
  have h3 : 0 ≤ √(n : ℝ) / √Var[f; P] := by positivity
  rw [norm_mul, Real.norm_of_nonneg h3] at h2
  exact absurd (hn.trans_le (mul_le_mul_of_nonneg_left hx h3)) (not_lt.mpr h2)

end Mean

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]



theorem exists_undercovering_level (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P])
    (hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P]))
    (hfail : ¬(ConvergesInProbability P
          (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss f) 0 ∧
        ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])) {α₀ : ℝ}
    (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ u ∈ Ioo (1 - α₀) 1, ∃ h : ℝ,
      liminf (fun n => coverageProb P f (R.terminalLaw f) n h (1 - u)) atTop <
        ENNReal.ofReal u := by
  by_contra hcon
  push Not at hcon
  refine hfail (((R.local_coverage_converse_high_levels ha hf hB hv (D := Ioo 0 α₀)
    (Ioo_subset_Ioo_right hα₀.2.le) hα₀.1 subset_closure hceil).out 1 4).1 fun h α hα => ?_)
  have h1 := hcon (1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩ h
  rwa [sub_sub_cancel] at h1





theorem local_coverage_converse_event_high_levels (ha : 0 < a) {A : Set E} (hA : MeasurableSet A)
    (h0 : P A ≠ 0) (h1 : P A ≠ 1) {D : Set ℝ} {α₀ : ℝ} (hD : D ⊆ Ioo 0 1) (hα₀ : 0 < α₀)
    (hdense : Ioo 0 α₀ ⊆ closure D) :
    List.TFAE [
      LocalCoverage P (A.indicator fun _ => (1 : ℝ))
        (R.terminalLaw (A.indicator fun _ => (1 : ℝ))) D,
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw (A.indicator fun _ => (1 : ℝ)))
          (A.indicator fun _ => (1 : ℝ)) n x)
        (gaussianReal 0 Var[A.indicator fun _ => (1 : ℝ); P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw (A.indicator fun _ => (1 : ℝ)))
          (A.indicator fun _ => (1 : ℝ)) n x)
        (empiricalErrorLaw (bootstrapKernel (measurable_event hA))
          (A.indicator fun _ => (1 : ℝ)) n x),
      ConvergesInProbability P (fun n x => √n *
          ((R.opinion n x).real A - empMean (A.indicator fun _ => (1 : ℝ)) n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss (A.indicator fun _ => (1 : ℝ))) 0] := by
  have hall := R.local_coverage_converse_event (P := P) ha hA h0 h1 (D := Ioo 0 1) subset_rfl
    subset_closure
  tfae_have 1 → 2 := fun hcov => by
    have hf := measurable_event hA
    have hB := abs_event_le A
    have hv := variance_event_pos hA h0 h1
    have : ∀ n, IsMarkovKernel (R.terminalLaw (A.indicator fun _ => (1 : ℝ)) n) :=
      R.isMarkovKernel_terminalLaw hf
    have hK := fourth_moment_le_of_terminalBounds fun n x => R.terminalBounds ha hf hB n x
    have hmin : min α₀ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hα₀ one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
    have h2 := converges_mean_of_high_levels hK hf hB hv hD hmin
      ((Ioo_subset_Ioo_right (min_le_left _ _)).trans hdense) hcov
    simp only [R.integral_terminalLaw ha hf hB] at h2
    exact ((R.local_coverage_converse_high_levels ha hf hB hv hD hα₀ hdense
      (ceiling_of_converges (converges_variance_event hA h2))).out 1 2).1 hcov
  tfae_have 2 → 1 := fun h2 => by
    have h3 : LocalCoverage P (A.indicator fun _ => (1 : ℝ))
        (R.terminalLaw (A.indicator fun _ => (1 : ℝ))) (Ioo 0 1) := (hall.out 2 1).1 h2
    exact fun h α hα => h3 h α (hD hα)
  tfae_have 2 ↔ 3 := hall.out 2 3
  tfae_have 2 ↔ 4 := hall.out 2 4
  tfae_finish

end Rule

end CovarianceLoss.NormalCompletion
