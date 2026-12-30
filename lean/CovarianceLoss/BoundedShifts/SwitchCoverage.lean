import CovarianceLoss.BoundedShifts.SwitchLimit
import CovarianceLoss.ClippedQuantile
import CovarianceLoss.GaussianInterval.DistinctCoverage











namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule (polyaRule abs_le_one_of_sq_eq_one)
open CovarianceLoss.GaussianInterval.Clipped (clippedNormal clipped_quantile clipped_endpoints)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

section Inner

variable {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {μ : ∀ n, Measure (𝒳 n)}





theorem tendsto_measure_between_of_inner {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
    {X L U : ∀ n, 𝒳 n → ℝ} {H : ∀ n, Set (𝒳 n)} {l u l' u' r s : ℝ}
    (hX : ∀ s t : ℝ, Tendsto (fun n => μ n {x | X n x ∈ Icc s t}) atTop (𝓝 (γ (Icc s t))))
    (hin : ∀ᶠ n in atTop, ∀ᵐ x ∂(μ n), x ∈ H n → X n x ∈ Icc r s)
    (hr : l ≤ r) (hr' : l' < r) (hs : s ≤ u) (hs' : s < u')
    (hL : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x | x ∉ H n ∧ η ≤ |L n x - l|}) atTop (𝓝 0))
    (hU : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x | x ∉ H n ∧ η ≤ |U n x - u|}) atTop (𝓝 0))
    (hL' : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {x | x ∈ H n ∧ η ≤ |L n x - l'|}) atTop (𝓝 0))
    (hU' : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => μ n {x | x ∈ H n ∧ η ≤ |U n x - u'|}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {x | X n x ∈ Icc (L n x) (U n x)}) atTop (𝓝 (γ (Icc l u))) := by
  classical
  have hsub {V : ∀ n, 𝒳 n → ℝ} {v : ℝ} (h : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => μ n {x | x ∉ H n ∧ η ≤ |V n x - v|}) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
      Tendsto (fun n => μ n {x | η ≤ |(if x ∈ H n then v else V n x) - v|}) atTop (𝓝 0) := by
    refine (h η hη).congr fun n => ?_
    congr 1
    ext x
    by_cases hx : x ∈ H n
    · simp only [mem_ofPred_eq, hx, not_true_eq_false, false_and, ite_true, sub_self, abs_zero,
        not_le.2 hη]
    · simp only [mem_ofPred_eq, hx, not_false_eq_true, true_and, ite_false]
  have h0 := tendsto_measure_between hX (hsub hL) (hsub hU)
  have h1 : Tendsto (fun n => μ n {x | x ∈ H n ∧ r - l' ≤ |L n x - l'|} +
      μ n {x | x ∈ H n ∧ u' - s ≤ |U n x - u'|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hL' _ (sub_pos.2 hr')).add (hU' _ (sub_pos.2 hs'))
  have h2 := ENNReal.Tendsto.sub h0 h1 (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h0 ?_ ?_
  · filter_upwards [hin] with n hn
    refine tsub_le_iff_right.2 (le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _))))
    filter_upwards [hn] with x hx hx0
    by_cases hH : x ∈ H n
    · by_cases h3 : r - l' ≤ |L n x - l'|
      · exact Or.inr (Or.inl ⟨hH, h3⟩)
      by_cases h4 : u' - s ≤ |U n x - u'|
      · exact Or.inr (Or.inr ⟨hH, h4⟩)
      rw [not_le, abs_lt] at h3 h4
      have h5 := hx hH
      exact Or.inl ⟨by linarith [h5.1, h3.2], by linarith [h5.2, h4.1]⟩
    · change X n x ∈ Icc (if x ∈ H n then l else L n x) (if x ∈ H n then u else U n x) at hx0
      rw [ite_eq_right hH, ite_eq_right hH] at hx0
      exact Or.inl hx0
  · filter_upwards [hin] with n hn
    refine measure_mono_ae ?_
    filter_upwards [hn] with x hx hx0
    by_cases hH : x ∈ H n
    · rw [ite_eq_left hH, ite_eq_left hH]
      exact ⟨hr.trans (hx hH).1, (hx hH).2.trans hs⟩
    · rw [ite_eq_right hH, ite_eq_right hH]
      exact hx0

end Inner

section Scaled

variable {E : Type u} [MeasurableSpace E] {P : Measure E} {f : E → ℝ}

 
theorem coverageProb_eq_scaled (κ : ∀ n, Kernel (Fin n → E) ℝ) [∀ n, IsMarkovKernel (κ n)] {n : ℕ}
    (hn : 0 < n) (h : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    coverageProb P f κ n h α = (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
      √n * (∫ y, f y ∂(localTilt P (score P f) n h) - ∫ y, y ∂(κ n x)) ∈
        Icc (lawQuantile (centredErrorLaw κ n x) (α / 2))
          (lawQuantile (centredErrorLaw κ n x) (1 - α / 2))} := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hn' : 0 < √(n : ℝ) := by positivity
  rw [coverageProb]
  congr 1
  ext x
  simp only [equalTailed, mem_ofPred_eq, mem_Icc, centredErrorLaw]
  rw [lawQuantile_rescale _ hn' _ h1, lawQuantile_rescale _ hn' _ h2, mul_le_mul_iff_right₀ hn',
    mul_le_mul_iff_right₀ hn', sub_le_sub_iff_right, sub_le_sub_iff_right]

end Scaled

section Centred

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} {g : E → ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
def centred (g : E → ℝ) (ρ : ℝ) (n : ℕ) : Set (Fin n → E) :=
  {x | |√n * (polyaRule Q₀ ha).predictiveMean g n x| ≤ ρ}

theorem measurableSet_centred (hg : Measurable g) (ρ : ℝ) (n : ℕ) :
    MeasurableSet (centred Q₀ ha g ρ n) :=
  measurableSet_le (continuous_abs.measurable.comp
    (((polyaRule Q₀ ha).measurable_predictiveMean hg n).const_mul _)) measurable_const

end Centred

section Coverage

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]



theorem quantile_tilt_of_mem {R : HarmonicRule E a}
    (hR : ∀ n (x : Fin n → E), Function.Injective x →
      R.opinion n x = (polyaRule Q₀ ha).opinion n x)
    (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
    {H : Set (Σ n, Fin n → E)} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw g) p.1 p.2) ν)
        (distinctHistories (R.predictiveMean g) ⊓ 𝓟 H) (𝓝 0))
    (h : ℝ) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt (lawQuantile ν) p)
    (hq : lawQuantile ν p = q) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
      {x | (⟨n, x⟩ : Σ n, Fin n → E) ∈ H ∧
        η ≤ |lawQuantile (centredErrorLaw (R.terminalLaw g) n x) p - q|}) atTop (𝓝 0) := by
  have := R.isMarkovKernel_terminalLaw hg
  have hw : Tendsto (fun p : Σ n, Fin n → E =>
      (centredErrorLaw (R.terminalLaw g) p.1 p.2).toProbabilityMeasure)
      (distinctHistories (R.predictiveMean g) ⊓ 𝓟 H) (𝓝 ν.toProbabilityMeasure) := by
    refine tendsto_of_seq_tendsto fun s hs => ?_
    exact tendsto_weak_of_wassersteinTwo (hW.comp hs)
  have hQ := tendsto_lawQuantile_of_continuousAt hw hp hc
  have hE := eventually_inf_principal.1 (hQ.eventually (Metric.ball_mem_nhds _ hη))
  refine (tendsto_measure_of_eventually hE (X := fun n (x : Fin n → E) => x)
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
    (fun n => ae_injective_pi _ n) fun η hη =>
      DistinctLimits.mean_tilt Q₀ ha R hR hg hg1 hP h hη).congr fun n => ?_
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, Classical.not_imp, not_lt, Real.dist_eq, ← hq]
  rfl

variable [MeasurableEq E] {A : HarmonicRule E a}
  (hA : ∀ n (x : Fin n → E), Function.Injective x →
    A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)

include hP hg1 in



theorem tendsto_coverageProb_switch {c ρ : ℝ} (hc : 0 ≤ c)
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) (clippedNormal c))
        (distinctHistories (A.predictiveMean g)) (𝓝 0))
    {h : ℝ} (hh : |h| + ρ < c) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb P g ((switchRule A (polyaRule Q₀ ha) hA
      (measurableSet_centred Q₀ ha hg ρ)).terminalLaw g) n h α) atTop
        (𝓝 (ENNReal.ofReal (1 - α))) := by
  set S := switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ) with hSdef
  have hS : ∀ n (x : Fin n → E), Function.Injective x →
      S.opinion n x = (polyaRule Q₀ ha).opinion n x :=
    switchRule_opinion_eq_polyaRule Q₀ ha hA _
  have hmk := S.isMarkovKernel_terminalLaw hg
  have hb := abs_le_one_of_sq_eq_one hg1
  have hV : Var[g; P] = 1 := HarmonicRule.variance_of_sq_eq_one hg hg1 hP
  have hna := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  obtain ⟨hmass, hz⟩ := gaussianReal_Icc_normalQuantile hα
  have hz' : normalQuantile (α / 2) = -normalQuantile (1 - α / 2) := by
    rw [normalQuantile_one_sub h1.1 h1.2, neg_neg]
  have hsamp := DistinctLimits.sampling_tilt Q₀ ha S hS hg hg1 hP h
  have hout := tendsto_wassersteinTwo_switch_inactive Q₀ ha hA
    (measurableSet_centred Q₀ ha hg ρ) hg hg1
  have hin := tendsto_wassersteinTwo_switch_active Q₀ ha hA
    (measurableSet_centred Q₀ ha hg ρ) hg hg1 hW
  have hnorm {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
      lawQuantile (gaussianReal 0 1) p = normalQuantile p ∧
        ContinuousAt (lawQuantile (gaussianReal 0 1)) p := by
    have h3 := stdCDF_normalQuantile hp.1 hp.2
    refine lawQuantile_eq_and_continuousAt _ hp (fun y hy => ?_) fun y hy => ?_
    · rw [← cdf_eq_real]
      exact (strictMono_stdCDF hy).trans_eq h3
    · rw [← cdf_eq_real]
      exact h3.symm.trans_lt (strictMono_stdCDF hy)
  have hoL := quantile_tilt_of_mem Q₀ ha hS hg hg1 hP hout h h1 (hnorm h1).2
    ((hnorm h1).1.trans hz')
  have hoU := quantile_tilt_of_mem Q₀ ha hS hg hg1 hP hout h h2 (hnorm h2).2 (hnorm h2).1
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  obtain ⟨hcl, hcr⟩ := clipped_endpoints hc hu
  rw [centralQuantile, show (1 - (1 - α)) / 2 = α / 2 by ring,
    show (1 + (1 - α)) / 2 = 1 - α / 2 by ring] at hcl
  rw [centralQuantile, show (1 + (1 - α)) / 2 = 1 - α / 2 by ring] at hcr
  have hiL := quantile_tilt_of_mem Q₀ ha hS hg hg1 hP hin h h1 (clipped_quantile hc h1).2 hcl
  have hiU := quantile_tilt_of_mem Q₀ ha hS hg hg1 hP hin h h2 (clipped_quantile hc h2).2 hcr
  rw [← hmass]
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun n hn =>
    (coverageProb_eq_scaled (S.terminalLaw g) hn h hα).symm) ?_
  rcases le_or_gt (normalQuantile (1 - α / 2)) c with hzc | hzc
  · rw [min_eq_left hzc] at hiL hiU
    have hall {p v : ℝ} (hi : ∀ η : ℝ, 0 < η →
        Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
          {x | (⟨n, x⟩ : Σ n, Fin n → E) ∈ {p : Σ n, Fin n → E | p.2 ∈ centred Q₀ ha g ρ p.1} ∧
            η ≤ |lawQuantile (centredErrorLaw (S.terminalLaw g) n x) p - v|}) atTop (𝓝 0))
        (ho : ∀ η : ℝ, 0 < η →
        Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
          {x | (⟨n, x⟩ : Σ n, Fin n → E) ∈ {p : Σ n, Fin n → E | p.2 ∉ centred Q₀ ha g ρ p.1} ∧
            η ≤ |lawQuantile (centredErrorLaw (S.terminalLaw g) n x) p - v|}) atTop (𝓝 0))
        (η : ℝ) (hη : 0 < η) :
        Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
          {x | η ≤ |lawQuantile (centredErrorLaw (S.terminalLaw g) n x) p - v|}) atTop (𝓝 0) := by
      have h3 := (hi η hη).add (ho η hη)
      rw [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le) fun n => ?_
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases hG : x ∈ centred Q₀ ha g ρ n
      exacts [Or.inl ⟨hG, hx⟩, Or.inr ⟨hG, hx⟩]
    exact tendsto_measure_between hsamp (hall hiL hoL) (hall hiU hoU)
  · rw [min_eq_right hzc.le] at hiL hiU
    refine tendsto_measure_between_of_inner (H := fun n => centred Q₀ ha g ρ n)
      (r := -(|h| + ρ)) (s := |h| + ρ) hsamp ?_ (by linarith) (by linarith) (by linarith) hh
      hoL hoU hiL hiU
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈h ^ 2 * (2 * 1 / √Var[g; P]) ^ 2⌉₊]
      with n hn hn1
    filter_upwards [ae_injective_pi (localTilt P (score P g) n h) n] with x hi hx
    have hs : √(n : ℝ) ≠ 0 := by positivity
    have h3 : √n * (∫ y, g y ∂(localTilt P (score P g) n h) - ∫ y, y ∂(S.terminalLaw g n x)) =
        h - √n * (polyaRule Q₀ ha).predictiveMean g n x := by
      rw [integral_localTilt hg hb (hV ▸ one_pos) (Nat.ceil_le.1 hn1),
        S.integral_terminalLaw ha hg hb, hS n x hi, hP, hV, HarmonicRule.predictiveMean,
        Real.sqrt_one, mul_one, zero_add, mul_sub]
      field_simp
    have hx' : |√n * (polyaRule Q₀ ha).predictiveMean g n x| ≤ ρ := hx
    have h4 : |h - √n * (polyaRule Q₀ ha).predictiveMean g n x| ≤ |h| + ρ :=
      (abs_sub _ _).trans (by linarith)
    rw [h3]
    exact abs_le.1 h4

end Coverage

end CovarianceLoss.BoundedShifts
