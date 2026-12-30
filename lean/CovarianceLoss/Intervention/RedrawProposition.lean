import CovarianceLoss.Intervention.RedrawBoundary














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

 
theorem tendsto_div_of_tendsto_div_sqrt {m : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0) := by
  have h := hc.mul (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt n.cast_nonneg, ← div_eq_mul_inv]

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ P : Measure E}
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [NullSingletonClass Q₀]
  [NullSingletonClass P] {f : E → ℝ} {B a : ℝ} {u : ℕ → ℝ} {φ : ℕ → ℕ}
  (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
  (hmn : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0))
  (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)

include hmn hf hB

omit [NullSingletonClass P] in
 
theorem redraw_tendsto_wassersteinTwo :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((redrawRule Q₀ ha.le h0 h1).terminalLaw f) n (samplePrefix n ω))
        (gaussianReal 0 Var[f; P].toNNReal)) atTop (𝓝 0)) ∧
    VanishesInProbability P fun n x => wassersteinTwo
      (centredErrorLaw ((redrawRule Q₀ ha.le h0 h1).terminalLaw f) n x)
        (gaussianReal 0 Var[f; P].toNNReal) :=
  (redrawMixture Q₀ ha.le h0 h1).vanishes_wassersteinTwo ha (withinBudget_redraw Q₀ ha.le h0 h1)
    hmn hf hB

omit [Nonempty E] in


theorem redraw_tendstoInDistribution {c : ℝ}
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop (𝓝 c)) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal (c * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P)) Var[f; P].toNNReal) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n
        (samplePrefix n ω)) - ∫ y, f y ∂P)) atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P)
          ν := by
  set b := c * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) with hb
  have h2 := gaussianReal_sub_const hZ b
  rw [sub_self] at h2
  have h3 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) (ω : ℕ → E) =>
      √n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω))) atTop fun _ => b := by
    refine tendstoInMeasure_iff_norm.2 fun η hη => ?_
    refine tendsto_measure_centering (φ := id) ha h0 h1 hmn hf hB tendsto_id ?_ hη
    rw [hb, mul_comm]
    exact hc.const_mul _
  refine TendstoInDistribution.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    ((tendstoInDistribution_empMean hf (memLp_two_of_abs_le hf hB)
      h2).add_of_tendstoInMeasure_const h3 fun n => ?_)
  · simp only [Pi.add_apply]
    ring
  · simp
  · exact ((((redrawRule Q₀ ha.le h0 h1).measurable_integral_opinion hf n).comp
      (measurable_samplePrefix n)).sub ((measurable_empMean hf n).comp
        (measurable_samplePrefix n))).const_mul _ |>.aemeasurable

variable (hσ : 0 < Var[f; P]) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

include hσ hα




theorem redraw_tendsto_coverage (hφ : Tendsto φ atTop atTop) {b : ℝ}
    (hb : Tendsto (fun k => (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) *
      ((∑ i ∈ range (φ k), u i) / √(φ k))) atTop (𝓝 b)) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f (φ k) (samplePrefix (φ k) ω)) α})
        atTop (𝓝 (gaussianReal (b / √Var[f; P]) 1
          (Set.Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) :=
  tendsto_coverage_of_shift _ ha hf hB hσ
    (redraw_tendsto_wassersteinTwo ha h0 h1 hmn hf hB).2 hφ
    (fun _ hη => tendsto_measure_centering ha h0 h1 hmn hf hB hφ hb hη) hα



theorem redraw_tendsto_coverage_zero (hφ : Tendsto φ atTop atTop)
    (hb : Tendsto (fun k => |∫ y, f y ∂Q₀ - ∫ y, f y ∂P| *
      ((∑ i ∈ range (φ k), u i) / √(φ k))) atTop atTop) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f (φ k) (samplePrefix (φ k) ω)) α})
        atTop (𝓝 0) :=
  tendsto_coverage_zero_of_escape _ ha hf hB hσ
    (redraw_tendsto_wassersteinTwo ha h0 h1 hmn hf hB).2 hφ
    (tendsto_measure_escape ha h0 h1 hmn hf hB hφ hb) hα



theorem redraw_tendsto_coverage_iff (hβ : ∫ y, f y ∂Q₀ ≠ ∫ y, f y ∂P) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n (samplePrefix n ω)) α}) atTop
        (𝓝 (ENNReal.ofReal (1 - α))) ↔
    Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop (𝓝 0) := by
  have hβ0 : ∫ y, f y ∂Q₀ - ∫ y, f y ∂P ≠ 0 := sub_ne_zero.2 hβ
  constructor
  · intro h
    refine tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨L, ψ, hψ, hL⟩ := CompactSpace.tendsto_subseq
      fun k => ENNReal.ofReal ((∑ i ∈ range (φ k), u i) / √(φ k))
    have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
    have hr (k : ℕ) : 0 ≤ (∑ i ∈ range (φ k), u i) / √(φ k) :=
      div_nonneg (sum_nonneg fun i _ => h0 i) (Real.sqrt_nonneg _)
    refine ⟨ψ, ?_⟩
    rcases eq_or_ne L ∞ with rfl | hLt
    · have h2 : Tendsto (fun k => (∑ i ∈ range (φ (ψ k)), u i) / √(φ (ψ k))) atTop atTop :=
        ENNReal.tendsto_ofReal_nhds_top.1 hL
      have h3 := redraw_tendsto_coverage_zero (Q₀ := Q₀) ha h0 h1 hmn hf hB hσ hα hφψ
        (h2.const_mul_atTop (abs_pos.2 hβ0))
      have h4 := tendsto_nhds_unique (h.comp hφψ) h3
      rw [ENNReal.ofReal_eq_zero] at h4
      linarith [hα.2]
    · have h2 : Tendsto (fun k => (∑ i ∈ range (φ (ψ k)), u i) / √(φ (ψ k))) atTop
          (𝓝 L.toReal) := by
        refine ((ENNReal.tendsto_toReal hLt).comp hL).congr fun k => ?_
        exact ENNReal.toReal_ofReal (hr _)
      have h3 := redraw_tendsto_coverage (Q₀ := Q₀) ha h0 h1 hmn hf hB hσ hα hφψ
        (h2.const_mul (∫ y, f y ∂Q₀ - ∫ y, f y ∂P))
      have h4 := tendsto_nhds_unique (h.comp hφψ) h3
      by_cases hL0 : L.toReal = 0
      · rwa [hL0] at h2
      · exact absurd h4.symm (gaussianReal_Icc_normalQuantile_lt hα
          (div_ne_zero (mul_ne_zero hβ0 hL0) (Real.sqrt_pos.2 hσ).ne')).ne
  · intro h
    have h2 := redraw_tendsto_coverage (Q₀ := Q₀) ha h0 h1 hmn hf hB hσ hα tendsto_id
      (h.const_mul (∫ y, f y ∂Q₀ - ∫ y, f y ∂P))
    rwa [mul_zero, zero_div, (gaussianReal_Icc_normalQuantile hα).1] at h2







theorem redraw_budget_boundary :
    (∀ n x, (redrawStep Q₀ u n).sectR x ∘ₘ (redrawRule Q₀ ha.le h0 h1).opinion n x =
      (redrawRule Q₀ ha.le h0 h1).opinion n x) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((redrawRule Q₀ ha.le h0 h1).terminalLaw f) n (samplePrefix n ω))
        (gaussianReal 0 Var[f; P].toNNReal)) atTop (𝓝 0)) ∧
    (∀ c β : ℝ, β = ∫ y, f y ∂Q₀ - ∫ y, f y ∂P →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop (𝓝 c) →
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0
          h1).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (gaussianReal (c * β) Var[f; P].toNNReal) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
          equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n (samplePrefix n ω)) α}) atTop
        (𝓝 (ENNReal.ofReal (stdCDF (normalQuantile (1 - α / 2) - c * β / √Var[f; P]) -
          stdCDF (-normalQuantile (1 - α / 2) - c * β / √Var[f; P])))) ∧
      (c * β ≠ 0 → stdCDF (normalQuantile (1 - α / 2) - c * β / √Var[f; P]) -
        stdCDF (-normalQuantile (1 - α / 2) - c * β / √Var[f; P]) < 1 - α)) ∧
    (∫ y, f y ∂Q₀ ≠ ∫ y, f y ∂P →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop atTop →
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
        equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n (samplePrefix n ω)) α}) atTop
          (𝓝 0)) := by
  refine ⟨(redrawRule Q₀ ha.le h0 h1).invariant,
    (redraw_tendsto_wassersteinTwo ha h0 h1 hmn hf hB).1, ?_, fun hβ hc => ?_⟩
  · rintro c β rfl hc
    have hz0 := (gaussianReal_Icc_normalQuantile hα).2
    have h2 (d : ℝ) : gaussianReal d 1 (Set.Icc (-normalQuantile (1 - α / 2))
        (normalQuantile (1 - α / 2))) = ENNReal.ofReal (stdCDF (normalQuantile (1 - α / 2) - d) -
          stdCDF (-normalQuantile (1 - α / 2) - d)) := by
      rw [← ofReal_measureReal (measure_ne_top _ _),
        gaussianReal_real_Icc d one_ne_zero (by linarith)]
      simp
    refine ⟨redraw_tendstoInDistribution ha h0 h1 hmn hf hB hc HasLaw.id, ?_, fun hne => ?_⟩
    · rw [← h2, mul_comm c]
      exact redraw_tendsto_coverage (Q₀ := Q₀) ha h0 h1 hmn hf hB hσ hα tendsto_id
        (hc.const_mul (∫ y, f y ∂Q₀ - ∫ y, f y ∂P))
    · have h3 := gaussianReal_Icc_normalQuantile_lt hα
        (div_ne_zero hne (Real.sqrt_pos.2 hσ).ne')
      rw [h2] at h3
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hα.2])).1 h3
  · exact redraw_tendsto_coverage_zero (Q₀ := Q₀) ha h0 h1 hmn hf hB hσ hα tendsto_id
      (hc.const_mul_atTop (abs_pos.2 (sub_ne_zero.2 hβ)))

end CovarianceLoss.Intervention
