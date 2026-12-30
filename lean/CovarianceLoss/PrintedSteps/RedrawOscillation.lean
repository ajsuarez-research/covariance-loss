import CovarianceLoss.Intervention.DriftCoverage
import CovarianceLoss.Intervention.RedrawProposition












namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

section Window

variable {α : ℝ}

 
noncomputable def windowMass (α : ℝ) (t : ℝ≥0∞) : ℝ :=
  if t = ∞ then 0 else shiftedMass α t.toReal

theorem windowMass_top (α : ℝ) : windowMass α ∞ = 0 := ite_eq_left rfl

theorem windowMass_of_ne_top {t : ℝ≥0∞} (ht : t ≠ ∞) :
    windowMass α t = shiftedMass α t.toReal := ite_eq_right ht

theorem windowMass_ofReal {t : ℝ} (ht : 0 ≤ t) :
    windowMass α (ENNReal.ofReal t) = shiftedMass α t := by
  rw [windowMass_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

theorem windowMass_zero (hα : α ∈ Set.Ioo (0 : ℝ) 1) : windowMass α 0 = 1 - α := by
  rw [windowMass_of_ne_top ENNReal.zero_ne_top, ENNReal.toReal_zero, shiftedMass_zero hα]

theorem shiftedMass_pos (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) : 0 < shiftedMass α β := by
  have hz0 := (gaussianReal_Icc_normalQuantile hα).2
  exact sub_pos.2 (strictMono_stdCDF (by linarith))

 
theorem strictAnti_windowMass (hα : α ∈ Set.Ioo (0 : ℝ) 1) : StrictAnti (windowMass α) := by
  intro s t hst
  have hs : s ≠ ∞ := (hst.trans_le le_top).ne
  rw [windowMass_of_ne_top hs]
  rcases eq_or_ne t ∞ with rfl | ht
  · rw [windowMass_top]
    exact shiftedMass_pos hα _
  · rw [windowMass_of_ne_top ht]
    exact strictAntiOn_shiftedMass hα ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ((ENNReal.toReal_lt_toReal hs ht).2 hst)

 
theorem continuous_windowMass (hα : α ∈ Set.Ioo (0 : ℝ) 1) : Continuous (windowMass α) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t ∞ with rfl | ht
  · rw [continuousAt_iff_punctured_nhds, windowMass_top]
    have h1 : Tendsto ENNReal.toReal (𝓝[≠] ∞) atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (ENNReal.ofReal_lt_top (r := b)))] with s hs hb
      exact (ENNReal.ofReal_le_iff_le_toReal hs).1 (le_of_lt hb)
    refine (tendsto_shiftedMass_zero hα (tendsto_abs_atTop_atTop.comp h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (windowMass_of_ne_top hs).symm
  · have h1 : ContinuousAt (fun s : ℝ≥0∞ => shiftedMass α s.toReal) t :=
      ((continuous_shiftedMass α).tendsto _).comp (ENNReal.tendsto_toReal ht)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact (windowMass_of_ne_top hs).symm

theorem windowMass_mem_Icc (hα : α ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ≥0∞) :
    windowMass α t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← windowMass_top α]
    exact (strictAnti_windowMass hα).antitone le_top
  · refine ((strictAnti_windowMass hα).antitone (zero_le (a := t))).trans ?_
    rw [windowMass_zero hα]
    linarith [hα.1]

end Window

section Limits

variable {c h : ℕ → ℝ}

theorem liminf_le_of_sub (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1) (hh : ∀ n, h n ∈ Set.Icc (0 : ℝ) 1)
    (hd : Tendsto (fun n => c n - h n) atTop (𝓝 0)) : liminf c atTop ≤ liminf h atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hb : IsBoundedUnder (· ≥ ·) atTop h := isBoundedUnder_of ⟨0, fun n => (hh n).1⟩
  have hb' : IsBoundedUnder (· ≤ ·) atTop h := isBoundedUnder_of ⟨1, fun n => (hh n).2⟩
  rw [← liminf_add_const atTop h ε hb'.isCoboundedUnder_ge hb]
  refine liminf_le_liminf ?_ (isBoundedUnder_of ⟨0, fun n => (hc n).1⟩)
    (IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of
      ⟨1 + ε, fun n => add_le_add (hh n).2 le_rfl⟩))
  filter_upwards [hd.eventually_lt_const hε] with n hn
  linarith

theorem limsup_le_of_sub (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1) (hh : ∀ n, h n ∈ Set.Icc (0 : ℝ) 1)
    (hd : Tendsto (fun n => c n - h n) atTop (𝓝 0)) : limsup c atTop ≤ limsup h atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hb : IsBoundedUnder (· ≥ ·) atTop h := isBoundedUnder_of ⟨0, fun n => (hh n).1⟩
  have hb' : IsBoundedUnder (· ≤ ·) atTop h := isBoundedUnder_of ⟨1, fun n => (hh n).2⟩
  rw [← limsup_add_const atTop h ε hb' hb.isCoboundedUnder_le]
  refine limsup_le_limsup ?_
    (IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, fun n => (hc n).1⟩))
    (isBoundedUnder_of ⟨1 + ε, fun n => add_le_add (hh n).2 le_rfl⟩)
  filter_upwards [hd.eventually_lt_const hε] with n hn
  linarith

 
theorem liminf_limsup_eq_of_sub (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ n, h n ∈ Set.Icc (0 : ℝ) 1) (hd : Tendsto (fun n => c n - h n) atTop (𝓝 0)) :
    liminf c atTop = liminf h atTop ∧ limsup c atTop = limsup h atTop := by
  have hd' : Tendsto (fun n => h n - c n) atTop (𝓝 0) := by
    simpa using hd.neg
  exact ⟨(liminf_le_of_sub hc hh hd).antisymm (liminf_le_of_sub hh hc hd'),
    (limsup_le_of_sub hc hh hd).antisymm (limsup_le_of_sub hh hc hd')⟩

end Limits

section Redraw

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ P : Measure E}
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [NullSingletonClass Q₀]
  [NullSingletonClass P] {f : E → ℝ} {B a : ℝ} {u : ℕ → ℝ}
  (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)

variable (Q₀ P f) in
 
noncomputable def redrawCoverage (α : ℝ) (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
    equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n (samplePrefix n ω)) α}

variable (hmn : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0))
  (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)

include hmn hf hB

omit [Nonempty E] in
 
theorem tendsto_measure_sub_spend {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω |
      η ≤ |√n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) -
          (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * ((∑ i ∈ range n, u i) / √n)|}) atTop (𝓝 0) := by
  set β := ∫ y, f y ∂Q₀ - ∫ y, f y ∂P with hβ
  have hm (n : ℕ) : 0 ≤ ∑ i ∈ range n, u i := sum_nonneg fun i _ => h0 i
  have he : ∀ᶠ n : ℕ in atTop, |β * (√n * ∑ i ∈ range n, u i) / (a + n) -
      β * ((∑ i ∈ range n, u i) / √n)| ≤ |β| * a * ((∑ i ∈ range n, u i) / n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
    have e1 : β * (√n * ∑ i ∈ range n, u i) / (a + n) - β * ((∑ i ∈ range n, u i) / √n) =
        -(β * a * ((∑ i ∈ range n, u i) / n) * (√n / (n + a))) := by
      rw [shift_eq ha hn]
      have hna : (n : ℝ) + a ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
      rw [pow_two, hq]
      ring
    have e2 : √(n : ℝ) / (n + a) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [e1, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos ha,
      abs_of_nonneg (div_nonneg (hm n) (by linarith)), abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ √n / (n + a))]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg _) ha.le)
      (div_nonneg (hm n) (by linarith))) e2
  have h2 : Tendsto (fun n : ℕ => |β| * a * ((∑ i ∈ range n, u i) / n)) atTop (𝓝 0) := by
    simpa using hmn.const_mul (|β| * a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_shift (Q₀ := Q₀) (P := P) ha h0 h1 hmn hf hB (half_pos hη))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [he, h2.eventually_lt_const (half_pos hη)] with n h3 h4
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h5 := abs_sub_le (√n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n
    (samplePrefix n ω)) - empMean f n (samplePrefix n ω)))
      (β * (√n * ∑ i ∈ range n, u i) / (a + n)) (β * ((∑ i ∈ range n, u i) / √n))
  linarith

variable (hσ : 0 < Var[f; P]) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

include hσ hα



theorem tendsto_redrawCoverage_sub :
    Tendsto (fun n => redrawCoverage Q₀ P f ha h0 h1 α n -
      windowMass α (ENNReal.ofReal (|∫ y, f y ∂Q₀ - ∫ y, f y ∂P| / √Var[f; P]) *
        ENNReal.ofReal ((∑ i ∈ range n, u i) / √n))) atTop (𝓝 0) := by
  have h := tendsto_coverage_sub_shiftedMass (redrawRule Q₀ ha.le h0 h1)
    (d := fun n => (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * ((∑ i ∈ range n, u i) / √n)) ha hf hB hσ
    (redraw_tendsto_wassersteinTwo ha h0 h1 hmn hf hB).2
    (fun η hη => tendsto_measure_sub_spend ha h0 h1 hmn hf hB hη) hα
  refine h.congr fun n => ?_
  have hr : 0 ≤ (∑ i ∈ range n, u i) / √n :=
    div_nonneg (sum_nonneg fun i _ => h0 i) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_mul (by positivity), windowMass_ofReal (by positivity), redrawCoverage]
  congr 1
  rw [← shiftedMass_abs, abs_div, abs_mul, abs_of_nonneg hr, abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  ring

 
theorem liminf_limsup_redrawCoverage :
    liminf (fun n => redrawCoverage Q₀ P f ha h0 h1 α n) atTop =
        windowMass α (ENNReal.ofReal (|∫ y, f y ∂Q₀ - ∫ y, f y ∂P| / √Var[f; P]) *
          limsup (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ range n, u i) / √n)) atTop) ∧
      limsup (fun n => redrawCoverage Q₀ P f ha h0 h1 α n) atTop =
        windowMass α (ENNReal.ofReal (|∫ y, f y ∂Q₀ - ∫ y, f y ∂P| / √Var[f; P]) *
          liminf (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ range n, u i) / √n)) atTop) := by
  set κ := ENNReal.ofReal (|∫ y, f y ∂Q₀ - ∫ y, f y ∂P| / √Var[f; P]) with hκ
  have hκt : κ ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨h2, h3⟩ := liminf_limsup_eq_of_sub
    (c := fun n => redrawCoverage Q₀ P f ha h0 h1 α n)
    (fun n => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun n => windowMass_mem_Icc hα _) (tendsto_redrawCoverage_sub (Q₀ := Q₀) (P := P) ha h0 h1
      hmn hf hB hσ hα)
  have hg : Continuous fun t => windowMass α (κ * t) :=
    (continuous_windowMass hα).comp (ENNReal.continuous_const_mul hκt)
  have hanti : Antitone fun t => windowMass α (κ * t) := fun s t hst =>
    (strictAnti_windowMass hα).antitone (mul_le_mul_right hst κ)
  rw [h2, h3]
  exact ⟨(hanti.map_limsup_of_continuousAt _ hg.continuousAt).symm,
    (hanti.map_liminf_of_continuousAt _ hg.continuousAt).symm⟩



theorem le_liminf_redrawCoverage_iff (hβ : ∫ y, f y ∂Q₀ ≠ ∫ y, f y ∂P) :
    1 - α ≤ liminf (fun n => redrawCoverage Q₀ P f ha h0 h1 α n) atTop ↔
      Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop (𝓝 0) := by
  have hr (n : ℕ) : 0 ≤ (∑ i ∈ range n, u i) / √n :=
    div_nonneg (sum_nonneg fun i _ => h0 i) (Real.sqrt_nonneg _)
  have hκ : ENNReal.ofReal (|∫ y, f y ∂Q₀ - ∫ y, f y ∂P| / √Var[f; P]) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos (abs_pos.2 (sub_ne_zero.2 hβ)) (Real.sqrt_pos.2 hσ))).ne'
  rw [(liminf_limsup_redrawCoverage (Q₀ := Q₀) (P := P) ha h0 h1 hmn hf hB hσ hα).1,
    ← windowMass_zero hα,
    (strictAnti_windowMass hα).le_iff_ge, nonpos_iff_eq_zero, mul_eq_zero, or_iff_right hκ]
  constructor
  · intro h
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ range n, u i) / √n)) atTop (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le zero_le h.le
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    refine h3.congr fun n => ?_
    exact ENNReal.toReal_ofReal (hr n)
  · intro h
    have h2 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h2
    exact h2.limsup_eq

 
theorem tendsto_redrawCoverage_all_levels (hβ : ∫ y, f y ∂Q₀ ≠ ∫ y, f y ∂P)
    (h : 1 - α ≤ liminf (fun n => redrawCoverage Q₀ P f ha h0 h1 α n) atTop) {α' : ℝ}
    (hα' : α' ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => redrawCoverage Q₀ P f ha h0 h1 α' n) atTop (𝓝 (1 - α')) := by
  have h2 := (le_liminf_redrawCoverage_iff (Q₀ := Q₀) (P := P) ha h0 h1 hmn hf hB hσ hα hβ).1 h
  have h3 := (redraw_tendsto_coverage_iff (Q₀ := Q₀) ha h0 h1 hmn hf hB hσ hα' hβ).2 h2
  have h4 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h3
  rw [ENNReal.toReal_ofReal (by linarith [hα'.2])] at h4
  exact h4



theorem tendsto_redrawCoverage_of_eq (hβ : ∫ y, f y ∂Q₀ = ∫ y, f y ∂P) :
    Tendsto (fun n => redrawCoverage Q₀ P f ha h0 h1 α n) atTop (𝓝 (1 - α)) := by
  have h := tendsto_redrawCoverage_sub (Q₀ := Q₀) (P := P) ha h0 h1 hmn hf hB hσ hα
  simp only [hβ, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero, zero_mul,
    windowMass_zero hα] at h
  simpa using h.add_const (1 - α)

end Redraw

end CovarianceLoss.PrintedSteps
