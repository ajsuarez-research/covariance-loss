import CovarianceLoss.LocalizedSampling.BrownianMoments
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped Topology RealInnerProductSpace NNReal ENNReal

section GaussianLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
 
theorem tendsto_integral_sq {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hX : MemLp X 2 P)
    (hY : ∀ n, MemLp (Y n) 2 P)
    (h : Tendsto (fun n => ∫ ω, (Y n ω - X ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Y n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, X ω ^ 2 ∂P)) := by
  have h1 (n : ℕ) : ∫ ω, Y n ω ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P + ∫ ω, (Y n ω - X ω) ^ 2 ∂P +
      2 * ∫ ω, (Y n ω - X ω) * X ω ∂P := by
    have e (ω : Ω) : Y n ω ^ 2 = X ω ^ 2 + (Y n ω - X ω) ^ 2 + 2 * ((Y n ω - X ω) * X ω) := by ring
    have i1 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
    have i2 : Integrable (fun ω => (Y n ω - X ω) ^ 2) P := ((hY n).sub hX).integrable_sq
    have i3 : Integrable (fun ω => 2 * ((Y n ω - X ω) * X ω)) P :=
      (((hY n).sub hX).integrable_mul hX).const_mul 2
    have i12 : Integrable (fun ω => X ω ^ 2 + (Y n ω - X ω) ^ 2) P := i1.add i2
    simp only [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  have h2 : Tendsto (fun n => ∫ ω, (Y n ω - X ω) * X ω ∂P) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => √(∫ ω, (Y n ω - X ω) ^ 2 ∂P) * √(∫ ω, X ω ^ 2 ∂P)) atTop (𝓝 0) := by
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h4
      simpa using h4.mul_const (√(∫ ω, X ω ^ 2 ∂P))
    refine squeeze_zero_norm (fun n => ?_) h3
    exact (norm_integral_le_integral_norm _).trans
      (integral_norm_mul_le ((hY n).sub hX) hX le_rfl le_rfl)
  have h5 := (tendsto_const_nhds (x := ∫ ω, X ω ^ 2 ∂P)).add h |>.add (h2.const_mul 2)
  simp only [add_zero, mul_zero] at h5
  exact h5.congr fun n => (h1 n).symm

omit [IsProbabilityMeasure P] in
 
theorem charFun_map_of_centred {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0)
    (t : ℝ) :
    charFun (P.map Y) t =
      Complex.exp (-(((∫ ω, Y ω ^ 2 ∂P : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  rw [hY.map_eq_gaussianReal, h0, charFun_gaussianReal, variance_eq_integral hY.aemeasurable, h0]
  simp only [sub_zero]
  rw [Real.coe_toNNReal _ (integral_nonneg fun ω => sq_nonneg _)]
  simp

omit [IsProbabilityMeasure P] in
 
theorem eLpNorm_sub_eq {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    eLpNorm (Y - X) 2 P = ENNReal.ofReal √(∫ ω, (Y ω - X ω) ^ 2 ∂P) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top (hY.sub hX)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
  rw [Real.sqrt_eq_rpow, one_div]

 
theorem map_eq_gaussianReal_of_tendsto {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hX : MemLp X 2 P)
    (hY : ∀ n, HasGaussianLaw (Y n) P) (h0 : ∀ n, ∫ ω, Y n ω ∂P = 0)
    (h : Tendsto (fun n => ∫ ω, (Y n ω - X ω) ^ 2 ∂P) atTop (𝓝 0)) :
    P.map X = gaussianReal 0 (∫ ω, X ω ^ 2 ∂P).toNNReal := by
  have hY2 (n : ℕ) : MemLp (Y n) 2 P := (hY n).memLp_two
  have hv := tendsto_integral_sq hX hY2 h
  have hlp : Tendsto (fun n => eLpNorm (Y n - X) 2 P) atTop (𝓝 0) := by
    simp only [fun n => eLpNorm_sub_eq hX (hY2 n)]
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto 0).comp h)
    rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h1
    exact h1
  have hd := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlp).tendstoInDistribution
    fun n => (hY n).aemeasurable
  have hP : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aestronglyMeasurable.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  refine tendsto_nhds_unique (hd.tendsto_charFun t) ?_
  have h2 : Continuous fun v : ℝ => Complex.exp (-((v : ℂ) * (t : ℂ) ^ 2 / 2)) :=
    ((Complex.continuous_ofReal.mul continuous_const).div_const 2).neg.cexp
  have h3 := (h2.tendsto (∫ ω, X ω ^ 2 ∂P)).comp hv
  have e : charFun (gaussianReal 0 (∫ ω, X ω ^ 2 ∂P).toNNReal) t =
      Complex.exp (-(((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun ω => sq_nonneg _)]
    simp
  rw [e]
  exact h3.congr fun n => (charFun_map_of_centred (hY n) (h0 n) t).symm

end GaussianLimit

section Minkowski

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ν : Measure ℝ} [SFinite ν]
  {f : ℝ → Ω → ℝ} {b : ℝ → ℝ}



theorem integral_sq_integral_le (hf : StronglyMeasurable (uncurry f)) (hb : Integrable b ν)
    (h : ∀ᵐ s ∂ν, MemLp (f s) 2 P ∧ √(∫ ω, f s ω ^ 2 ∂P) ≤ b s) :
    ∫ ω, (∫ s, f s ω ∂ν) ^ 2 ∂P ≤ (∫ s, b s ∂ν) ^ 2 := by
  rw [integral_sq_integral hf hb h, sq, ← integral_prod_mul b b]
  refine integral_mono_ae (integrable_mul_prod hf hb h).integral_prod_left (hb.mul_prod hb) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z h1 h2
  exact ((le_abs_self _).trans (norm_integral_le_integral_norm _)).trans
    (integral_norm_mul_le h1.1 h2.1 h1.2 h2.2)

 
theorem memLp_integral (hf : StronglyMeasurable (uncurry f)) (hb : Integrable b ν)
    (h : ∀ᵐ s ∂ν, MemLp (f s) 2 P ∧ √(∫ ω, f s ω ^ 2 ∂P) ≤ b s) :
    MemLp (fun ω => ∫ s, f s ω ∂ν) 2 P := by
  have hm : StronglyMeasurable fun ω => ∫ s, f s ω ∂ν :=
    (hf.comp_measurable measurable_swap).integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (integrable_mul_prod hf hb h).integral_prod_right.congr (.of_forall fun ω => ?_)
  simp only [sq]
  exact integral_prod_mul (fun s => f s ω) fun t => f t ω

end Minkowski

section Grid

 
noncomputable def gridTime (n : ℕ) (s : ℝ) : ℝ := (⌈((n : ℝ) + 1) * s⌉₊ : ℝ) / (n + 1)

theorem measurable_gridTime (n : ℕ) : Measurable (gridTime n) :=
  (measurable_from_nat.comp (Measurable.nat_ceil (measurable_const_mul ((n : ℝ) + 1)))).div_const _

theorem le_gridTime (n : ℕ) (s : ℝ) : s ≤ gridTime n s := by
  rw [gridTime, le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

theorem gridTime_sub_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : gridTime n s - s ≤ ((n : ℝ) + 1)⁻¹ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Nat.ceil_lt_add_one (a := ((n : ℝ) + 1) * s) (by positivity)
  rw [gridTime, sub_le_iff_le_add, div_le_iff₀ hn]
  refine h.le.trans (le_of_eq ?_)
  field_simp
  ring

theorem ceil_le_succ (n : ℕ) {s : ℝ} (hs : s ≤ 1) : ⌈((n : ℝ) + 1) * s⌉₊ ≤ n + 1 := by
  refine Nat.ceil_le.2 ?_
  push_cast
  exact mul_le_of_le_one_right (by positivity) hs

theorem gridTime_mem (n : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : gridTime n s ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨hs.1.trans_le (le_gridTime n s), ?_⟩
  rw [gridTime, div_le_one (by positivity)]
  exact_mod_cast ceil_le_succ n hs.2



noncomputable def gridGap (n : ℕ) (s : ℝ) : ℝ :=
  if ((n : ℝ) + 1)⁻¹ < s then gridTime n s - s else s

theorem measurable_gridGap (n : ℕ) : Measurable (gridGap n) :=
  Measurable.ite measurableSet_Ioi ((measurable_gridTime n).sub measurable_id) measurable_id

theorem gridGap_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gridGap n s := by
  unfold gridGap
  split_ifs
  · linarith [le_gridTime n s]
  · exact hs

theorem gridGap_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : gridGap n s ≤ s := by
  unfold gridGap
  split_ifs with h
  · exact (gridTime_sub_le n hs).trans h.le
  · exact le_rfl

theorem tendsto_gridGap {s : ℝ} (hs : 0 < s) : Tendsto (fun n => gridGap n s) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun n => gridGap_nonneg n hs.le) ?_
  filter_upwards [h.eventually_lt_const hs] with n hn
  rw [gridGap, ite_eq_left hn]
  exact gridTime_sub_le n hs.le

end Grid

section Weighted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ν : Measure ℝ} {κ : ℝ → H} {Γ : H →L[ℝ] H} {W : ℝ → Ω → H}

 
noncomputable def gridError (κ : ℝ → H) (W : ℝ → Ω → H) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ :=
  ⟪(Ioi ((n : ℝ) + 1)⁻¹).indicator κ s, W (gridTime n s) ω⟫ - ⟪κ s, W s ω⟫

theorem stronglyMeasurable_gridWeighted (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ)
    (n : ℕ) : StronglyMeasurable (uncurry fun s ω =>
      ⟪(Ioi ((n : ℝ) + 1)⁻¹).indicator κ s, W (gridTime n s) ω⟫) := by
  have h1 : StronglyMeasurable fun z : ℝ × Ω => W (gridTime n z.1) z.2 :=
    hW.measurable.comp_measurable
      (((measurable_gridTime n).comp measurable_fst).prodMk measurable_snd)
  exact ((hκ.indicator measurableSet_Ioi).comp_measurable measurable_fst).inner h1

theorem stronglyMeasurable_gridError (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ)
    (n : ℕ) : StronglyMeasurable (uncurry (gridError κ W n)) :=
  (stronglyMeasurable_gridWeighted hW hκ n).sub (hW.stronglyMeasurable_weighted hκ)

theorem memLp_gridError (hW : BrownianMoments P Γ W) (κ : ℝ → H) (n : ℕ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : MemLp (gridError κ W n s) 2 P :=
  (hW.memLp _ (gridTime_mem n hs) _).sub (hW.memLp _ hs _)

 
theorem integral_sq_gridError (hW : BrownianMoments P Γ W) (κ : ℝ → H) (n : ℕ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∫ ω, gridError κ W n s ω ^ 2 ∂P = gridGap n s * ⟪κ s, Γ (κ s)⟫ := by
  have h1 := hW.moment s hs s hs (κ s) (κ s)
  rw [min_self] at h1
  by_cases h : ((n : ℝ) + 1)⁻¹ < s
  · have ht := gridTime_mem n hs
    have h2 := hW.moment _ ht _ ht (κ s) (κ s)
    have h3 := hW.moment _ ht s hs (κ s) (κ s)
    rw [min_self] at h2
    rw [min_eq_right (le_gridTime n s)] at h3
    have m1 := hW.memLp _ ht (κ s)
    have m2 := hW.memLp s hs (κ s)
    have i1 : Integrable (fun ω => ⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W (gridTime n s) ω⟫) P :=
      m1.integrable_mul m1
    have i2 : Integrable (fun ω => ⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W s ω⟫) P :=
      m1.integrable_mul m2
    have i3 : Integrable (fun ω => ⟪κ s, W s ω⟫ * ⟪κ s, W s ω⟫) P := m2.integrable_mul m2
    have e (ω : Ω) : gridError κ W n s ω ^ 2 =
        ⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W (gridTime n s) ω⟫ -
          2 * (⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W s ω⟫) + ⟪κ s, W s ω⟫ * ⟪κ s, W s ω⟫ := by
      rw [gridError, indicator_of_mem (show s ∈ Ioi ((n : ℝ) + 1)⁻¹ from h)]
      ring
    have i12 : Integrable (fun ω => ⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W (gridTime n s) ω⟫ -
          2 * (⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W s ω⟫)) P := i1.sub (i2.const_mul 2)
    have i2' : Integrable (fun ω => 2 * (⟪κ s, W (gridTime n s) ω⟫ * ⟪κ s, W s ω⟫)) P :=
      i2.const_mul 2
    simp only [e]
    rw [integral_add i12 i3, integral_sub i1 i2', integral_const_mul, h1, h2, h3, gridGap,
      ite_eq_left h]
    ring
  · have e (ω : Ω) : gridError κ W n s ω ^ 2 = ⟪κ s, W s ω⟫ * ⟪κ s, W s ω⟫ := by
      rw [gridError, indicator_of_notMem (show s ∉ Ioi ((n : ℝ) + 1)⁻¹ from h), inner_zero_left]
      ring
    simp only [e]
    rw [h1, gridGap, ite_eq_right h]

theorem sqrt_moment_gridError_le (hW : BrownianMoments P Γ W) (κ : ℝ → H) (n : ℕ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    √(∫ ω, gridError κ W n s ω ^ 2 ∂P) ≤ √‖Γ‖ * (√(gridGap n s) * ‖κ s‖) := by
  have hg := gridGap_nonneg n hs.1.le
  rw [integral_sq_gridError hW κ n hs]
  have h1 : ⟪κ s, Γ (κ s)⟫ ≤ ‖Γ‖ * ‖κ s‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖κ s‖ * ‖Γ (κ s)‖ ≤ ‖κ s‖ * (‖Γ‖ * ‖κ s‖) :=
          mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hg)).trans (le_of_eq ?_)
  rw [show gridGap n s * (‖Γ‖ * ‖κ s‖ ^ 2) = ‖Γ‖ * (gridGap n s * ‖κ s‖ ^ 2) by ring,
    Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul hg, Real.sqrt_sq (norm_nonneg _)]

omit [InnerProductSpace ℝ H] in
theorem gridBound_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖c * (√(gridGap n s) * ‖κ s‖)‖ ≤ c * (√s * ‖κ s‖) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.sqrt_le_sqrt (gridGap_le n hs)
  gcongr

omit [InnerProductSpace ℝ H] in
theorem stronglyMeasurable_gridBound (hκ : StronglyMeasurable κ) (c : ℝ) (n : ℕ) :
    StronglyMeasurable fun s => c * (√(gridGap n s) * ‖κ s‖) :=
  ((Real.continuous_sqrt.comp_stronglyMeasurable (measurable_gridGap n).stronglyMeasurable).mul
    hκ.norm).const_mul c

omit [InnerProductSpace ℝ H] in
 
theorem tendsto_integral_gridBound (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) {c : ℝ}
    (hc : 0 ≤ c) :
    Tendsto (fun n => ∫ s, c * (√(gridGap n s) * ‖κ s‖) ∂ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (fun s => c * (√s * ‖κ s‖))
    (F := fun n s => c * (√(gridGap n s) * ‖κ s‖)) (f := fun _ => (0 : ℝ))
    (fun n => (stronglyMeasurable_gridBound hκ c n).aestronglyMeasurable) (hb.const_mul c)
    (fun n => by filter_upwards [hν] with s hs using gridBound_le c hc n hs.1.le) (by
      filter_upwards [hν] with s hs
      have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_gridGap hs.1)
      rw [Real.sqrt_zero] at h1
      simpa using (h1.mul_const ‖κ s‖).const_mul c)
  simpa using h

 
noncomputable def gridPoint (n : ℕ) (i : Fin (n + 1)) : Ioc (0 : ℝ) 1 :=
  ⟨((i : ℝ) + 1) / (n + 1), by positivity, (div_le_one (by positivity)).2 (by
    have h : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    linarith)⟩

 
def gridCell (n : ℕ) (i : Fin (n + 1)) : Set ℝ := {s | ⌈((n : ℝ) + 1) * s⌉₊ = (i : ℕ) + 1}

theorem measurableSet_gridCell (n : ℕ) (i : Fin (n + 1)) : MeasurableSet (gridCell n i) :=
  measurableSet_eq_fun (Measurable.nat_ceil (measurable_const_mul ((n : ℝ) + 1))) measurable_const

omit [MeasurableSpace Ω] in
 
theorem gridWeighted_eq_sum (κ : ℝ → H) (W : ℝ → Ω → H) (n : ℕ) (ω : Ω) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ⟪(Ioi ((n : ℝ) + 1)⁻¹).indicator κ s, W (gridTime n s) ω⟫ =
      ∑ i, ⟪W (gridPoint n i) ω,
        (gridCell n i).indicator ((Ioi ((n : ℝ) + 1)⁻¹).indicator κ) s⟫ := by
  have h0 : 0 < ⌈((n : ℝ) + 1) * s⌉₊ := Nat.ceil_pos.2 (mul_pos (by positivity) hs.1)
  have h1 := ceil_le_succ n hs.2
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), ⌈((n : ℝ) + 1) * s⌉₊ = (j : ℕ) + 1 :=
    ⟨⟨⌈((n : ℝ) + 1) * s⌉₊ - 1, by omega⟩, by simp only; omega⟩
  rw [Finset.sum_eq_single j]
  · have h2 : (gridPoint n j : ℝ) = gridTime n s := by
      rw [gridTime, hj, gridPoint]
      push_cast
      rfl
    rw [indicator_of_mem (show s ∈ gridCell n j from hj), h2, real_inner_comm]
  · intro i _ hij
    have h2 : s ∉ gridCell n i := fun h => hij (Fin.ext (by
      have h3 : ⌈((n : ℝ) + 1) * s⌉₊ = (i : ℕ) + 1 := h
      omega))
    rw [indicator_of_notMem h2, inner_zero_right]
  · exact fun h => absurd (Finset.mem_univ j) h

 
noncomputable def cellWeight (ν : Measure ℝ) (κ : ℝ → H) (n : ℕ) (i : Fin (n + 1)) : H :=
  ∫ s, (gridCell n i).indicator ((Ioi ((n : ℝ) + 1)⁻¹).indicator κ) s ∂ν

omit [InnerProductSpace ℝ H] in
theorem integrable_cell (hκ : StronglyMeasurable κ) (hb : Integrable (fun s => √s * ‖κ s‖) ν)
    (n : ℕ) (i : Fin (n + 1)) :
    Integrable ((gridCell n i).indicator ((Ioi ((n : ℝ) + 1)⁻¹).indicator κ)) ν :=
  (integrable_tail hκ hb (by positivity)).indicator (measurableSet_gridCell n i)

omit [MeasurableSpace Ω] in
theorem integrable_gridWeighted (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (W : ℝ → Ω → H) (n : ℕ) (ω : Ω) :
    Integrable (fun s => ⟪(Ioi ((n : ℝ) + 1)⁻¹).indicator κ s, W (gridTime n s) ω⟫) ν := by
  refine (integrable_finsetSum Finset.univ fun i _ =>
    (integrable_cell hκ hb n i).const_inner (𝕜 := ℝ) (W (gridPoint n i) ω)).congr ?_
  filter_upwards [hν] with s hs
  exact (gridWeighted_eq_sum κ W n ω hs).symm

omit [MeasurableSpace Ω] in
 
theorem integral_gridWeighted [CompleteSpace H] (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν)
    (W : ℝ → Ω → H) (n : ℕ) (ω : Ω) :
    ∫ s, ⟪(Ioi ((n : ℝ) + 1)⁻¹).indicator κ s, W (gridTime n s) ω⟫ ∂ν =
      ∑ i, ⟪cellWeight ν κ n i, W (gridPoint n i) ω⟫ := by
  have h1 : ∫ s, ⟪(Ioi ((n : ℝ) + 1)⁻¹).indicator κ s, W (gridTime n s) ω⟫ ∂ν =
      ∫ s, ∑ i, ⟪W (gridPoint n i) ω,
        (gridCell n i).indicator ((Ioi ((n : ℝ) + 1)⁻¹).indicator κ) s⟫ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν] with s hs
    exact gridWeighted_eq_sum κ W n ω hs
  rw [h1, integral_finsetSum _ fun i _ =>
    (integrable_cell hκ hb n i).const_inner (𝕜 := ℝ) (W (gridPoint n i) ω)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_inner (integrable_cell hκ hb n i), real_inner_comm, cellWeight]

 
theorem integral_sq_grid_sub_le [CompleteSpace H] [IsProbabilityMeasure P] [SFinite ν]
    (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (n : ℕ) :
    ∫ ω, (∑ i, ⟪cellWeight ν κ n i, W (gridPoint n i) ω⟫ - ∫ s, ⟪κ s, W s ω⟫ ∂ν) ^ 2 ∂P ≤
      (∫ s, √‖Γ‖ * (√(gridGap n s) * ‖κ s‖) ∂ν) ^ 2 := by
  have hbd : Integrable (fun s => √‖Γ‖ * (√(gridGap n s) * ‖κ s‖)) ν := by
    refine (hb.const_mul √‖Γ‖).mono'
      (stronglyMeasurable_gridBound hκ _ n).aestronglyMeasurable ?_
    filter_upwards [hν] with s hs using gridBound_le _ (Real.sqrt_nonneg _) n hs.1.le
  have h3 := integral_sq_integral_le (stronglyMeasurable_gridError hW hκ n) hbd
    (hν.mono fun s hs => ⟨memLp_gridError hW κ n hs, sqrt_moment_gridError_le hW κ n hs⟩)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h3
  filter_upwards [(hW.integrable_weighted hκ hν hb).prod_left_ae] with ω hω
  have hω' : Integrable (fun s => ⟪κ s, W s ω⟫) ν := hω
  simp only [gridError]
  rw [integral_sub (integrable_gridWeighted hκ hν hb W n ω) hω', integral_gridWeighted hκ hν hb]

 
theorem memLp_weighted [IsProbabilityMeasure P] [SFinite ν] (hW : BrownianMoments P Γ W)
    (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) : MemLp (fun ω => ∫ s, ⟪κ s, W s ω⟫ ∂ν) 2 P :=
  memLp_integral (f := fun s ω => ⟪κ s, W s ω⟫) (hW.stronglyMeasurable_weighted hκ)
    (hb.const_mul √‖Γ‖) (hν.mono fun s hs => ⟨hW.memLp s hs (κ s), hW.sqrt_moment_le hs (κ s)⟩)

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]




theorem map_integral_weighted [IsProbabilityMeasure P] [SFinite ν] (hW : BrownianMoments P Γ W)
    (hG : IsGaussianProcess (fun s : Ioc (0 : ℝ) 1 => W s) P) (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) :
    P.map (fun ω => ∫ s, ⟪κ s, W s ω⟫ ∂ν) =
      gaussianReal 0 (∫ ω, (∫ s, ⟪κ s, W s ω⟫ ∂ν) ^ 2 ∂P).toNNReal := by
  refine map_eq_gaussianReal_of_tendsto (Y := fun n ω =>
    ∑ i, ⟪cellWeight ν κ n i, W (gridPoint n i) ω⟫) (memLp_weighted hW hκ hν hb) (fun n => ?_)
    (fun n => ?_) ?_
  · exact ((hG.comp_right (gridPoint n)).comp_left
      fun i => innerSL ℝ (cellWeight ν κ n i)).hasGaussianLaw_fun_sum (I := Finset.univ)
  · rw [integral_finsetSum _ fun i _ => (hW.memLp _ (gridPoint n i).2 _).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => hW.centred _ (gridPoint n i).2 _
  · have h1 := tendsto_integral_gridBound hκ hν hb (Real.sqrt_nonneg ‖Γ‖)
    have h2 : Tendsto (fun n => (∫ s, √‖Γ‖ * (√(gridGap n s) * ‖κ s‖) ∂ν) ^ 2) atTop (𝓝 0) := by
      simpa using h1.pow 2
    exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _)
      (fun n => integral_sq_grid_sub_le hW hκ hν hb n) h2

end Weighted

end CovarianceLoss.LocalizedSampling
