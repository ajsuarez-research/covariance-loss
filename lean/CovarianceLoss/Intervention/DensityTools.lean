import CovarianceLoss.GaussianInterval.HarmonicPath
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Scheffe

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}



theorem half_tvDist_withDensity_le {f g : E → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] [IsProbabilityMeasure (μ.withDensity g)] :
    tvDist (μ.withDensity f) (μ.withDensity g) / 2 ≤ (∫⁻ y, (g y - f y) ∂μ).toReal := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ.withDensity f) (μ.withDensity g)
  have hg : ∫⁻ y, g y ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]
  have hfin : ∫⁻ y, (g y - f y) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (hg ▸ ENNReal.one_ne_top) (lintegral_mono fun y => tsub_le_self)
  have h1 : tvDist (μ.withDensity f) (μ.withDensity g) =
      2 * ((μ.withDensity g).real s - (μ.withDensity f).real s) := by
    rw [hs.tvDist_eq, measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet,
      probReal_univ, probReal_univ]
    ring
  have h2 : μ.withDensity g s ≤ μ.withDensity f s + ∫⁻ y, (g y - f y) ∂μ := by
    rw [withDensity_apply _ hs.measurableSet, withDensity_apply _ hs.measurableSet]
    calc ∫⁻ y in s, g y ∂μ ≤ ∫⁻ y in s, (f y + (g y - f y)) ∂μ :=
          lintegral_mono fun y => le_add_tsub
      _ = ∫⁻ y in s, f y ∂μ + ∫⁻ y in s, (g y - f y) ∂μ := lintegral_add_left hf _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hfin⟩) h2
  rw [ENNReal.toReal_add (measure_ne_top _ _) hfin] at h3
  rw [h1]
  simp only [Measure.real]
  linarith



theorem tendsto_half_tvDist_withDensity {f : ℕ → E → ℝ≥0∞} {g : E → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    [∀ k, IsProbabilityMeasure (μ.withDensity (f k))] [IsProbabilityMeasure (μ.withDensity g)]
    (h : ∀ᵐ y ∂μ, Tendsto (fun k => f k y) atTop (𝓝 (g y))) :
    Tendsto (fun k => tvDist (μ.withDensity (f k)) (μ.withDensity g) / 2) atTop (𝓝 0) := by
  have hg1 : ∫⁻ y, g y ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]
  have h1 : Tendsto (fun k => ∫⁻ y, (g y - f k y) ∂μ) atTop (𝓝 0) := by
    have h2 := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun k y => g y - f k y)
      (f := fun _ => 0) g (fun k => hg.sub (hf k)) (fun k => ae_of_all _ fun y => tsub_le_self)
      (hg1 ▸ ENNReal.one_ne_top) (by
        filter_upwards [h, ae_lt_top hg (hg1 ▸ ENNReal.one_ne_top)] with y hy hy1
        have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := g y)) hy (Or.inl hy1.ne)
        rwa [tsub_self] at h3)
    rwa [lintegral_zero] at h2
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  exact squeeze_zero (fun k => div_nonneg tvDist_nonneg zero_le_two)
    (fun k => half_tvDist_withDensity_le (hf k)) h2

end Scheffe

section Martingale

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → ℝ} {b v : ℕ → ℝ}



theorem integral_sq_le_sum (h : BoundedMartingale μ ℱ S b)
    (hv : ∀ k, ∫ ω, (S (k + 1) ω - S k ω) ^ 2 ∂μ ≤ v k) (k : ℕ) :
    ∫ ω, S k ω ^ 2 ∂μ ≤ ∑ j ∈ range k, v j := by
  induction k with
  | zero =>
    refine (integral_eq_zero_of_ae ?_).le.trans (by simp)
    filter_upwards [h.start] with ω hω
    simp [hω]
  | succ k ih =>
    have h1 := h.second_moment_succ k
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [h1, sum_range_succ]
    exact add_le_add ih (hv k)

 
theorem exists_limit_of_summable (h : BoundedMartingale μ ℱ S b)
    (hv : ∀ k, ∫ ω, (S (k + 1) ω - S k ω) ^ 2 ∂μ ≤ v k) (hs : Summable v) :
    ∃ T : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun k => S k ω) atTop (𝓝 (T ω)) := by
  refine ⟨_, h.martingale.submartingale.ae_tendsto_limitProcess ?_⟩
  have hv0 (k : ℕ) : 0 ≤ v k := (integral_nonneg fun ω => sq_nonneg _).trans (hv k)
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (ENNReal.ofReal_lt_top (r := 1 + ∑' j, v j))
  have hi := (h.memLp k 1).integrable le_rfl
  have hi2 : Integrable (fun ω => S k ω ^ 2) μ := (h.memLp k 2).integrable_sq
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ ω, ‖S k ω‖ ∂μ ≤ ∫ ω, (1 + S k ω ^ 2) ∂μ := by
    refine integral_mono hi.norm ((integrable_const _).add hi2) fun ω => ?_
    beta_reduce
    rw [Real.norm_eq_abs, ← sq_abs]
    nlinarith [sq_nonneg (|S k ω| - 1), abs_nonneg (S k ω)]
  rw [integral_add (integrable_const _) hi2, integral_const, probReal_univ, one_smul] at h1
  linarith [integral_sq_le_sum h hv k, hs.sum_le_tsum (range k) fun j _ => hv0 j]



theorem lintegral_limit_eq {X : ℕ → Ω → ℝ} {T : Ω → ℝ} {m C : ℝ}
    (hX : ∀ k, MemLp (X k) 2 μ) (h0 : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ X k ω) (hm : ∀ k, ∫ ω, X k ω ∂μ = m)
    (hC : ∀ k, ∫ ω, X k ω ^ 2 ∂μ ≤ C)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (T ω))) :
    ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ = ENNReal.ofReal m := by
  have hXi (k : ℕ) : Integrable (X k) μ := (hX k).integrable (by norm_num)
  have hTm : AEStronglyMeasurable T μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hX k).aestronglyMeasurable) hT
  refine le_antisymm ?_ ?_
  · have h1 : ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ =
        ∫⁻ ω, liminf (fun k => ENNReal.ofReal (X k ω)) atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hT] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    rw [h1]
    refine (lintegral_liminf_le' fun k =>
      (hX k).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans (le_of_eq ?_)
    have h2 (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (X k ω) ∂μ = ENNReal.ofReal m := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hXi k) (h0 k), hm k]
    simp only [h2, liminf_const]
  · have hT0 : ∀ᵐ ω ∂μ, 0 ≤ T ω := by
      filter_upwards [hT, ae_all_iff.2 h0] with ω hω h
      exact ge_of_tendsto' hω h
    have key (N : ℕ) : ENNReal.ofReal (m - C / (N + 1)) ≤ ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ := by
      have hN : (0 : ℝ) < N + 1 := by positivity
      have hbd (t : ℝ) (ht : 0 ≤ t) : ‖min t ((N : ℝ) + 1)‖ ≤ N + 1 := by
        rw [Real.norm_of_nonneg (le_min ht hN.le)]
        exact min_le_right _ _
      have hmin (k : ℕ) : AEStronglyMeasurable (fun ω => min (X k ω) ((N : ℝ) + 1)) μ :=
        (hX k).aestronglyMeasurable.inf aestronglyMeasurable_const
      have h1 : Tendsto (fun k => ∫ ω, min (X k ω) ((N : ℝ) + 1) ∂μ) atTop
          (𝓝 (∫ ω, min (T ω) ((N : ℝ) + 1) ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (N : ℝ) + 1) hmin (integrable_const _)
          (fun k => (h0 k).mono fun ω hω => hbd _ hω)
          (hT.mono fun ω hω => hω.min tendsto_const_nhds)
      have h2 (k : ℕ) : m - C / (N + 1) ≤ ∫ ω, min (X k ω) ((N : ℝ) + 1) ∂μ := by
        have h3 : ∫ ω, (X k ω - X k ω ^ 2 / (N + 1)) ∂μ ≤ ∫ ω, min (X k ω) ((N : ℝ) + 1) ∂μ := by
          refine integral_mono_ae ((hXi k).sub ((hX k).integrable_sq.div_const _))
            ((integrable_const ((N : ℝ) + 1)).mono' (hmin k)
              ((h0 k).mono fun ω hω => hbd _ hω)) ?_
          filter_upwards [h0 k] with ω hω
          refine le_min (sub_le_self _ (by positivity)) ?_
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hN]
          nlinarith [sq_nonneg (X k ω - (N + 1))]
        rw [integral_sub (hXi k) ((hX k).integrable_sq.div_const _), integral_div, hm k] at h3
        have h4 := div_le_div_of_nonneg_right (hC k) hN.le
        linarith
      have hTi : Integrable (fun ω => min (T ω) ((N : ℝ) + 1)) μ :=
        (integrable_const ((N : ℝ) + 1)).mono' (hTm.inf aestronglyMeasurable_const)
          (hT0.mono fun ω hω => hbd _ hω)
      refine (ENNReal.ofReal_le_ofReal (ge_of_tendsto' h1 h2)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hTi (hT0.mono fun ω hω => le_min hω hN.le)]
      exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have h6 := (tendsto_const_nhds (x := m)).sub ((tendsto_const_div_atTop_nhds_zero_nat C).comp
      (tendsto_add_atTop_nat 1))
    rw [sub_zero] at h6
    refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto m).comp h6) fun N => ?_
    refine le_trans (le_of_eq ?_) (key N)
    simp

end Martingale

 
theorem tendsto_sum_div_of_tendsto (s : ℝ) {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / (s + n)) atTop (𝓝 l) := by
  have h1 := (tendsto_natCast_div_add_atTop s).mul h.cesaro
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [add_comm s, div_mul_eq_mul_div, mul_inv_cancel_left₀ h2]



theorem tendsto_div_of_tendsto_sum {s : ℝ} (hs : 0 < s) {ξ : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ range n, ξ i / (s + i + 1)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ξ i) / (s + n)) atTop (𝓝 0) := by
  set A : ℕ → ℝ := fun n => ∑ i ∈ range n, ξ i / (s + i + 1) with hA
  have h1 (n : ℕ) : ∑ i ∈ range n, ξ i = (s + n) * A n - ∑ i ∈ range n, A i := by
    induction n with
    | zero => simp [hA]
    | succ n ih =>
      have h2 : A (n + 1) = A n + ξ n / (s + n + 1) := sum_range_succ _ _
      have h3 : (0 : ℝ) < s + n + 1 := by positivity
      rw [sum_range_succ, ih, sum_range_succ, h2]
      push_cast
      field_simp
      ring
  have h2 := h.sub (tendsto_sum_div_of_tendsto s h)
  rw [sub_self] at h2
  refine h2.congr fun n => ?_
  have h3 : (0 : ℝ) < s + n := by positivity
  rw [h1 n, sub_div, mul_div_cancel_left₀ _ h3.ne']

end CovarianceLoss.Intervention
