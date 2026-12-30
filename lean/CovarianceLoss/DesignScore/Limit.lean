import CovarianceLoss.CellStreams.ProcessMartingale
import CovarianceLoss.DesignScore.Covariance
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.StrongLaw























namespace CovarianceLoss.DesignScore

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open Agreement.Probability (samplePrefix prefixFiltration measurable_samplePrefix)
open scoped ENNReal RealInnerProductSpace Ring Topology

universe u

section SecondMoments

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

theorem norm_outer_sub_outer_le (x y : H) :
    ‖outer x - outer y‖ ≤ ‖x - y‖ ^ 2 + 2 * (‖x - y‖ * ‖y‖) := by
  have h1 : outer x - outer y = outer (x - y) + (rankOne ℝ (x - y) y + rankOne ℝ y (x - y)) := by
    ext z
    change ⟪x, z⟫ • x - ⟪y, z⟫ • y =
      ⟪x - y, z⟫ • (x - y) + (⟪y, z⟫ • (x - y) + ⟪x - y, z⟫ • y)
    rw [inner_sub_left]
    module
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (norm_outer _).le ((norm_add_le _ _).trans ?_))
  rw [norm_rankOne, norm_rankOne]
  linarith [mul_comm ‖x - y‖ ‖y‖]

 
theorem tendsto_integral_norm_outer_sub {f : ℕ → Ω → H} {g : Ω → H}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖outer (f n ω) - outer (g ω)‖ ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ^ 2 ∂μ +
      2 * (√(∫ ω, ‖f n ω - g ω‖ ^ 2 ∂μ) * √(∫ ω, ‖g ω‖ ^ 2 ∂μ))) atTop (𝓝 0) := by
    have h2 := h.add (((h.sqrt).mul_const (√(∫ ω, ‖g ω‖ ^ 2 ∂μ))).const_mul 2)
    simpa using h2
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) h1
  have i1 : Integrable (fun ω => ‖f n ω - g ω‖ ^ 2) μ := ((hf n).sub hg).norm.integrable_sq
  have i2 : Integrable (fun ω => ‖f n ω - g ω‖ * ‖g ω‖) μ :=
    ((hf n).sub hg).norm.integrable_mul hg.norm
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (i1.add (i2.const_mul 2)) (ae_of_all _ fun ω => norm_outer_sub_outer_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i1 (i2.const_mul 2), integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Intervention.integral_norm_mul_norm_le ((hf n).sub hg) hg) zero_le_two)

theorem integrable_outer {f : Ω → H} (hf : MemLp f 2 μ) : Integrable (fun ω => outer (f ω)) μ :=
  hf.norm.integrable_sq.mono' (continuous_outer.comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (ae_of_all _ fun _ => (norm_outer _).le)

 
theorem tendsto_integral_outer {f : ℕ → Ω → H} {g : Ω → H}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, outer (f n ω) ∂μ) atTop (𝓝 (∫ ω, outer (g ω) ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_integral_norm_outer_sub hf hg h)
  rw [← integral_sub (integrable_outer (hf n)) (integrable_outer hg)]
  exact norm_integral_le_integral_norm _

end SecondMoments

section Trace

variable {ι : Type*} [Fintype ι]

 
noncomputable def traceCLM : Mat ι →L[ℝ] ℝ :=
  ∑ i, entryCLM (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i)

theorem traceCLM_eq_sum (T : Mat ι) : traceCLM T =
    ∑ i, ⟪EuclideanSpace.basisFun ι ℝ i, T (EuclideanSpace.basisFun ι ℝ i)⟫ := by
  simp only [traceCLM, sum_apply, entryCLM_apply]

theorem traceCLM_apply (T : Mat ι) :
    traceCLM T = LinearMap.trace ℝ (Vec ι) (T : Vec ι →ₗ[ℝ] Vec ι) := by
  rw [traceCLM_eq_sum, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  rfl

theorem traceCLM_outer (z : Vec ι) : traceCLM (outer z) = ‖z‖ ^ 2 := by
  rw [traceCLM_eq_sum, ← (EuclideanSpace.basisFun ι ℝ).sum_sq_norm_inner_right z]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_outer, Real.norm_eq_abs, sq_abs, sq]

theorem traceCLM_nonneg {T : Mat ι} (hT : T.IsPositive) : 0 ≤ traceCLM T := by
  rw [traceCLM_eq_sum]
  exact Finset.sum_nonneg fun i _ => hT.inner_nonneg_right _

end Trace

section Limits

variable {Ω G : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G]

 
theorem condExp_ae_eq_of_tendsto {f k : ℕ → Ω → G} {g h : Ω → G} (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfg : Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ∂μ) atTop (𝓝 0))
    (hk : ∀ n, Integrable (k n) μ) (hh : Integrable h μ)
    (hkh : Tendsto (fun n => ∫ ω, ‖k n ω - h ω‖ ∂μ) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, μ[f n | m] =ᵐ[μ] k n) : μ[g | m] =ᵐ[μ] h := by
  have h1 : ∀ᶠ n in atTop, ∫ ω, ‖(μ[g | m]) ω - h ω‖ ∂μ ≤
      ∫ ω, ‖f n ω - g ω‖ ∂μ + ∫ ω, ‖k n ω - h ω‖ ∂μ := by
    filter_upwards [he] with n hn
    have h2 : Integrable (fun ω => f n ω - g ω) μ := (hf n).sub hg
    have h3 : ∫ ω, ‖(μ[fun ω => f n ω - g ω | m]) ω‖ ∂μ ≤ ∫ ω, ‖f n ω - g ω‖ ∂μ := by
      have h4 := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := m) (fun ω => f n ω - g ω) le_rfl
      rw [eLpNorm_one_eq_lintegral_eNorm integrable_condExp.1, eLpNorm_one_eq_lintegral_eNorm h2.1,
        ← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp,
        ← ofReal_integral_norm_eq_lintegral_eNorm h2] at h4
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).1 h4
    refine (integral_mono_ae (integrable_condExp.sub hh).norm
      (integrable_condExp.norm.add ((hk n).sub hh).norm) ?_).trans
      ((integral_add integrable_condExp.norm ((hk n).sub hh).norm).le.trans
        (add_le_add h3 le_rfl))
    filter_upwards [hn, condExp_sub (hf n) hg m] with ω h5 h6
    have h7 : (μ[g | m]) ω - h ω =
        (k n ω - h ω) - (μ[fun ω => f n ω - g ω | m]) ω := by
      have h8 : (μ[fun ω => f n ω - g ω | m]) ω = (μ[f n | m]) ω - (μ[g | m]) ω := h6
      rw [h8, h5]
      abel
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [h7, add_comm]
    exact norm_sub_le _ _
  have h2 : ∫ ω, ‖(μ[g | m]) ω - h ω‖ ∂μ = 0 :=
    le_antisymm (ge_of_tendsto (by simpa using hfg.add hkh) h1)
      (integral_nonneg fun _ => norm_nonneg _)
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_condExp.sub hh).norm).1 h2
  filter_upwards [h3] with ω hω
  exact sub_eq_zero.1 (norm_eq_zero.1 hω)

end Limits

section Coercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem norm_inverse_le {S : H →L[ℝ] H} {c : ℝ} (hu : IsUnit S) (hc : 0 < c)
    (h : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, S u⟫) : ‖S⁻¹ʳ‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun u => ?_
  have h1 : S (S⁻¹ʳ u) = u := congrArg (fun T : H →L[ℝ] H => T u) (Ring.mul_inverse_cancel S hu)
  have h2 := h (S⁻¹ʳ u)
  rw [h1] at h2
  have h3 := real_inner_le_norm (S⁻¹ʳ u) u
  have h4 : c * ‖S⁻¹ʳ u‖ ≤ ‖u‖ := by
    rcases (norm_nonneg (S⁻¹ʳ u)).eq_or_lt with h5 | h5
    · rw [← h5, mul_zero]
      exact norm_nonneg u
    · refine le_of_mul_le_mul_left ?_ h5
      calc ‖S⁻¹ʳ u‖ * (c * ‖S⁻¹ʳ u‖) = c * ‖S⁻¹ʳ u‖ ^ 2 := by ring
        _ ≤ ‖S⁻¹ʳ u‖ * ‖u‖ := h2.trans h3
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

 
theorem exists_pos_mul_norm_sq_le [FiniteDimensional ℝ H] {J : H →L[ℝ] H}
    (hJ : ∀ u, u ≠ 0 → 0 < ⟪u, J u⟫) : ∃ c, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, J u⟫ := by
  rcases isEmpty_or_nonempty (Metric.sphere (0 : H) 1) with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      exact he.elim ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
    simp [hx]
  · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
    have := FiniteDimensional.proper_real H
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn ⟨x₀, hx₀⟩
      (f := fun x => ⟪x, J x⟫) (by fun_prop)
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    refine ⟨⟪y, J y⟫, hJ y hy0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := isMinOn_iff.1 hmin (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h
    calc ⟪y, J y⟫ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, J x⟫) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ⟪x, J x⟫ := by field_simp

end Coercive

section Assumption

variable {ι : Type*} [Fintype ι]



structure SecondMomentPosDef (P : Measure (Vec ι)) : Prop where
  integrable : Integrable (fun x : Vec ι => outer x) P
  posDef : ∀ u : Vec ι, u ≠ 0 → 0 < ⟪u, (∫ x, outer x ∂P) u⟫

theorem inner_smul_outer (g : ℝ) (x u : Vec ι) : ⟪u, (g • outer x) u⟫ = g * ⟪u, x⟫ ^ 2 := by
  change ⟪u, g • outer x u⟫ = _
  rw [inner_smul_right, inner_outer]
  ring

 
theorem SecondMomentPosDef.inner_integral_smul_pos {P : Measure (Vec ι)}
    (hP : SecondMomentPosDef P) {g : Vec ι → ℝ} (hg : ∀ x, 0 < g x)
    (hi : Integrable (fun x => g x • outer x) P) (u : Vec ι) (hu : u ≠ 0) :
    0 < ⟪u, (∫ x, g x • outer x ∂P) u⟫ := by
  have i1 : Integrable (fun x => g x * ⟪u, x⟫ ^ 2) P :=
    ((entryCLM u u).integrable_comp hi).congr (ae_of_all _ fun x => inner_smul_outer (g x) x u)
  have h1 : 0 ≤ᵐ[P] fun x => g x * ⟪u, x⟫ ^ 2 :=
    ae_of_all _ fun x => mul_nonneg (hg x).le (sq_nonneg _)
  rw [integral_entry hi u u]
  simp only [inner_smul_outer]
  refine (integral_nonneg_of_ae h1).lt_of_ne fun h2 => (hP.posDef u hu).ne' ?_
  rw [integral_entry hP.integrable u u]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h1 i1).1 h2.symm] with x hx
  have h3 : ⟪u, x⟫ ^ 2 = 0 := (mul_eq_zero.1 hx).resolve_left (hg x).ne'
  change ⟪u, outer x u⟫ = 0
  rw [inner_outer, ← sq, h3]

end Assumption

namespace ScoreFamily

section Convergence

variable {ι E : Type u} [Fintype ι] [MeasurableSpace E] (R : ScoreFamily E) (b : Vec ι)
  (A : Mat ι) (P : Measure (Vec ι)) [IsProbabilityMeasure P]

 
noncomputable def limit (ω : ℕ → Vec ι × E) : Vec ι := limUnder atTop fun k => R.coef b A k ω

@[fun_prop]
theorem measurable_limit : Measurable (R.limit b A) :=
  (StronglyMeasurable.limUnder fun k => (R.measurable_coef b A k).stronglyMeasurable).measurable

variable [StandardBorelSpace E] [Nonempty E] {A} (hA : A.IsPositive) (hu : IsUnit A)

include hA hu

theorem integral_outer_sub {j k : ℕ} (h : j ≤ k) :
    ∫ ω, outer (R.coef b A k ω - R.coef b A j ω) ∂(R.resampling b A P) =
      ∫ ω, (R.info b A j ω)⁻¹ʳ ∂(R.resampling b A P) -
        ∫ ω, (R.info b A k ω)⁻¹ʳ ∂(R.resampling b A P) := by
  have h2 := integral_congr_ae (R.condExp_outer_change b P hA hu h)
  rwa [integral_condExp ((prefixFiltration (Vec ι × E)).le j),
    integral_sub (R.integrable_inverse_info b P hA hu j) integrable_condExp,
    integral_condExp ((prefixFiltration (Vec ι × E)).le j)] at h2

 
theorem integral_norm_sq_sub {j k : ℕ} (h : j ≤ k) :
    ∫ ω, ‖R.coef b A k ω - R.coef b A j ω‖ ^ 2 ∂(R.resampling b A P) =
      ∫ ω, traceCLM (R.info b A j ω)⁻¹ʳ ∂(R.resampling b A P) -
        ∫ ω, traceCLM (R.info b A k ω)⁻¹ʳ ∂(R.resampling b A P) := by
  have h1 := congrArg traceCLM (R.integral_outer_sub b P hA hu h)
  rw [map_sub, ← traceCLM.integral_comp_comm (R.integrable_outer_sub b P hA hu j k),
    ← traceCLM.integral_comp_comm (R.integrable_inverse_info b P hA hu j),
    ← traceCLM.integral_comp_comm (R.integrable_inverse_info b P hA hu k)] at h1
  simpa only [traceCLM_outer] using h1



theorem integral_norm_sq_sub_start (N : ℕ) :
    ∫ ω, ‖R.coef b A N ω - b‖ ^ 2 ∂(R.resampling b A P) =
      traceCLM A⁻¹ʳ - ∫ ω, traceCLM (R.info b A N ω)⁻¹ʳ ∂(R.resampling b A P) := by
  have h1 := R.integral_norm_sq_sub b P hA hu (Nat.zero_le N)
  simpa only [coef_zero, info_zero, integral_const, probReal_univ, one_smul] using h1

theorem integral_traceCLM_nonneg (N : ℕ) :
    0 ≤ ∫ ω, traceCLM (R.info b A N ω)⁻¹ʳ ∂(R.resampling b A P) :=
  integral_nonneg fun ω => traceCLM_nonneg
    (isPositive_inverse (R.isPositive_info b hA N ω) (R.isUnit_info b hA hu N ω))

 
theorem integral_norm_sq_sub_start_le (N : ℕ) :
    ∫ ω, ‖R.coef b A N ω - b‖ ^ 2 ∂(R.resampling b A P) ≤ traceCLM A⁻¹ʳ := by
  rw [R.integral_norm_sq_sub_start b P hA hu N]
  linarith [R.integral_traceCLM_nonneg b P hA hu N]



theorem integral_norm_sq_coef_le (N : ℕ) :
    ∫ ω, ‖R.coef b A N ω‖ ^ 2 ∂(R.resampling b A P) ≤ ‖b‖ ^ 2 + traceCLM A⁻¹ʳ := by
  have h0 := R.memLp_coef b P hA hu N
  have hi := h0.integrable one_le_two
  have h1 (ω : ℕ → Vec ι × E) : ‖R.coef b A N ω‖ ^ 2 =
      ‖R.coef b A N ω - b‖ ^ 2 + (2 * ⟪b, R.coef b A N ω⟫ - ‖b‖ ^ 2) := by
    rw [norm_sub_sq_real, real_inner_comm b (R.coef b A N ω)]
    ring
  have h2 : Integrable (fun ω => ‖R.coef b A N ω - b‖ ^ 2) (R.resampling b A P) :=
    (h0.sub (memLp_const b)).norm.integrable_sq
  have h3 : Integrable (fun ω => 2 * ⟪b, R.coef b A N ω⟫) (R.resampling b A P) :=
    (hi.const_inner b).const_mul 2
  have h4 : Integrable (fun ω => 2 * ⟪b, R.coef b A N ω⟫ - ‖b‖ ^ 2) (R.resampling b A P) :=
    h3.sub (integrable_const _)
  have h5 : ∫ ω, ‖R.coef b A N ω‖ ^ 2 ∂(R.resampling b A P) =
      ∫ ω, ‖R.coef b A N ω - b‖ ^ 2 ∂(R.resampling b A P) + ‖b‖ ^ 2 := by
    simp only [h1]
    rw [integral_add h2 h4, integral_sub h3 (integrable_const _),
      integral_const_mul, integral_inner hi, R.integral_coef b P hA hu N, integral_const,
      probReal_univ, one_smul, real_inner_self_eq_norm_sq]
    ring
  linarith [R.integral_norm_sq_sub_start_le b P hA hu N]

 
theorem ae_exists_tendsto_inner (u : Vec ι) :
    ∀ᵐ ω ∂(R.resampling b A P), ∃ c, Tendsto (fun k => ⟪u, R.coef b A k ω⟫) atTop (𝓝 c) := by
  have hm : Martingale (fun k ω => ⟪u, R.coef b A k ω⟫) (prefixFiltration (Vec ι × E))
      (R.resampling b A P) := by
    have h0 := R.martingale_coef b P hA hu
    refine ⟨fun k => (innerSL ℝ u).continuous.comp_stronglyMeasurable (h0.1 k), @fun j k hjk => ?_⟩
    have h1 := (innerSL ℝ u).comp_condExp_comm (m := prefixFiltration (Vec ι × E) j)
      ((R.memLp_coef b P hA hu k).integrable one_le_two)
    filter_upwards [h1, h0.2 hjk] with ω h2 h3
    rw [Function.comp_apply, h3] at h2
    exact h2.symm
  have hb (k : ℕ) : eLpNorm (fun ω => ⟪u, R.coef b A k ω⟫) 1 (R.resampling b A P) ≤
      ENNReal.ofReal (‖u‖ ^ 2 + (‖b‖ ^ 2 + traceCLM A⁻¹ʳ)) := by
    have h0 := R.memLp_coef b P hA hu k
    have hi : Integrable (fun ω => ⟪u, R.coef b A k ω⟫) (R.resampling b A P) :=
      (h0.integrable one_le_two).const_inner u
    rw [eLpNorm_one_eq_lintegral_eNorm hi.1, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (integral_mono hi.norm ((integrable_const (‖u‖ ^ 2)).add h0.norm.integrable_sq)
      fun ω => ?_).trans ?_
    · have h1 := norm_inner_le_norm (𝕜 := ℝ) u (R.coef b A k ω)
      have h2 := two_mul_le_add_sq ‖u‖ ‖R.coef b A k ω‖
      have h3 := mul_nonneg (norm_nonneg u) (norm_nonneg (R.coef b A k ω))
      simp only [Pi.add_apply]
      linarith
    · rw [integral_add' (integrable_const _) h0.norm.integrable_sq, integral_const, probReal_univ,
        one_smul]
      exact add_le_add_right (R.integral_norm_sq_coef_le b P hA hu k) _
  exact hm.submartingale.exists_ae_tendsto_of_bdd ((iSup_le hb).trans_lt ENNReal.ofReal_lt_top)

 
theorem ae_tendsto_coef :
    ∀ᵐ ω ∂(R.resampling b A P), Tendsto (fun k => R.coef b A k ω) atTop (𝓝 (R.limit b A ω)) := by
  let e := EuclideanSpace.basisFun ι ℝ
  filter_upwards [ae_all_iff.2 fun i => R.ae_exists_tendsto_inner b P hA hu (e i)] with ω hω
  choose c hc using hω
  refine tendsto_nhds_limUnder ⟨∑ i, c i • e i, ?_⟩
  have h1 := tendsto_finsetSum Finset.univ fun i _ => (hc i).smul_const (e i)
  exact h1.congr fun k => e.sum_repr' _




theorem memLp_limit_sub_coef {l : ℝ}
    (hl : ∀ k, l ≤ ∫ ω, traceCLM (R.info b A k ω)⁻¹ʳ ∂(R.resampling b A P)) (j : ℕ) :
    MemLp (fun ω => R.limit b A ω - R.coef b A j ω) 2 (R.resampling b A P) ∧
      ∫ ω, ‖R.limit b A ω - R.coef b A j ω‖ ^ 2 ∂(R.resampling b A P) ≤
        ∫ ω, traceCLM (R.info b A j ω)⁻¹ʳ ∂(R.resampling b A P) - l := by
  refine CellStreams.integral_norm_sq_le_of_ae_tendsto
    (Z := fun k ω => R.coef b A (j + k) ω - R.coef b A j ω)
    (fun k => (R.memLp_coef b P hA hu (j + k)).sub (R.memLp_coef b P hA hu j)) (fun k => ?_) ?_
  · rw [R.integral_norm_sq_sub b P hA hu (Nat.le_add_right j k)]
    exact sub_le_sub_left (hl (j + k)) _
  · filter_upwards [R.ae_tendsto_coef b P hA hu] with ω hω
    have h1 := (tendsto_add_atTop_iff_nat j).2 hω
    simp only [add_comm _ j] at h1
    exact h1.sub_const _

 
theorem memLp_limit : MemLp (R.limit b A) 2 (R.resampling b A P) := by
  have h1 := (R.memLp_limit_sub_coef b P hA hu (R.integral_traceCLM_nonneg b P hA hu) 0).1
  have h2 := h1.add (memLp_const (μ := R.resampling b A P) b)
  refine h2.congr_norm (R.measurable_limit b A).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, coef_zero, sub_add_cancel]

 
theorem antitone_integral_traceCLM :
    Antitone fun k => ∫ ω, traceCLM (R.info b A k ω)⁻¹ʳ ∂(R.resampling b A P) := fun j k h => by
  have h1 := R.integral_norm_sq_sub b P hA hu h
  have h2 : 0 ≤ ∫ ω, ‖R.coef b A k ω - R.coef b A j ω‖ ^ 2 ∂(R.resampling b A P) :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

 
theorem tendsto_integral_norm_sq_sub_limit :
    Tendsto (fun k => ∫ ω, ‖R.coef b A k ω - R.limit b A ω‖ ^ 2 ∂(R.resampling b A P)) atTop
      (𝓝 0) := by
  have hb : BddBelow (Set.range fun k => ∫ ω, traceCLM (R.info b A k ω)⁻¹ʳ ∂(R.resampling b A P)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact R.integral_traceCLM_nonneg b P hA hu k⟩
  have h1 := tendsto_atTop_ciInf (R.antitone_integral_traceCLM b P hA hu) hb
  have h2 := h1.sub_const (⨅ k, ∫ ω, traceCLM (R.info b A k ω)⁻¹ʳ ∂(R.resampling b A P))
  rw [sub_self] at h2
  refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) h2
  simp only [norm_sub_rev (R.coef b A k _)]
  exact (R.memLp_limit_sub_coef b P hA hu (ciInf_le hb) k).2

theorem tendsto_integral_norm_sub_limit :
    Tendsto (fun k => ∫ ω, ‖R.coef b A k ω - R.limit b A ω‖ ∂(R.resampling b A P)) atTop
      (𝓝 0) := by
  have h1 := (R.tendsto_integral_norm_sq_sub_limit b P hA hu).sqrt
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) h1
  have h2 : MemLp (fun ω => ‖R.coef b A k ω - R.limit b A ω‖) 2 (R.resampling b A P) :=
    ((R.memLp_coef b P hA hu k).sub (R.memLp_limit b P hA hu)).norm
  have h3 := variance_nonneg (fun ω => ‖R.coef b A k ω - R.limit b A ω‖) (R.resampling b A P)
  rw [variance_eq_sub h2] at h3
  exact Real.le_sqrt_of_sq_le (sub_nonneg.1 h3)

 
theorem condExp_limit (m : ℕ) :
    (R.resampling b A P)[R.limit b A | prefixFiltration (Vec ι × E) m]
      =ᵐ[R.resampling b A P] R.coef b A m := by
  have h0 (k : ℕ) := (R.memLp_coef b P hA hu k).integrable one_le_two
  refine condExp_ae_eq_of_tendsto (k := fun _ => R.coef b A m) ((prefixFiltration _).le m) h0
    ((R.memLp_limit b P hA hu).integrable one_le_two)
    (R.tendsto_integral_norm_sub_limit b P hA hu) (fun _ => h0 m) (h0 m) (by simp) ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (R.martingale_coef b P hA hu).2 hk

 
theorem integral_limit : ∫ ω, R.limit b A ω ∂(R.resampling b A P) = b := by
  have h1 := integral_congr_ae (R.condExp_limit b P hA hu 0)
  rw [integral_condExp ((prefixFiltration (Vec ι × E)).le 0)] at h1
  rw [h1, R.integral_coef b P hA hu 0]

end Convergence

section Information

variable {ι E : Type u} [Fintype ι] [MeasurableSpace E] (R : ScoreFamily E) (b : Vec ι)



noncomputable def cutWeight (x : Vec ι) : ℝ := min (R.weight ⟪b, x⟫) (1 + ‖x‖ ^ 2)⁻¹

theorem cutWeight_pos (x : Vec ι) : 0 < R.cutWeight b x := lt_min (R.weight_pos _) (by positivity)

theorem cutWeight_le (x : Vec ι) : R.cutWeight b x ≤ R.weight ⟪b, x⟫ := min_le_left _ _

theorem measurable_cutWeight : Measurable (R.cutWeight b) := by
  have h1 : Measurable fun x : Vec ι => R.weight ⟪b, x⟫ := R.measurable_weight.comp (by fun_prop)
  have h2 : Measurable fun x : Vec ι => (1 + ‖x‖ ^ 2)⁻¹ := by fun_prop
  exact h1.min h2

theorem norm_cutWeight_smul_outer_le (x : Vec ι) : ‖R.cutWeight b x • outer x‖ ≤ 1 := by
  rw [norm_smul, norm_outer, Real.norm_of_nonneg (R.cutWeight_pos b x).le]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
  rw [inv_mul_eq_div, div_le_one (by positivity)]
  linarith

theorem measurable_cutWeight_smul_outer : Measurable fun x : Vec ι => R.cutWeight b x • outer x :=
  (R.measurable_cutWeight b).smul continuous_outer.measurable

theorem integrable_cutWeight_smul_outer (P : Measure (Vec ι)) [IsFiniteMeasure P] :
    Integrable (fun x : Vec ι => R.cutWeight b x • outer x) P :=
  (integrable_const (1 : ℝ)).mono' (R.measurable_cutWeight_smul_outer b).aestronglyMeasurable
    (ae_of_all _ (R.norm_cutWeight_smul_outer_le b))

variable {A : Mat ι}

 
theorem inner_sum_cutWeight_le (hA : A.IsPositive) (k : ℕ) (ω : ℕ → Vec ι × E) (u : Vec ι) :
    ⟪u, (∑ j ∈ Finset.range k, R.cutWeight b (ω j).1 • outer (ω j).1) u⟫ ≤
      ⟪u, R.info b A k ω u⟫ := by
  induction k with
  | zero => simpa [info_zero] using hA.inner_nonneg_right u
  | succ k ih =>
    have h1 : ⟪u, R.info b A (k + 1) ω u⟫ =
        ⟪u, R.info b A k ω u⟫ + R.weight ⟪b, (ω k).1⟫ * ⟪u, (ω k).1⟫ ^ 2 := by
      rw [info_succ, ← inner_smul_outer]
      exact inner_add_right _ _ _
    have h2 : ⟪u, (∑ j ∈ Finset.range (k + 1), R.cutWeight b (ω j).1 • outer (ω j).1) u⟫ =
        ⟪u, (∑ j ∈ Finset.range k, R.cutWeight b (ω j).1 • outer (ω j).1) u⟫ +
          R.cutWeight b (ω k).1 * ⟪u, (ω k).1⟫ ^ 2 := by
      rw [Finset.sum_range_succ, ← inner_smul_outer]
      exact inner_add_right _ _ _
    rw [h1, h2]
    exact add_le_add ih (mul_le_mul_of_nonneg_right (R.cutWeight_le b _) (sq_nonneg _))

variable (P : Measure (Vec ι)) [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]

 
theorem pairwise_indepFun_covariate (b : Vec ι) (A : Mat ι) :
    Pairwise fun j k : ℕ =>
      IndepFun (fun ω : ℕ → Vec ι × E => (ω j).1) (fun ω => (ω k).1) (R.resampling b A P) := by
  have h {j k : ℕ} (hjk : j < k) :
      IndepFun (fun ω : ℕ → Vec ι × E => (ω j).1) (fun ω => (ω k).1) (R.resampling b A P) :=
    (R.hasLaw_covariate b A P k).2.comp (φ := fun h : Fin k → Vec ι × E => (h ⟨j, hjk⟩).1)
      (ψ := id) (by fun_prop) measurable_id
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact h h1
  · exact (h h1).symm

 
theorem ae_tendsto_average_cutWeight (b : Vec ι) (A : Mat ι) :
    ∀ᵐ ω ∂(R.resampling b A P), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
      ∑ k ∈ Finset.range n, R.cutWeight b (ω k).1 • outer (ω k).1) atTop
        (𝓝 (∫ x, R.cutWeight b x • outer x ∂P)) := by
  have hm := R.measurable_cutWeight_smul_outer b
  have hl (k : ℕ) := (R.hasLaw_covariate b A P k).1
  have h1 := strong_law_ae (μ := R.resampling b A P)
    (fun k ω => R.cutWeight b (ω k).1 • outer (ω k).1)
    ((hl 0).integrable_comp (R.integrable_cutWeight_smul_outer b P))
    (fun j k hjk => (R.pairwise_indepFun_covariate P b A hjk).comp hm hm)
    (fun k => ((hl k).identDistrib (hl 0)).comp hm)
  have h2 : ∫ ω, R.cutWeight b (ω 0).1 • outer (ω 0).1 ∂(R.resampling b A P) =
      ∫ x, R.cutWeight b x • outer x ∂P :=
    (hl 0).integral_comp hm.aestronglyMeasurable
  rwa [h2] at h1

end Information

section LimitCovariance

variable {ι E : Type u} [Fintype ι] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (R : ScoreFamily E) (b : Vec ι) {A : Mat ι} {P : Measure (Vec ι)} [IsProbabilityMeasure P]
  (hA : A.IsPositive) (hu : IsUnit A)

include hA hu

 
theorem ae_tendsto_inverse_info (hP : SecondMomentPosDef P) :
    ∀ᵐ ω ∂(R.resampling b A P), Tendsto (fun N => (R.info b A N ω)⁻¹ʳ) atTop (𝓝 0) := by
  obtain ⟨c, hc, hJ⟩ := exists_pos_mul_norm_sq_le (hP.inner_integral_smul_pos (R.cutWeight_pos b)
    (R.integrable_cutWeight_smul_outer b P))
  filter_upwards [R.ae_tendsto_average_cutWeight P b A] with ω hω
  set J := ∫ x, R.cutWeight b x • outer x ∂P with hJ'
  have h0 : Tendsto (fun N : ℕ => (N * (c / 2) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hc)).inv_tendsto_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [(Metric.tendsto_nhds.1 hω) (c / 2) (half_pos hc), eventually_gt_atTop 0]
    with N hN hN0
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  refine norm_inverse_le (R.isUnit_info b hA hu N ω) (mul_pos hN1 (half_pos hc)) fun u => ?_
  refine le_trans ?_ (R.inner_sum_cutWeight_le b hA N ω u)
  set S := ∑ j ∈ Finset.range N, R.cutWeight b (ω j).1 • outer (ω j).1 with hS
  have h1 : ⟪u, S u⟫ = N * ⟪u, ((N : ℝ)⁻¹ • S) u⟫ := by
    change _ = N * ⟪u, (N : ℝ)⁻¹ • S u⟫
    rw [inner_smul_right, mul_inv_cancel_left₀ hN1.ne']
  have h2 : ⟪u, J u⟫ - ⟪u, ((N : ℝ)⁻¹ • S) u⟫ ≤ c / 2 * ‖u‖ ^ 2 := by
    rw [← inner_sub_apply]
    calc ⟪u, (J - (N : ℝ)⁻¹ • S) u⟫ ≤ ‖u‖ * ‖(J - (N : ℝ)⁻¹ • S) u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (c / 2 * ‖u‖) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _)
          rw [← dist_eq_norm, dist_comm]
          exact hN.le
      _ = c / 2 * ‖u‖ ^ 2 := by ring
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hN1.le
  linarith [hJ u]

 
theorem tendsto_integral_norm_inverse_info (hP : SecondMomentPosDef P) :
    Tendsto (fun N => ∫ ω, ‖(R.info b A N ω)⁻¹ʳ‖ ∂(R.resampling b A P)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := R.resampling b A P)
    (F := fun N ω => ‖(R.info b A N ω)⁻¹ʳ‖) (f := fun _ => 0) (fun _ => ‖A⁻¹ʳ‖)
    (fun N => (R.integrable_inverse_info b P hA hu N).norm.1) (integrable_const _)
    (fun N => ae_of_all _ fun ω => by
      rw [norm_norm]
      exact R.norm_inverse_info_le b hA hu N ω) ?_
  · simpa using h1
  · filter_upwards [R.ae_tendsto_inverse_info b hA hu hP] with ω hω
    simpa using hω.norm



theorem tendsto_integral_inverse_info (hP : SecondMomentPosDef P) :
    Tendsto (fun N => ∫ ω, (R.info b A N ω)⁻¹ʳ ∂(R.resampling b A P)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun _ => norm_integral_le_integral_norm _)
    (R.tendsto_integral_norm_inverse_info b hA hu hP)




theorem condExp_outer_limit_sub (hP : SecondMomentPosDef P) (m : ℕ) :
    (R.resampling b A P)[fun ω => outer (R.limit b A ω - R.coef b A m ω) |
        prefixFiltration (Vec ι × E) m] =ᵐ[R.resampling b A P] fun ω => (R.info b A m ω)⁻¹ʳ := by
  have hd (N : ℕ) : MemLp (fun ω => R.coef b A N ω - R.coef b A m ω) 2 (R.resampling b A P) :=
    (R.memLp_coef b P hA hu N).sub (R.memLp_coef b P hA hu m)
  have hl : MemLp (fun ω => R.limit b A ω - R.coef b A m ω) 2 (R.resampling b A P) :=
    (R.memLp_limit b P hA hu).sub (R.memLp_coef b P hA hu m)
  have hi (N : ℕ) := R.integrable_inverse_info b P hA hu N
  refine condExp_ae_eq_of_tendsto (f := fun N ω => outer (R.coef b A N ω - R.coef b A m ω))
    (k := fun N ω => (R.info b A m ω)⁻¹ʳ - ((R.resampling b A P)[fun ω => (R.info b A N ω)⁻¹ʳ |
      prefixFiltration (Vec ι × E) m]) ω) ((prefixFiltration _).le m)
    (fun N => integrable_outer (hd N)) (integrable_outer hl) ?_
    (fun N => (hi m).sub integrable_condExp) (hi m) ?_ ?_
  · refine tendsto_integral_norm_outer_sub hd hl ?_
    simp only [sub_sub_sub_cancel_right]
    exact R.tendsto_integral_norm_sq_sub_limit b P hA hu
  · simp only [sub_sub_cancel_left, norm_neg]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun N => integral_norm_condExp_le _) (R.tendsto_integral_norm_inverse_info b hA hu hP)
  · filter_upwards [eventually_ge_atTop m] with N hN
    exact R.condExp_outer_change b P hA hu hN



theorem integral_outer_limit_sub (hP : SecondMomentPosDef P) (m : ℕ) :
    ∫ ω, outer (R.limit b A ω - R.coef b A m ω) ∂(R.resampling b A P) =
      ∫ ω, (R.info b A m ω)⁻¹ʳ ∂(R.resampling b A P) := by
  rw [← integral_condExp ((prefixFiltration (Vec ι × E)).le m)]
  exact integral_congr_ae (R.condExp_outer_limit_sub b hA hu hP m)

end LimitCovariance

section Posterior

variable {ι E : Type u} [Fintype ι] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (R : ScoreFamily E) (b : Vec ι)



noncomputable def posterior (A : Mat ι) (P : Measure (Vec ι)) [IsProbabilityMeasure P] :
    Measure (Vec ι) := (R.resampling b A P).map (R.limit b A)

variable {A : Mat ι} {P : Measure (Vec ι)} [IsProbabilityMeasure P]

instance : IsProbabilityMeasure (R.posterior b A P) :=
  inferInstanceAs (IsProbabilityMeasure ((R.resampling b A P).map (R.limit b A)))

theorem memLp_posterior (hA : A.IsPositive) (hu : IsUnit A) :
    MemLp id 2 (R.posterior b A P) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (R.measurable_limit b A).aemeasurable).2
    (R.memLp_limit b P hA hu)

 
theorem integral_posterior (hA : A.IsPositive) (hu : IsUnit A) :
    ∫ β, β ∂(R.posterior b A P) = b := by
  have h1 : AEStronglyMeasurable (fun β : Vec ι => β) ((R.resampling b A P).map (R.limit b A)) :=
    aestronglyMeasurable_id
  rw [posterior, integral_map (R.measurable_limit b A).aemeasurable h1]
  exact R.integral_limit b P hA hu

 
theorem integral_outer_posterior (hA : A.IsPositive) (hu : IsUnit A) (hP : SecondMomentPosDef P) :
    ∫ β, outer (β - b) ∂(R.posterior b A P) = A⁻¹ʳ := by
  have h1 : AEStronglyMeasurable (fun β : Vec ι => outer (β - b)) (R.posterior b A P) :=
    (continuous_outer.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [posterior, integral_map (R.measurable_limit b A).aemeasurable h1]
  have h2 := R.integral_outer_limit_sub b hA hu hP 0
  simpa only [coef_zero, info_zero, integral_const, probReal_univ, one_smul] using h2



theorem covarianceBilin_posterior (hA : A.IsPositive) (hu : IsUnit A) (hP : SecondMomentPosDef P)
    (u v : Vec ι) : covarianceBilin (R.posterior b A P) u v = ⟪u, A⁻¹ʳ v⟫ := by
  have h0 := R.memLp_posterior b (P := P) hA hu
  have h1 : Integrable (fun β : Vec ι => outer (β - b)) (R.posterior b A P) :=
    integrable_outer (h0.sub (memLp_const b))
  rw [covarianceBilin_apply h0, ← R.integral_outer_posterior b hA hu hP, integral_entry h1 u v]
  simp only [id_eq, R.integral_posterior b hA hu]
  exact integral_congr_ae (ae_of_all _ fun β => (inner_outer u v (β - b)).symm)



theorem moments_posterior_eq (hA : A.IsPositive) (hu : IsUnit A) (hP : SecondMomentPosDef P)
    {Q : Measure (Vec ι)} [IsProbabilityMeasure Q] (hQ : SecondMomentPosDef Q) :
    ∫ β, β ∂(R.posterior b A P) = ∫ β, β ∂(R.posterior b A Q) ∧
      covarianceBilin (R.posterior b A P) = covarianceBilin (R.posterior b A Q) := by
  refine ⟨(R.integral_posterior b hA hu).trans (R.integral_posterior b hA hu).symm, ?_⟩
  ext u v
  rw [R.covarianceBilin_posterior b hA hu hP, R.covarianceBilin_posterior b hA hu hQ]




theorem moments_posterior_startInfo [DecidableEq ι] {n : ℕ} (X : Fin n → Vec ι) {D : ι → ℝ}
    (hD : ∀ i, 0 ≤ D i) (hu : IsUnit (R.startInfo b X D)) (hP : SecondMomentPosDef P) :
    ∫ β, β ∂(R.posterior b (R.startInfo b X D) P) = b ∧
      ∫ β, outer (β - b) ∂(R.posterior b (R.startInfo b X D) P) = (R.startInfo b X D)⁻¹ʳ :=
  have hA := R.isPositive_startInfo b X hD
  ⟨R.integral_posterior b hA hu, R.integral_outer_posterior b hA hu hP⟩

end Posterior

end ScoreFamily

end CovarianceLoss.DesignScore
