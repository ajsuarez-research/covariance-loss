import CovarianceLoss.CellStreams.CharFunLimit
import CovarianceLoss.CellStreams.ProcessLimit
import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.Interior.Projections


















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Compare

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

 
theorem norm_integral_cexp_sub_le {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hi : Integrable (fun ω => X ω - Y ω) μ) :
    ‖∫ ω, Complex.exp (X ω * Complex.I) ∂μ - ∫ ω, Complex.exp (Y ω * Complex.I) ∂μ‖ ≤
      ∫ ω, |X ω - Y ω| ∂μ := by
  have h1 {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) :
      Integrable (fun ω => Complex.exp (Z ω * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← integral_sub (h1 hX) (h1 hY)]
  exact (norm_integral_le_integral_norm _).trans (integral_mono ((h1 hX).sub (h1 hY)).norm hi.abs
    fun ω => Interior.norm_exp_mul_I_sub_le _ _)

end Compare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {E : Type u} [MeasurableSpace E]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p] (hΦ : StronglyMeasurable Φ)
  (hB : ∀ y, ‖Φ y‖ ≤ B) [StandardBorelSpace E] [Nonempty E] {α c : ℝ} (hα : 0 ≤ α) (hc0 : 0 ≤ c)
  (hc1 : c ≤ 1) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
  (hbm : ∀ n, b n = α + m n) (S : ℕ → ProbabilityMeasure E)
  (hS : Tendsto (fun n => ∫ z, Φ z ∂(S n : Measure E)) atTop (𝓝 (∫ z, Φ z ∂p)))
  (hC : Tendsto (fun n => traceNorm (featureCovariance (S n : Measure E) Φ -
    featureCovariance p Φ)) atTop (𝓝 0))
  {T : ℕ → (ℕ → E) → H} (hTm : ∀ n, StronglyMeasurable (T n))
  (hT : ∀ n, ∀ᵐ y ∂processLaw (hb n) hc0 hc1 (S n),
    Tendsto (fun k => ∫ z, Φ z ∂localState (b n) c (S n) y k) atTop (𝓝 (T n y)))

include hΦ hB hα hm hbm hS hC hTm hT in


theorem tendsto_charFun_process (u : H) :
    Tendsto (fun n => charFun ((processLaw (hb n) hc0 hc1 (S n)).map fun y =>
      √(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E))) u) atTop
      (𝓝 (Complex.exp (-(⟪(c ^ 2 • featureCovariance p Φ) u, u⟫ / 2 : ℝ)))) := by
  have hf : StronglyMeasurable fun z => ⟪u, Φ z⟫ := stronglyMeasurable_const.inner hΦ
  have hfB (z : E) : ‖⟪u, Φ z⟫‖ ≤ ‖u‖ * B :=
    (norm_inner_le_norm u (Φ z)).trans (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg u))
  have hV0 : 0 ≤ c ^ 2 * featureVariance p fun z => ⟪u, Φ z⟫ :=
    mul_nonneg (sq_nonneg _) (featureVariance_nonneg hf hfB p)
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q := integrable_of_norm_le hΦ hB q
  have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (tendsto_truncated_process hΦ hB hα hc0 hc1 hm hb hbm S hS hC u)) 1
  simp only [Measure.coe_toProbabilityMeasure] at h1
  have h2 : charFun (gaussianReal 0 (c ^ 2 * featureVariance p fun z => ⟪u, Φ z⟫).toNNReal) 1 =
      Complex.exp (-(⟪(c ^ 2 • featureCovariance p Φ) u, u⟫ / 2 : ℝ)) := by
    rw [charFun_gaussianReal, smul_apply, real_inner_smul_left,
      featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB p), Real.coe_toNNReal _ hV0]
    push_cast
    ring_nf
  rw [h2] at h1
  set D : ℕ → (ℕ → E) → ℝ := fun n y =>
    ⟪u, T n y⟫ - ∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y (m n ^ 2) with hD
  have hT' (n : ℕ) : ∀ᵐ y ∂processLaw (hb n) hc0 hc1 (S n), Tendsto (fun k =>
      ∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y k) atTop (𝓝 ⟪u, T n y⟫) := by
    filter_upwards [hT n] with y hy
    refine ((tendsto_const_nhds (x := u)).inner hy).congr fun k => ?_
    have hq := isProbabilityMeasure_localState (z := y) (S₀ := (S n : Measure E)) (hb n) hc0 hc1 k
    exact (integral_inner (hi _) u).symm
  have hDL (n : ℕ) : MemLp (D n) 2 (processLaw (hb n) hc0 hc1 (S n)) := by
    have h3 := (integral_norm_sq_terminal_le (hb n) hc0 hc1 (S n) hf hfB (hT' n)).1.sub
      ((boundedMartingale_process (hb n) hc0 hc1 (S n) hf hfB).memLp (m n ^ 2) 2)
    refine (memLp_congr_ae (ae_of_all _ fun y => ?_)).1 h3
    simp [hD]
  have hD2 (n : ℕ) : ∫ y, (√(m n : ℝ) * D n y) ^ 2 ∂processLaw (hb n) hc0 hc1 (S n) ≤
      4 * c ^ 2 * (‖u‖ * B) ^ 2 * ((m n : ℝ) / (α + m n + (m n ^ 2 : ℕ))) := by
    have h3 := integral_norm_sq_terminal_sub_le (hb n) hc0 hc1 (S n) hf hfB (hT' n) (m n ^ 2)
    simp only [mul_pow (√(m n : ℝ)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m n))]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h3) (Nat.cast_nonneg _)).trans
      (le_of_eq ?_)
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hD, Real.norm_eq_abs, sq_abs]
    · rw [hbm n]
      ring
  have h4 : Tendsto (fun n => √(4 * c ^ 2 * (‖u‖ * B) ^ 2 *
      ((m n : ℝ) / (α + m n + (m n ^ 2 : ℕ))))) atTop (𝓝 0) := by
    have h5 := (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_div_truncation hα hm).const_mul (4 * c ^ 2 * (‖u‖ * B) ^ 2))
    rw [mul_zero, Real.sqrt_zero] at h5
    exact h5
  have hMm (n : ℕ) : Measurable fun y : ℕ → E => √(m n : ℝ) *
      (∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y (m n ^ 2) -
        ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E)) :=
    ((((stronglyMeasurable_process (hb n) hc0 hc1 (S n) hf (m n ^ 2)).mono
      ((prefixFiltration E).le _)).sub stronglyMeasurable_const).const_mul _).measurable
  have hZm (n : ℕ) : Measurable fun y : ℕ → E =>
      √(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E)) :=
    (((hTm n).sub stronglyMeasurable_const).const_smul _).measurable
  have h6 (n : ℕ) : ‖charFun ((processLaw (hb n) hc0 hc1 (S n)).map fun y =>
      √(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E))) u -
        charFun ((processLaw (hb n) hc0 hc1 (S n)).map fun y => √(m n : ℝ) *
          (∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y (m n ^ 2) -
            ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E))) 1‖ ≤
      √(4 * c ^ 2 * (‖u‖ * B) ^ 2 * ((m n : ℝ) / (α + m n + (m n ^ 2 : ℕ)))) := by
    have h7 (y : ℕ → E) : ⟪√(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E)), u⟫ =
        √(m n : ℝ) * (⟪u, T n y⟫ - ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E)) := by
      rw [real_inner_smul_left, real_inner_comm, inner_sub_right, integral_inner (hi _)]
    have h8 (y : ℕ → E) : √(m n : ℝ) * (⟪u, T n y⟫ - ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E)) -
        √(m n : ℝ) * (∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y (m n ^ 2) -
          ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E)) = √(m n : ℝ) * D n y := by
      rw [hD]
      ring
    rw [charFun_apply, charFun_apply_real, integral_map (hZm n).aemeasurable (by fun_prop),
      integral_map (hMm n).aemeasurable (by fun_prop)]
    simp only [h7, Complex.ofReal_one, one_mul]
    refine (norm_integral_cexp_sub_le (Y := fun y => √(m n : ℝ) *
      (∫ z, ⟪u, Φ z⟫ ∂localState (b n) c (S n) y (m n ^ 2) - ∫ z, ⟪u, Φ z⟫ ∂(S n : Measure E)))
        ?_ (hMm n).aemeasurable ?_).trans ?_
    · exact ((((stronglyMeasurable_const (b := u)).inner (hTm n)).sub
        stronglyMeasurable_const).const_mul _).measurable.aemeasurable
    · simp only [h8]
      exact ((hDL n).integrable one_le_two).const_mul _
    · simp only [h8]
      exact integral_abs_le_sqrt ((hDL n).const_mul _) (hD2 n)
  have h9 := (squeeze_zero_norm h6 h4).add h1
  rw [zero_add] at h9
  refine h9.congr fun n => ?_
  ring

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
include hΦ hB hα hbm hT in


theorem integral_norm_sq_clm_process_le (L : H →L[ℝ] H) (n : ℕ) :
    MemLp (fun y => L (√(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E)))) 2
        (processLaw (hb n) hc0 hc1 (S n)) ∧
      ∫ y, ‖L (√(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E)))‖ ^ 2
          ∂processLaw (hb n) hc0 hc1 (S n) ≤
        c ^ 2 * featureVariance (S n : Measure E) fun z => L (Φ z) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q := integrable_of_norm_le hΦ hB q
  have hLm : StronglyMeasurable fun z => L (Φ z) := L.continuous.comp_stronglyMeasurable hΦ
  have hLB (z : E) : ‖L (Φ z)‖ ≤ ‖L‖ * B :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _))
  have hLT : ∀ᵐ y ∂processLaw (hb n) hc0 hc1 (S n), Tendsto (fun k =>
      ∫ z, L (Φ z) ∂localState (b n) c (S n) y k) atTop (𝓝 (L (T n y))) := by
    filter_upwards [hT n] with y hy
    refine ((L.continuous.tendsto _).comp hy).congr fun k => ?_
    have hq := isProbabilityMeasure_localState (z := y) (S₀ := (S n : Measure E)) (hb n) hc0 hc1 k
    exact (L.integral_comp_comm (hi _)).symm
  obtain ⟨h1, h2⟩ := integral_norm_sq_terminal_le (hb n) hc0 hc1 (S n) hLm hLB hLT
  have h3 (y : ℕ → E) : L (√(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E))) =
      √(m n : ℝ) • (L (T n y) - ∫ z, L (Φ z) ∂(S n : Measure E)) := by
    rw [map_smul, map_sub, L.integral_comp_comm (hi _)]
  have h4 := featureVariance_nonneg hLm hLB (S n : Measure E)
  simp only [h3]
  refine ⟨h1.const_smul _, ?_⟩
  simp only [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m n))]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h4
  rw [mul_div_assoc', div_le_iff₀ (hb n), mul_comm, hbm n]
  nlinarith [mul_nonneg (sq_nonneg c) hα]

include hΦ hB hα hm hbm hS hC hTm hT in



theorem exists_process_limit :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = c ^ 2 • featureCovariance p Φ ∧
      Tendsto (fun n => ((processLaw (hb n) hc0 hc1 (S n)).map fun y =>
        √(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E))).toProbabilityMeasure) atTop (𝓝 N) := by
  have hZm (n : ℕ) : Measurable fun y : ℕ → E =>
      √(m n : ℝ) • (T n y - ∫ z, Φ z ∂(S n : Measure E)) :=
    (((hTm n).sub stronglyMeasurable_const).const_smul _).measurable
  have h2 := integral_norm_sq_clm_process_le hΦ hB hα hc0 hc1 hb hbm S hT
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have hw : Countable w := countable_orthonormal e.orthonormal
  refine exists_gaussian_limit_of_charFun
    ((featureCovariance_positive p Φ).smul_of_nonneg (sq_nonneg c)) ?_ fun u => ?_
  · refine tight_of_projection_tails e.orthonormal (fun n => ?_)
      ⟨c ^ 2 * B ^ 2, Eventually.of_forall fun n => ?_⟩ fun t ht => ?_
    · rw [Measure.coe_toProbabilityMeasure,
        memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable
          (hZm n).aemeasurable]
      exact (h2 (ContinuousLinearMap.id ℝ H) n).1
    · rw [Measure.coe_toProbabilityMeasure, integral_map (hZm n).aemeasurable (by fun_prop)]
      refine ((h2 (ContinuousLinearMap.id ℝ H) n).2).trans ?_
      exact mul_le_mul_of_nonneg_left (featureVariance_le hB _) (sq_nonneg _)
    · obtain ⟨s, hs⟩ := exists_residual_le_of_traceNorm (q := fun n => (S n : Measure E)) hΦ hB hC e
        (c := t / (c ^ 2 + 1)) (by positivity)
      refine ⟨s, hs.mono fun n hn => ?_⟩
      rw [Measure.coe_toProbabilityMeasure, integral_map (hZm n).aemeasurable (by fun_prop)]
      have h3 := (h2 (residualMap e s) n).2
      simp only [residualMap_apply] at h3 hn
      refine h3.trans ((mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  · exact tendsto_charFun_process hΦ hB hα hc0 hc1 hm hb hbm S hS hC hTm hT u

end CovarianceLoss.CellStreams
