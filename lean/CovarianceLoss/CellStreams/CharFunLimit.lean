import CovarianceLoss.CellStreams.LabelPath
import CovarianceLoss.ContinuationLimit.HilbertLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence




















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Character

theorem norm_charFun_integrand_le_one (u x : H) :
    ‖innerProbChar u x‖ ≤ 1 := by
  rw [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]

theorem innerProbChar_add (u x y : H) :
    innerProbChar u (x + y) = innerProbChar u x * innerProbChar u y := by
  rw [innerProbChar_apply, innerProbChar_apply, innerProbChar_apply, ← Complex.exp_add,
    inner_add_left, Complex.ofReal_add, add_mul]

end Character

section Conditioning

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]




theorem tendsto_charFun_add {D : ℕ → Ω₁ → H} {W : ℕ → Ω₁ → Ω₂ → H}
    (hW : ∀ n, Measurable fun q : Ω₁ × Ω₂ => W n q.1 q.2) {ND NW : ProbabilityMeasure H}
    (hDlim : TendstoInDistribution D atTop id (fun _ => μ₁) (ND : Measure H))
    (hWlim : ∀ᵐ l ∂μ₁, TendstoInDistribution (fun n => W n l) atTop id (fun _ => μ₂)
      (NW : Measure H)) (hD : ∀ n, Measurable (D n)) (u : H) :
    Tendsto (fun n => charFun ((μ₁.prod μ₂).map fun q => D n q.1 + W n q.1 q.2) u) atTop
      (𝓝 (charFun (ND : Measure H) u * charFun (NW : Measure H) u)) := by
  set e : H →ᵇ ℂ := innerProbChar u with he
  have hem : Measurable e := e.continuous.measurable
  have h1 (n : ℕ) : charFun ((μ₁.prod μ₂).map fun q => D n q.1 + W n q.1 q.2) u =
      ∫ l, e (D n l) * ∫ y, e (W n l y) ∂μ₂ ∂μ₁ := by
    have hm : Measurable fun q : Ω₁ × Ω₂ => D n q.1 + W n q.1 q.2 :=
      ((hD n).comp measurable_fst).add (hW n)
    have hint : Integrable (fun q : Ω₁ × Ω₂ => innerProbChar u (D n q.1 + W n q.1 q.2))
        (μ₁.prod μ₂) := Integrable.of_bound (hem.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun q => norm_charFun_integrand_le_one u _)
    rw [charFun_eq_integral_innerProbChar, integral_map hm.aemeasurable (by fun_prop),
      integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    beta_reduce
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => innerProbChar_add u _ _)
  have h2 : Tendsto (fun n => ∫ l, e (D n l) ∂μ₁) atTop (𝓝 (charFun (ND : Measure H) u)) := by
    rw [charFun_eq_integral_innerProbChar]
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hDlim.forall_aemeasurable
      hDlim.aemeasurable_limit).1 hDlim e
  have h3 : ∀ᵐ l ∂μ₁, Tendsto (fun n => ∫ y, e (W n l y) ∂μ₂) atTop
      (𝓝 (charFun (NW : Measure H) u)) := by
    filter_upwards [hWlim] with l hl
    rw [charFun_eq_integral_innerProbChar]
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hl.forall_aemeasurable
      hl.aemeasurable_limit).1 hl e
  have h4 (n : ℕ) : StronglyMeasurable fun l => ∫ y, e (W n l y) ∂μ₂ :=
    ((hem.comp (hW n)).stronglyMeasurable).integral_prod_right'
  have h5 (n : ℕ) (l : Ω₁) : ‖∫ y, e (W n l y) ∂μ₂‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ₂)
      (ae_of_all _ fun y => norm_charFun_integrand_le_one u (W n l y))
  set ψ := charFun (NW : Measure H) u with hψ
  have h6 : ‖ψ‖ ≤ 1 := norm_charFun_le_one u
  have h7 : Tendsto (fun n => ∫ l, e (D n l) * (∫ y, e (W n l y) ∂μ₂ - ψ) ∂μ₁) atTop (𝓝 0) := by
    have h8 := tendsto_integral_of_dominated_convergence (μ := μ₁)
      (F := fun n l => e (D n l) * (∫ y, e (W n l y) ∂μ₂ - ψ)) (f := fun _ => 0) (fun _ => 2)
      (fun n => ((hem.comp (hD n)).stronglyMeasurable.mul
        ((h4 n).sub stronglyMeasurable_const)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun l => by
        rw [norm_mul]
        have h9 := norm_sub_le (∫ y, e (W n l y) ∂μ₂) ψ
        calc ‖e (D n l)‖ * ‖∫ y, e (W n l y) ∂μ₂ - ψ‖ ≤ 1 * 2 :=
              mul_le_mul (norm_charFun_integrand_le_one u _) (by linarith [h5 n l]) (norm_nonneg _)
                zero_le_one
          _ = 2 := one_mul 2) (by
        filter_upwards [h3] with l hl
        have h9 := (hl.sub_const ψ).norm
        rw [sub_self, norm_zero] at h9
        refine squeeze_zero_norm (fun n => ?_) h9
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_integrand_le_one u _))
    simpa using h8
  have h10 := h7.add (h2.mul_const ψ)
  rw [zero_add] at h10
  refine h10.congr fun n => ?_
  rw [h1, ← integral_mul_const, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun l => ?_)
    beta_reduce
    ring
  · exact Integrable.of_bound ((hem.comp (hD n)).stronglyMeasurable.mul
      ((h4 n).sub stronglyMeasurable_const)).aestronglyMeasurable (1 * (1 + 1))
      (ae_of_all _ fun l => by
        rw [norm_mul]
        exact mul_le_mul (norm_charFun_integrand_le_one u _)
          ((norm_sub_le _ _).trans (add_le_add (h5 n l) h6)) (norm_nonneg _) zero_le_one)
  · exact Integrable.of_bound ((hem.comp (hD n)).stronglyMeasurable.mul
      stronglyMeasurable_const).aestronglyMeasurable (1 * 1) (ae_of_all _ fun l => by
        rw [norm_mul]
        exact mul_le_mul (norm_charFun_integrand_le_one u _) h6 (norm_nonneg _) zero_le_one)

end Conditioning

section Tight

variable [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]




theorem exists_gaussian_limit_of_charFun {μ : ℕ → ProbabilityMeasure H} {C : H →L[ℝ] H}
    (hC : C.IsPositive) (ht : IsTightMeasureSet (Set.range fun n => (μ n : Measure H)))
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure H) t) atTop
      (𝓝 (Complex.exp (-(⟪C t, t⟫ / 2 : ℝ))))) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = C ∧ Tendsto μ atTop (𝓝 N) := by
  have h0 (u : H) : 0 ≤ ⟪C u, u⟫ := hC.inner_nonneg_left u
  have h2 (P : ProbabilityMeasure H) (u : H) (s : ℝ) :
      charFun ((P.map fun x => ⟪u, x⟫ : ProbabilityMeasure ℝ) : Measure ℝ) s =
        charFun (P : Measure H) (s • u) := by
    have hm : Measurable fun x : H => ⟪u, x⟫ := by fun_prop
    rw [ProbabilityMeasure.toMeasure_map, charFun_apply_real, charFun_apply,
      integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [real_inner_smul_right, real_inner_comm]
    push_cast
    rfl
  have h1 (u : H) : Tendsto (fun n => (μ n).map fun x => ⟪u, x⟫) atTop
      (𝓝 (gaussianReal 0 (⟪C u, u⟫).toNNReal).toProbabilityMeasure) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun s => ?_
    simp only [h2, Measure.coe_toProbabilityMeasure]
    convert h (s • u) using 2
    rw [charFun_gaussianReal, map_smul, real_inner_smul_left, real_inner_smul_right,
      Real.coe_toNNReal _ (h0 u)]
    push_cast
    ring_nf
  obtain ⟨N, hN, hlim⟩ := limit_of_tight_inner_laws ht h1
  have h3 (t : H) : charFun (N : Measure H) t = Complex.exp (-(⟪C t, t⟫ / 2 : ℝ)) := by
    have h4 := h2 N t 1
    rw [hN, Measure.coe_toProbabilityMeasure, one_smul, charFun_gaussianReal,
      Real.coe_toNNReal _ (h0 t)] at h4
    rw [← h4]
    push_cast
    ring_nf
  obtain ⟨h5, h6, h7⟩ := gaussian_of_charFun hC h3
  exact ⟨N, h5, h6, h7, hlim⟩

variable {ι : Type*}

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
 
theorem tendsto_residual_vector (b : HilbertBasis ι ℝ H) (x : H) :
    Tendsto (fun s : Finset ι => ‖residualMap b s x‖ ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : Finset ι => ∑ j ∈ s, ⟪b j, x⟫ • b j) atTop (𝓝 x) := by
    have h2 := b.hasSum_repr x
    simp only [HilbertBasis.repr_apply_apply] at h2
    exact h2
  have h3 := ((h1.const_sub x).norm).pow 2
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at h3
  exact h3.congr fun s => by rw [residualMap_apply]

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
theorem norm_residualMap_le {b : ι → H} (hb : Orthonormal ℝ b) (s : Finset ι) (x : H) :
    ‖residualMap b s x‖ ≤ ‖x‖ := by
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
  rw [residualMap_apply, projection_residual hb]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ s) => sq_nonneg ‖⟪b j, x⟫‖]

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
 
theorem tendsto_residual_integral [Countable ι] (b : HilbertBasis ι ℝ H) {Ω : Type*}
    [MeasurableSpace Ω] {ρ : Measure Ω} {Ψ : Ω → H} (hΨ : MemLp Ψ 2 ρ) :
    Tendsto (fun s : Finset ι => ∫ ω, ‖residualMap b s (Ψ ω)‖ ^ 2 ∂ρ) atTop (𝓝 0) := by
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (l := atTop)
    (F := fun (s : Finset ι) ω => ‖residualMap b s (Ψ ω)‖ ^ 2) (f := fun _ => 0)
    (fun ω => ‖Ψ ω‖ ^ 2) (Eventually.of_forall fun s =>
      (((residualMap b s).continuous.comp_aestronglyMeasurable hΨ.aestronglyMeasurable).norm.pow 2))
    (Eventually.of_forall fun s => ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_residualMap_le b.orthonormal s _) 2)
    hΨ.norm.integrable_sq (ae_of_all _ fun ω => tendsto_residual_vector b (Ψ ω))
  simpa using h1




theorem tight_of_operator_tails (b : HilbertBasis ι ℝ H) {μ : ℕ → ProbabilityMeasure H}
    (hi : ∀ n, MemLp id 2 (μ n : Measure H)) {R : (H →L[ℝ] H) → ℝ}
    (hR : ∀ (T : H →L[ℝ] H) (n : ℕ), ∫ x, ‖T x‖ ^ 2 ∂(μ n : Measure H) ≤ R T)
    (hR0 : Tendsto (fun s : Finset ι => R (residualMap b s)) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun n => (μ n : Measure H)) := by
  refine tight_of_projection_tails b.orthonormal hi
    ⟨R (ContinuousLinearMap.id ℝ H), Eventually.of_forall fun n => hR _ n⟩ fun c hc => ?_
  obtain ⟨s, hs⟩ := (hR0.eventually_le_const hc).exists
  refine ⟨s, Eventually.of_forall fun n => le_trans (le_of_eq ?_) ((hR _ n).trans hs)⟩
  simp only [residualMap_apply]

end Tight

end CovarianceLoss.CellStreams
