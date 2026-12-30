import CovarianceLoss.IndependentDifference

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X Y : ℕ → Ω → E} {U V : Ω' → E}

omit [CompleteSpace E] in
theorem scale_limit {b : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c))
    (hx : TendstoInDistribution X atTop U (fun _ ↦ P) Q) :
    TendstoInDistribution (fun i ω ↦ b i • X i ω) atTop (fun ω ↦ c • U ω)
      (fun _ ↦ P) Q := by
  have hy : TendstoInMeasure P (fun i _ ↦ b i) atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ hb)
  exact hx.continuous_comp_prodMk_of_tendstoInMeasure_const
    (show Continuous (fun p : E × ℝ ↦ p.2 • p.1) by fun_prop) hy
    (fun _ ↦ aemeasurable_const)

variable {S : ℕ → Ω → E} {n N : ℕ → ℕ} {r : ℝ}

omit [CompleteSpace E] in
theorem shifted_tail
    (h : TendstoInDistribution (fun (j : ℕ) ω ↦ √(j : ℝ) • S j ω) atTop U (fun _ ↦ P) Q)
    (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop)
    (hr : 0 < r) (hR : Tendsto (fun i ↦ (N i : ℝ) / n i) atTop (𝓝 r)) :
    TendstoInDistribution (fun i ω ↦ √(n i : ℝ) • S (N i + 1) ω)
      atTop (fun ω ↦ √(r⁻¹) • U ω) (fun _ ↦ P) Q := by
  have hN' := tendsto_atTop_mono (f := N) (g := fun i ↦ N i + 1) (fun i ↦ Nat.le_succ _) hN
  have hs : TendstoInDistribution (fun i ω ↦ √((N i + 1 : ℕ) : ℝ) • S (N i + 1) ω)
      atTop U (fun _ ↦ P) Q :=
    ⟨fun i ↦ h.forall_aemeasurable _, h.aemeasurable_limit, h.tendsto.comp hN'⟩
  have hinv : Tendsto (fun i ↦ (1 : ℝ) / n i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have ht : Tendsto (fun i ↦ ((N i + 1 : ℕ) : ℝ) / n i) atTop (𝓝 r) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hR.add hinv
  have he := scale_limit (ht.inv₀ hr.ne').sqrt hs
  refine he.congr (fun i ↦ ae_of_all _ fun ω ↦ ?_) (EventuallyEq.rfl)
  rw [inv_div, Real.sqrt_div (by positivity), smul_smul, div_mul_cancel₀ _ (by positivity)]

omit [CompleteSpace E] in
theorem first_tail
    (h : TendstoInDistribution (fun (j : ℕ) ω ↦ √(j : ℝ) • S j ω) atTop U (fun _ ↦ P) Q)
    (hn : Tendsto n atTop atTop) :
    TendstoInDistribution (fun i ω ↦ √(n i : ℝ) • S (n i + 1) ω)
      atTop U (fun _ ↦ P) Q := by
  have ht : Tendsto (fun i ↦ (n i : ℝ) / n i) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self (by positivity : (n i : ℝ) ≠ 0)).symm
  simpa only [inv_one, Real.sqrt_one, one_smul] using shifted_tail h hn hn one_pos ht

theorem raw_quantile_limit
    (h : TendstoInDistribution (fun (j : ℕ) ω ↦ √(j : ℝ) • S j ω) atTop U (fun _ ↦ P) Q)
    (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop)
    (hr : 1 < r) (hR : Tendsto (fun i ↦ (N i : ℝ) / n i) atTop (𝓝 r))
    (hind : ∀ i, IndepFun (S (n i + 1) - S (N i + 1)) (S (N i + 1)) P)
    [IsGaussian (Q.map U)] (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂Q.map U) = 0) :
    TendstoInDistribution (fun i ω ↦ √(n i : ℝ) • (S (n i + 1) ω - S (N i + 1) ω))
      atTop (fun ω ↦ √(1 - r⁻¹) • U ω) (fun _ ↦ P) Q := by
  have hpos := zero_lt_one.trans hr
  have hc : √(1 - r⁻¹) ^ 2 + √(r⁻¹) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le)),
      Real.sq_sqrt (inv_nonneg.mpr hpos.le), sub_add_cancel]
  have hi (i : ℕ) := (hind i).comp
    (show Measurable (fun t : E ↦ √(n i : ℝ) • t) by fun_prop)
    (show Measurable (fun t : E ↦ √(n i : ℝ) • t) by fun_prop)
  have hd := independent_difference (first_tail h hn) (shifted_tail h hn hN hpos hR)
    (fun i ↦ by simpa only [Function.comp_def, Pi.sub_def, smul_sub] using hi i) hz hc
  simpa only [smul_sub, Pi.sub_def] using hd

end CovarianceLoss.HilbertCoupling.QuantileProcess
