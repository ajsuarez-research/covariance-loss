import CovarianceLoss.CellStreams.StreamLimit
import CovarianceLoss.GaussianInterval.BayesianBootstrap
import CovarianceLoss.GaussianProjections
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.CharacteristicFunction



















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse
  CovarianceLoss.PersistentCoverage CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Labels

variable {J : Type v} [DecidableEq J] {l : ℕ → J}

theorem sum_indicator_labels (l : ℕ → J) (j : J) (n : ℕ) :
    ∑ i ∈ Finset.range n, ({j} : Set J).indicator (fun _ => (1 : ℝ)) (l i) = visits l j n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, visits_succ, Nat.cast_add]
    congr 1
    by_cases h : l n = j
    · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_singleton_iff.2 h), Nat.cast_one]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by simpa using h), Nat.cast_zero]

 
theorem sum_visits [Fintype J] (l : ℕ → J) (n : ℕ) : ∑ j, visits l j n = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [visits_succ, Finset.sum_add_distrib, ih]

theorem visits_le (l : ℕ → J) (j : J) (n : ℕ) : visits l j n ≤ n := Nat.count_le _

 
theorem tendsto_visits {j : J} {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n : ℕ => (visits l j n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (visits l j) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (visits l j n : ℝ) / n * n) atTop atTop :=
    h.pos_mul_atTop hp tendsto_natCast_atTop_atTop
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

 
noncomputable def cellWeight [Fintype J] (b : J → ℝ) (l : ℕ → J) (n : ℕ) (j : J) : ℝ :=
  (b j + visits l j n) / (∑ i, b i + n)

variable [Fintype J] {b : J → ℝ}

theorem cellWeight_nonneg (hb : ∀ j, 0 < b j) (l : ℕ → J) (n : ℕ) (j : J) :
    0 ≤ cellWeight b l n j :=
  div_nonneg (add_nonneg (hb j).le (Nat.cast_nonneg _))
    (add_nonneg (Finset.sum_nonneg fun i _ => (hb i).le) (Nat.cast_nonneg _))

 
theorem tendsto_cellWeight {j : J} {p : ℝ}
    (h : Tendsto (fun n : ℕ => (visits l j n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n => cellWeight b l n j) atTop (𝓝 p) := by
  have h1 : Tendsto (fun n : ℕ => b j / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (∑ i, b i) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 := (h1.add h).div (h2.add_const 1) (by norm_num)
  rw [zero_add, zero_add, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Pi.div_apply, ← add_div, div_add_one h4, div_div_div_cancel_right₀ h4, cellWeight]

 
theorem tendsto_cellWeight_mul_sqrt {j : J} {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n : ℕ => (visits l j n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => cellWeight b l n j * √((n : ℝ) / visits l j n)) atTop (𝓝 √p) := by
  have h1 := (tendsto_cellWeight (b := b) h).mul
    ((Real.continuous_sqrt.tendsto _).comp (h.inv₀ hp.ne'))
  have h2 : p * √p⁻¹ = √p := by
    rw [Real.sqrt_inv]
    nth_rw 1 [← Real.mul_self_sqrt hp.le]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hp), mul_one]
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [Function.comp_apply, inv_div]

variable [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype J] in
 
theorem ae_tendsto_visits_div [Countable J] (ν : Measure J) [IsProbabilityMeasure ν] :
    ∀ᵐ l ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ j,
      Tendsto (fun n : ℕ => (visits l j n : ℝ) / n) atTop (𝓝 (ν.real {j})) := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : Measurable (({j} : Set J).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_singleton j)
  have h2 : Integrable (({j} : Set J).indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const _).indicator (measurableSet_singleton j)
  filter_upwards [ae_tendsto_empMean (P := ν) h1 h2] with l hl
  rw [integral_indicator_const _ (measurableSet_singleton j), smul_eq_mul, mul_one] at hl
  refine hl.congr fun n => ?_
  rw [← sum_indicator_labels, empMean, Finset.sum_range, div_eq_inv_mul]
  rfl

end Labels

section Gaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

 
theorem charFun_of_centred {N : ProbabilityMeasure H} [IsGaussian (N : Measure H)]
    (h0 : ∫ x, x ∂(N : Measure H) = 0) (t : H) : charFun (N : Measure H) t =
      Complex.exp (-(⟪featureCovariance (N : Measure H) id t, t⟫ / 2 : ℝ)) := by
  have hL : MemLp id 2 (N : Measure H) := IsGaussian.memLp_two_id
  have h1 : Var[fun x => ⟪t, x⟫; (N : Measure H)] =
      ⟪featureCovariance (N : Measure H) id t, t⟫ := by
    rw [featureCovariance_diagonal hL, featureVariance_eq_variance (hL.const_inner (𝕜 := ℝ) t)]
    rfl
  have hi : Integrable (fun x : H => x) (N : Measure H) := IsGaussian.integrable_id
  have h2 : ∫ x, ((⟪t, x⟫ : ℝ) : ℂ) ∂(N : Measure H) = 0 := by
    rw [integral_complex_ofReal, integral_inner hi, h0, inner_zero_right, Complex.ofReal_zero]
  rw [IsGaussian.charFun_eq, h1, h2]
  push_cast
  ring_nf



theorem gaussian_of_charFun {N : ProbabilityMeasure H} {C : H →L[ℝ] H} (hC : C.IsPositive)
    (h : ∀ t, charFun (N : Measure H) t = Complex.exp (-(⟪C t, t⟫ / 2 : ℝ))) :
    IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = C := by
  have h0 (u : H) : 0 ≤ ⟪C u, u⟫ := hC.inner_nonneg_left u
  have h1 (u : H) : (N : Measure H).map (fun x => ⟪u, x⟫) = gaussianReal 0 (⟪C u, u⟫).toNNReal := by
    have hm : Measurable fun x : H => ⟪u, x⟫ := by fun_prop
    have hp : IsProbabilityMeasure ((N : Measure H).map fun x => ⟪u, x⟫) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun s => ?_)
    have h2 : charFun ((N : Measure H).map fun x => ⟪u, x⟫) s =
        charFun (N : Measure H) (s • u) := by
      rw [charFun_apply_real, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [real_inner_smul_right, real_inner_comm]
      push_cast
      rfl
    rw [h2, h, charFun_gaussianReal, map_smul, real_inner_smul_left, real_inner_smul_right,
      Real.coe_toNNReal _ (h0 u)]
    push_cast
    ring_nf
  obtain ⟨h2, h3, h4⟩ := centered_of_inner_gaussian h1
  refine ⟨h2, h3, ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_⟩
  have h5 (u : H) : ⟪featureCovariance (N : Measure H) id u, u⟫ = ⟪C u, u⟫ := by
    rw [h4, Real.coe_toNNReal _ (h0 u)]
  rw [real_polarize _ (featureCovariance_positive (N : Measure H) id) u v, real_polarize _ hC u v,
    h5, h5, h5]

end Gaussian

section Product

variable {J : Type v} [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [InnerProductSpace ℝ H] in
 
theorem tendstoInDistribution_pi {Ω : Type*} [MeasurableSpace Ω] {μ : J → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j)] {f : J → ℕ → Ω → H} (hf : ∀ j m, Measurable (f j m))
    {G : J → ProbabilityMeasure H}
    (h : ∀ j, TendstoInDistribution (f j) atTop id (fun _ => μ j) (G j : Measure H))
    {k : J → ℕ → ℕ} (hk : ∀ j, Tendsto (k j) atTop atTop) :
    TendstoInDistribution (fun n (y : J → Ω) j => f j (k j n) (y j)) atTop id
      (fun _ => Measure.infinitePi μ) (ProbabilityMeasure.pi G : Measure (J → H)) := by
  have h1 (j : J) : Tendsto (fun m => ((μ j).map (f j m)).toProbabilityMeasure) atTop
      (𝓝 (G j)) := by
    have h2 := (h j).tendsto
    have h3 : ((G j : Measure H).map id).toProbabilityMeasure = G j :=
      ProbabilityMeasure.toMeasure_injective (by
        rw [Measure.coe_toProbabilityMeasure, Measure.map_id])
    rwa [h3] at h2
  have h2 := (ProbabilityMeasure.continuous_pi.tendsto G).comp
    (tendsto_pi_nhds.2 fun j => (h1 j).comp (hk j))
  refine ⟨fun n => (Measurable.of_eval fun j =>
    (hf j _).comp (measurable_pi_apply j)).aemeasurable, aemeasurable_id, ?_⟩
  have h3 : ((ProbabilityMeasure.pi G : Measure (J → H)).map id).toProbabilityMeasure =
      ProbabilityMeasure.pi G := ProbabilityMeasure.toMeasure_injective (by
    rw [Measure.coe_toProbabilityMeasure, Measure.map_id])
  rw [h3]
  refine h2.congr fun n => ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.infinitePi_map_pi μ fun j => hf j (k j n),
    Measure.infinitePi_eq_pi]
  rfl

 
theorem charFun_map_weighted_sum (G : J → ProbabilityMeasure H) (r : J → ℝ) (t : H) :
    charFun ((ProbabilityMeasure.pi G : Measure (J → H)).map fun z => ∑ j, r j • z j) t =
      ∏ j, charFun (G j : Measure H) (r j • t) := by
  have h1 : (fun z : J → H => ∑ j, r j • z j) =
      (fun z : J → H => ∑ j, z j) ∘ fun z j => r j • z j := rfl
  have hm (j : J) : Measurable fun z : H => r j • z := measurable_const_smul (r j)
  have hp (j : J) : IsProbabilityMeasure ((G j : Measure H).map fun z => r j • z) :=
    (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).2 inferInstance
  have h2 : Measurable fun z : J → H => ∑ j, z j :=
    Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j
  have h3 : Measurable fun (z : J → H) j => r j • z j :=
    Measurable.of_eval fun j => (hm j).comp (measurable_pi_apply j)
  rw [h1, ← Measure.map_map h2 h3, ProbabilityMeasure.toMeasure_pi,
    Measure.pi_map_pi fun j => (hm j).aemeasurable, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
  exact Finset.prod_congr rfl fun j _ => charFun_map_smul (r j) t

end Product

section Within

variable {E : Type u} [MeasurableSpace E] {J : Type v} [DecidableEq J] [Fintype J] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def streamError (b c : ℝ) (P S₀ : Measure E) (Φ : E → H) (m : ℕ) (y : ℕ → E) : H :=
  √(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)

 
noncomputable def withinSum (b : J → ℝ) (c : ℝ) (κ S₀ : J → Measure E) (Φ : E → H) (n : ℕ)
    (l : ℕ → J) (y : J → ℕ → E) : H :=
  ∑ j, (√(n : ℝ) * cellWeight b l n j) •
    (∫ z, Φ z ∂localState (b j) c (S₀ j) (y j) (visits l j n) - ∫ z, Φ z ∂κ j)



theorem withinSum_eq (b : J → ℝ) (c : ℝ) (κ S₀ : J → Measure E) (Φ : E → H) {n : ℕ} {l : ℕ → J}
    (h : ∀ j, 0 < visits l j n) (y : J → ℕ → E) : withinSum b c κ S₀ Φ n l y =
      ∑ j, (cellWeight b l n j * √((n : ℝ) / visits l j n)) •
        streamError (b j) c (κ j) (S₀ j) Φ (visits l j n) (y j) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (0 : ℝ) < visits l j n := by exact_mod_cast h j
  rw [streamError, smul_smul, mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ h1.ne',
    mul_comm]

variable [CompleteSpace H] {b : J → ℝ} {c : ℝ} {κ S₀ : J → Measure E}
  [∀ j, IsProbabilityMeasure (κ j)] [∀ j, IsProbabilityMeasure (S₀ j)] {Φ : E → H} {B : ℝ}

theorem stronglyMeasurable_integral_localState {b : ℝ} {S₀ : Measure E} [IsProbabilityMeasure S₀]
    (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (m : ℕ) : StronglyMeasurable fun y : ℕ → E => ∫ z, Φ z ∂localState b c S₀ y m := by
  have h1 (y : ℕ → E) := integral_localState_sub (z := y) (S₀ := S₀) hb hc0 hc1 hΦ hB 0 m
  simp only [sub_zero] at h1
  simp only [h1]
  exact stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (hΦ.comp_measurable (measurable_pi_apply i)).const_smul _)

theorem stronglyMeasurable_streamError {b : ℝ} {P S₀ : Measure E} [IsProbabilityMeasure S₀]
    (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (m : ℕ) : StronglyMeasurable (streamError b c P S₀ Φ m) :=
  ((stronglyMeasurable_integral_localState hb hc0 hc1 hΦ hB m).sub
    stronglyMeasurable_const).const_smul _

omit [∀ j, IsProbabilityMeasure (κ j)] in
theorem stronglyMeasurable_withinSum (hb : ∀ j, 0 < b j) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) (l : ℕ → J) :
    StronglyMeasurable (withinSum b c κ S₀ Φ n l) :=
  Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (((stronglyMeasurable_integral_localState (hb j) hc0 hc1 hΦ hB _).comp_measurable
      (measurable_pi_apply j)).sub stronglyMeasurable_const).const_smul _

variable [StandardBorelSpace E] [Nonempty E] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H]




theorem exists_within_limit (hb : ∀ j, 0 < b j) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) {p : J → ℝ} (hp : ∀ j, 0 < p j) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        (c ^ 2 / (2 * c - 1)) • ∑ j, p j • featureCovariance (κ j) Φ ∧
      ∀ l : ℕ → J, (∀ j, Tendsto (fun n : ℕ => (visits l j n : ℝ) / n) atTop (𝓝 (p j))) →
        TendstoInDistribution (fun (n : ℕ) (y : J → ℕ → E) => withinSum b c κ S₀ Φ n l y) atTop id
          (fun _ => streamLaw κ) (N : Measure H) := by
  have hκ : (0 : ℝ) < 2 * c - 1 := by linarith
  choose G hG h0 hcov hlim using fun j =>
    exists_stream_limit (P := κ j) (S₀ := S₀ j) (hb j) hc hc1 hΦ hB
  have hc0 : 0 ≤ c := (one_half_pos.trans hc).le
  have hg : Continuous fun q : (J → H) × (J → ℝ) => ∑ j, q.2 j • q.1 j := by fun_prop
  have hs : Measurable fun z : J → H => ∑ j, √(p j) • z j :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).const_smul _
  have hprob : IsProbabilityMeasure
      ((ProbabilityMeasure.pi G : Measure (J → H)).map fun z => ∑ j, √(p j) • z j) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  set N : ProbabilityMeasure H := ((ProbabilityMeasure.pi G : Measure (J → H)).map
    fun z => ∑ j, √(p j) • z j).toProbabilityMeasure with hN
  set C : H →L[ℝ] H := (c ^ 2 / (2 * c - 1)) • ∑ j, p j • featureCovariance (κ j) Φ with hC
  have hquad (t : H) : ⟪C t, t⟫ = ∑ j, p j * ⟪featureCovariance (G j : Measure H) id t, t⟫ := by
    simp only [hC, hcov, smul_apply, sum_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpos : C.IsPositive := by
    refine ContinuousLinearMap.IsPositive.smul_of_nonneg
      (ContinuousLinearMap.isPositive_sum _ fun j _ =>
        (featureCovariance_positive (κ j) Φ).smul_of_nonneg (hp j).le) (by positivity)
  have hchar (t : H) : charFun (N : Measure H) t = Complex.exp (-(⟪C t, t⟫ / 2 : ℝ)) := by
    rw [hN, Measure.coe_toProbabilityMeasure, charFun_map_weighted_sum]
    have h1 (j : J) : charFun (G j : Measure H) (√(p j) • t) =
        Complex.exp (-((p j * ⟪featureCovariance (G j : Measure H) id t, t⟫) / 2 : ℝ)) := by
      have := hG j
      rw [charFun_of_centred (h0 j), map_smul, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc, Real.mul_self_sqrt (hp j).le]
    simp only [h1]
    rw [← Complex.exp_sum, hquad, Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]
  obtain ⟨h1, h2, h3⟩ := gaussian_of_charFun hpos hchar
  refine ⟨N, h1, h2, h3, fun l hl => ?_⟩
  have hX := tendstoInDistribution_pi (μ := fun j => Measure.infinitePi fun _ : ℕ => κ j)
    (f := fun j => streamError (b j) c (κ j) (S₀ j) Φ)
    (fun j m => (stronglyMeasurable_streamError (hb j) hc0 hc1 hΦ hB m).measurable) hlim
    fun j => tendsto_visits (hp j) (hl j)
  have hr : Tendsto (fun (n : ℕ) (j : J) => cellWeight b l n j * √((n : ℝ) / visits l j n)) atTop
      (𝓝 fun j => √(p j)) :=
    tendsto_pi_nhds.2 fun j => tendsto_cellWeight_mul_sqrt (hp j) (hl j)
  have h4 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const hg
    (Y := fun (n : ℕ) (_ : J → ℕ → E) (j : J) => cellWeight b l n j * √((n : ℝ) / visits l j n))
    (tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hr)) fun n => aemeasurable_const
  refine ⟨fun n => (stronglyMeasurable_withinSum hb hc0 hc1 hΦ hB n l).measurable.aemeasurable,
    aemeasurable_id, ?_⟩
  have h5 := h4.tendsto
  have h6 : ((N : Measure H).map id).toProbabilityMeasure = N :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [Measure.coe_toProbabilityMeasure, Measure.map_id])
  rw [h6]
  refine h5.congr' ?_
  filter_upwards [eventually_all.2 fun j => (tendsto_visits (hp j) (hl j)).eventually_gt_atTop 0]
    with n hn
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  exact congrArg (Measure.map · (streamLaw κ)) (funext fun y => (withinSum_eq b c κ S₀ Φ hn y).symm)

end Within

end CovarianceLoss.CellStreams
