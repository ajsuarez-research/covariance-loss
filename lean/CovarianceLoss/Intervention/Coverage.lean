import CovarianceLoss.Intervention.CovarianceConsistency
import CovarianceLoss.Intervention.FutureLoss
import CovarianceLoss.Intervention.MeanSquare












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

namespace Mixture

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ}

section EveryHistory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ψ : E → F} {B : ℝ}



theorem norm_centering_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ‖∫ y, Ψ y ∂(R.opinion n x) - empiricalMean Ψ n x‖ ≤ 2 * B * (a + m n) / (a + n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (x ⟨0, hn⟩))
  obtain ⟨ω, rfl⟩ : ∃ ω : ℕ → E, samplePrefix n ω = x := by
    refine ⟨joinedPath x fun _ => x ⟨0, hn⟩, ?_⟩
    have h := samplePrefix_joinedPath n x 0 fun _ => x ⟨0, hn⟩
    funext i
    exact (congrFun h i).trans (Fin.append_left x _ i)
  have h0 : ‖∫ y, Ψ y ∂(R.opinion 0 (samplePrefix 0 ω))‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h1 := R.telescoped_centering ha hΨ hB n ω
  have h2 : (a + n) * ‖∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Ψ n (samplePrefix n ω)‖ ≤ a * (2 * B) + 2 * B * m n := by
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ a + n), ← norm_smul, h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg ha]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ha
      linarith [norm_empiricalMean_le hB hn (samplePrefix n ω)]
    · refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
        M.norm_displacement_le hΨ hB i (samplePrefix i ω) (ω i)).trans ?_)
      rw [← mul_sum, ← used_samplePrefix]
      exact mul_le_mul_of_nonneg_left (hm n _) (by positivity)
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith



theorem abs_measureReal_sub_le (ha : 0 ≤ a) (hm : M.WithinBudget m) {A : Set E}
    (hA : MeasurableSet A) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    |(R.opinion n x).real A - empiricalMean (A.indicator fun _ => (1 : ℝ)) n x| ≤
      (a + m n) / (a + n) := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := M.norm_centering_le ha hm (Ψ := fun y => A.indicator (fun _ => (1 : ℝ)) y - 1 / 2)
    (B := 1 / 2) (hf.sub_const _).stronglyMeasurable (fun y => by
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
        norm_num
      · rw [Set.indicator_of_notMem hy, Real.norm_eq_abs]
        norm_num) hn x
  have h1 : ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - 1 / 2) ∂(R.opinion n x) =
      (R.opinion n x).real A - 1 / 2 := by
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA) (integrable_const _),
      integral_indicator_const _ hA, integral_const, probReal_univ]
    simp
  have h2 : empiricalMean (fun y => A.indicator (fun _ => (1 : ℝ)) y - 1 / 2) n x =
      empiricalMean (A.indicator fun _ => (1 : ℝ)) n x - 1 / 2 := by
    simp only [empiricalMean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul]
    field_simp
  rw [h1, h2, sub_sub_sub_cancel_right, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  norm_num

end EveryHistory

section Sampling

variable {P : Measure E} [IsProbabilityMeasure P]

 
theorem tendsto_centering_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Ψ : E → F} {B : ℝ} (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => ∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Ψ n (samplePrefix n ω)) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ω 0))
  have h1 : Tendsto (fun n : ℕ => 2 * B * (a / n + m n / n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).add hmn).const_mul (2 * B)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty E := ⟨ω 0⟩
  have hm0 := hm.nonneg n
  refine (M.norm_centering_le ha hm hΨ hB hn _).trans ?_
  rw [mul_div_assoc, ← add_div]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)) (by positivity)



theorem ae_tendsto_opinion (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {g : E → ℝ} (hg : Measurable g)
    (hC : ∃ C, ∀ y, |g y| ≤ C) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ∫ y, g y ∂(R.opinion n (samplePrefix n ω))) atTop (𝓝 (∫ y, g y ∂P)) := by
  obtain ⟨C, hC⟩ := hC
  filter_upwards [empiricalFeature_iid P hg
    (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC))] with ω hω
  have h := (M.tendsto_centering_zero ha hm hmn hg.stronglyMeasurable hC ω).add hω.1
  rw [zero_add] at h
  refine h.congr fun n => ?_
  have h1 : empiricalMean g n (samplePrefix n ω) = (n : ℝ)⁻¹ • ∑ i ∈ range n, g (ω i) := by
    rw [empiricalMean, sum_range]
    rfl
  rw [h1, sub_add_cancel]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

 
theorem ae_tendsto_traceNorm (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance P Φ))
        atTop (𝓝 0) :=
  ae_tendsto_traceNorm_featureCovariance hΦ hB fun _ hg hC => M.ae_tendsto_opinion ha hm hmn hg hC

theorem vanishes_traceNorm (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ) :=
  vanishesInProbability_of_ae (fun n => measurable_traceNorm_sub hΦ hB (R.opinion n) _)
    (M.ae_tendsto_traceNorm ha hm hmn hΦ hB)

end Sampling

section Loss

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B : ℝ}

omit M in
theorem featureLoss_nonneg (R : HarmonicRule E a) (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) : 0 ≤ R.featureLoss Φ n x := by
  refine mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun k => div_nonneg ?_ (by positivity))
  exact integral_nonneg fun y => stepDeficit_nonneg R hΦ hB n k _

 
theorem converges_featureLoss (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (P : Measure E) : ConvergesInProbability P (R.featureLoss Φ) 0 := by
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [M.eventually_featureLoss_le ha hm hmn hΦ hB (ε := r) (by exact_mod_cast hr)]
    with n hn
  have h : {ω : ℕ → E | ε ≤ ENNReal.ofReal |R.featureLoss Φ n (samplePrefix n ω) - 0|} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => absurd (hω.trans ?_) (not_le.2 hrε)
    rw [sub_zero, abs_of_nonneg (featureLoss_nonneg R ha hΦ hB n _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hn _)
  rw [h, measure_empty]

end Loss

section Coverage

variable [StandardBorelSpace E] [Nonempty E] {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}





theorem tendsto_coverage_of_centering (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    {ℓ : H} (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
        equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) :=
  R.tendsto_coverage_inner ha hΦ hB (M.vanishes_traceNorm ha.le hm hmn hΦ hB)
    (M.converges_featureLoss ha.le hm hmn hΦ hB P) hc hℓ hα





theorem ae_tendsto_wassersteinTwo (ha : 0 < a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ℓ : H, Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω))
        (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal)) atTop (𝓝 0) := by
  filter_upwards [M.ae_tendsto_traceNorm (P := P) ha.le hm hmn hΦ hB] with ω hω ℓ
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have hfB := abs_inner_le_of_norm_le hB ℓ
  have : ∀ n, IsMarkovKernel (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n) :=
    R.isMarkovKernel_terminalLaw hf
  have hvar (p : Measure E) [IsProbabilityMeasure p] :
      Var[fun y => ⟪ℓ, Φ y⟫; p] = ⟪featureCovariance p Φ ℓ, ℓ⟫ := by
    rw [featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB p),
      featureVariance_eq_variance (memLp_two_of_abs_le hf hfB)]
  have hv0 : 0 ≤ ⟪ℓ, featureCovariance P Φ ℓ⟫ := by
    rw [real_inner_comm, ← hvar]
    exact variance_nonneg _ _
  have hv1 : ⟪ℓ, featureCovariance P Φ ℓ⟫ ≤ (‖ℓ‖ * B) ^ 2 := by
    rw [real_inner_comm, ← hvar, mul_pow]
    exact (variance_inner_le hΦ hB ℓ P).trans
      (mul_le_mul_of_nonneg_left (featureVariance_le hB P) (sq_nonneg _))
  have hV : Tendsto (fun n => ‖ℓ‖ₑ ^ 2 * traceNorm (featureCovariance (R.opinion n
      (samplePrefix n ω)) Φ - featureCovariance P Φ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hω (Or.inr (by simp : ‖ℓ‖ₑ ^ 2 ≠ ∞))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_lt ha.le
    (fun n x => R.terminalBounds ha hf hfB n x) (v := ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal)
    (by rwa [Real.coe_toNNReal _ hv0]) hε
  have hδ' : 0 < δ / (‖ℓ‖ ^ 2 + 1) := by positivity
  filter_upwards [eventually_ge_atTop N, M.eventually_featureLoss_le ha.le hm hmn hΦ hB hδ',
    hV.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)] with n hn h1 h2
  refine (hN n hn _ ?_ ?_).le
  · rw [Real.coe_toNNReal _ hv0, ← real_inner_comm, hvar, ← inner_sub_left, ← Real.norm_eq_abs]
    have h3 := (enorm_inner_self_le_traceNorm (featureCovariance (R.opinion n
      (samplePrefix n ω)) Φ - featureCovariance P Φ) ℓ).trans_lt h2
    rw [← ofReal_norm] at h3
    exact ((ENNReal.ofReal_lt_ofReal_iff hδ).1 h3).le
  · refine (R.futureLoss_inner_le ha.le hΦ hB ℓ n _).trans ?_
    have h3 : (‖ℓ‖ ^ 2 + 1) * (δ / (‖ℓ‖ ^ 2 + 1)) = δ := mul_div_cancel₀ δ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (h1 (samplePrefix n ω)) (sq_nonneg ‖ℓ‖)]

end Coverage

section SquareRootBudget

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ψ : E → F} {B : ℝ}



theorem norm_sqrt_centering_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ‖√n • (∫ y, Ψ y ∂(R.opinion n x) - empiricalMean Ψ n x)‖ ≤ 2 * B * ((a + m n) / √n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (x ⟨0, hn⟩))
  have : Nonempty E := ⟨x ⟨0, hn⟩⟩
  have hm0 := hm.nonneg n
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h1 : 2 * B * (a + m n) / (a + n) ≤ 2 * B * (a + m n) / n :=
    div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
  refine (mul_le_mul_of_nonneg_left ((M.norm_centering_le ha hm hΨ hB hn x).trans h1)
    hs.le).trans_eq ?_
  have h2 : (n : ℝ) = √n * √n := (Real.mul_self_sqrt hn0.le).symm
  nth_rw 2 [h2]
  field_simp



theorem eventually_norm_sqrt_centering_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmr : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E,
      ‖√n • (∫ y, Ψ y ∂(R.opinion n x) - empiricalMean Ψ n x)‖ ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => 2 * B * ((a + m n) / √n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => a / √(n : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop a
    simpa [add_div] using (h2.add hmr).const_mul (2 * B)
  filter_upwards [h1.eventually_le_const hε, eventually_gt_atTop 0] with n hn h0 x
  exact (M.norm_sqrt_centering_le ha hm hΨ hB h0 x).trans hn

theorem tendsto_sqrt_centering_zero (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmr : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => √n • (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Ψ n (samplePrefix n ω))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [M.eventually_norm_sqrt_centering_le ha hm hmr hΨ hB (half_pos hε)] with n hn
  rw [dist_zero_right]
  linarith [hn (samplePrefix n ω)]

end SquareRootBudget

 
theorem tendsto_div_of_sqrt {m : ℕ → ℝ} (hmr : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := hmr.mul h1
  rw [zero_mul] at h2
  refine h2.congr fun n => ?_
  rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]

section Regimes

variable [StandardBorelSpace E] [Nonempty E] {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in


theorem tendstoInDistribution_inner_of_centering (R : HarmonicRule E a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) (ℓ : H)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n * ⟪ℓ, ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P⟫) atTop Z
        (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have hi := memLp_two_of_abs_le (q := P) hf (abs_inner_le_of_norm_le hB ℓ)
  have hvar : Var[fun y => ⟪ℓ, Φ y⟫; P] = ⟪ℓ, featureCovariance P Φ ℓ⟫ := by
    rw [real_inner_comm, featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB P),
      featureVariance_eq_variance hi]
  have hint (q : Measure E) [IsProbabilityMeasure q] :
      ∫ y, ⟪ℓ, Φ y⟫ ∂q = ⟪ℓ, ∫ y, Φ y ∂q⟫ := integral_inner (integrable_of_norm_le hΦ hB q) ℓ
  have hc' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω))) atTop 0 := by
    have h1 := (vanishesInProbability_enorm_iff (P := P) (X := fun n (x : Fin n → E) =>
      √n • (∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x))).2 hc
    refine (vanishesInProbability_enorm_iff (P := P) (X := fun n (x : Fin n → E) =>
      √n • (∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n x) - empiricalMean (fun y => ⟪ℓ, Φ y⟫) n x))).1
        (h1.of_le_const_mul (c := ‖ℓ‖ₑ) (by simp) (Eventually.of_forall fun n x => ?_))
    have h2 : √n • (∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n x) - empiricalMean (fun y => ⟪ℓ, Φ y⟫) n x) =
        ⟪ℓ, √n • (∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x)⟫ := by
      rw [hint, empiricalMean, empiricalMean, real_inner_smul_right, inner_sub_right,
        real_inner_smul_right, inner_sum]
      rfl
    rw [h2]
    exact eNorm_inner_le_eNorm _ _
  have h := R.tendstoInDistribution_of_centering hf.stronglyMeasurable hc'
    (tendstoInDistribution_empMean hf hi (by rwa [hvar]))
  simpa only [hint, ← inner_sub_right, smul_eq_mul] using h





theorem tendsto_coverage_of_sqrt_budget (ha : 0 < a) (hm : M.WithinBudget m)
    (hmr : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {ℓ : H} (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
        equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  refine M.tendsto_coverage_of_centering ha hm (tendsto_div_of_sqrt hmr) hΦ hB ?_ hℓ hα
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
    (ae_of_all _ (M.tendsto_sqrt_centering_zero ha.le hm hmr hΦ hB))
  exact (((hΦ.integral_kernel (κ := R.opinion n)).sub
    (stronglyMeasurable_empiricalMean hΦ n)).const_smul _).aestronglyMeasurable.comp_measurable
      (measurable_samplePrefix n)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem memLp_centering (R : HarmonicRule E a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) : MemLp (fun ω : ℕ → E => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))) 2 (Measure.infinitePi fun _ : ℕ => P) := by
  refine MemLp.of_bound (((hΦ.integral_kernel (κ := R.opinion n)).sub
    (stronglyMeasurable_empiricalMean hΦ n)).const_smul _ |>.comp_measurable
      (measurable_samplePrefix n)).aestronglyMeasurable (√n * (B + B)) (ae_of_all _ fun ω => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_
    (norm_empiricalMean_le hB hn _))) (Real.sqrt_nonneg _)
  have h := norm_integral_le_of_norm_le_const (μ := R.opinion n (samplePrefix n ω))
    (ae_of_all _ hB)
  rwa [probReal_univ, mul_one] at h

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {Ψ : E → H₀} {L : ℝ} {M}

omit [MeasurableSpace E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [StandardBorelSpace E] [Nonempty E] [CompleteSpace H₀] in
theorem norm_affine_le (c₀ : H) (T : H₀ →L[ℝ] H) (hB : ∀ y, ‖Ψ y‖ ≤ B) (y : E) :
    ‖c₀ + T (Ψ y)‖ ≤ ‖c₀‖ + ‖T‖ * B :=
  (norm_add_le _ _).trans (add_le_add le_rfl
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _))))

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [StandardBorelSpace E] [Nonempty E] [CompleteSpace H₀] in
theorem stronglyMeasurable_affine (c₀ : H) (T : H₀ →L[ℝ] H) (hΨ : StronglyMeasurable Ψ) :
    StronglyMeasurable fun y => c₀ + T (Ψ y) :=
  stronglyMeasurable_const.add (T.continuous.comp_stronglyMeasurable hΨ)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in



theorem BoundedOperators.tendstoInMeasure_centering (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))) atTop 0 := by
  obtain ⟨hrate, C, hC, h⟩ := exists_uniform_centering_bound ha B L ‖T‖ hmn
  refine tendstoInMeasure_of_tendsto_integral_sq (fun n => memLp_centering R
    (stronglyMeasurable_affine c₀ T hΨ) (norm_affine_le c₀ T hB) n) ?_
  have h1 : Tendsto (fun n : ℕ => (C * ((√(n : ℝ))⁻¹ + √(m n / n))) ^ 2) atTop (𝓝 0) := by
    simpa using (hrate.const_mul C).pow 2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.sqrt_le_left (by positivity)]
  exact h E H₀ H R M Ψ c₀ T P hm S hΨ hB le_rfl n hn





theorem BoundedOperators.tendsto_coverage (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H) {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P (fun y => c₀ + T (Ψ y)) ℓ⟫) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, (c₀ + T (Ψ y)) ∂P⟫ ∈
        equalTailed (R.terminalLaw (fun y => ⟪ℓ, c₀ + T (Ψ y)⟫) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  exact M.tendsto_coverage_of_centering ha hm hmn
    (stronglyMeasurable_affine c₀ T hΨ) (norm_affine_le c₀ T hB)
    (S.tendstoInMeasure_centering ha hm hmn hΨ hB c₀ T) hℓ hα




theorem BoundedOperators.tendstoInDistribution_inner (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H) (ℓ : H)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟪ℓ, featureCovariance P (fun y => c₀ + T (Ψ y)) ℓ⟫.toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n * ⟪ℓ, ∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, (c₀ + T (Ψ y)) ∂P⟫) atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  exact tendstoInDistribution_inner_of_centering R
    (stronglyMeasurable_affine c₀ T hΨ) (norm_affine_le c₀ T hB)
    (S.tendstoInMeasure_centering ha hm hmn hΨ hB c₀ T) ℓ hZ




theorem BoundedOperators.tendstoInDistribution (S : M.BoundedOperators Ψ L) (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → H}
    (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω) -
        ∫ y, (c₀ + T (Ψ y)) ∂P)) atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) - ∫ y, (c₀ + T (Ψ y)) ∂P))
        atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  R.tendstoInDistribution_of_centering (stronglyMeasurable_affine c₀ T hΨ)
    (S.tendstoInMeasure_centering ha hm hmn hΨ hB c₀ T) hZ

end Regimes

end Mixture

end CovarianceLoss.Intervention
