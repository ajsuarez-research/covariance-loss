import CovarianceLoss.LifetimeCount.WindowLimit





















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Sample

variable {E H : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {B : ℝ}



theorem integral_norm_sampleError_pow_four_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖sampleError P Φ n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 48 * B ^ 4 / n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := sq_mul_integral_norm_sampleError_pow_four_le (P := P) hΦ hB hn
  have hv : ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 2 ∂P ≤ B ^ 2 := by
    rw [← featureVariance_eq hL]
    exact featureVariance_le hB P
  have hv0 : 0 ≤ ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
  have hd (y : E) : ‖Φ y - ∫ y, Φ y ∂P‖ ≤ 2 * B := by
    have h2 := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hB)
    rw [probReal_univ, mul_one] at h2
    linarith [norm_sub_le (Φ y) (∫ y, Φ y ∂P), hB y]
  have hk : ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 4 ∂P ≤
      4 * B ^ 2 * ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      ((hL.sub (memLp_const _)).norm.integrable_sq.const_mul _) (ae_of_all _ fun y => ?_)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hd y) 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖Φ y - ∫ y, Φ y ∂P‖)
    refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
  rw [le_div_iff₀' (by positivity)]
  refine h1.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4 * B ^ 2),
    mul_le_mul hv hv hv0 (sq_nonneg B), sq_nonneg (B ^ 2)]

omit [CompleteSpace H] in


theorem smul_meanError_eq {a : ℝ} (R : HarmonicRule E a) (P : Measure E) (Φ : E → H) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) (ω : ℕ → E) :
    (ε * n) • meanError R Φ P n ω = ε • featureSum (fun y => Φ y - ∫ y, Φ y ∂P) n ω +
      √(ε ^ 2 * n) • √(n : ℝ) • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω)) := by
  rw [featureSum_sub_mean, sampleError, meanError, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε,
    smul_smul, smul_smul, mul_assoc, Real.mul_self_sqrt n.cast_nonneg, ← smul_add]
  congr 1
  abel

end Sample

section Path

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {Ω' : Type*} {m' : MeasurableSpace Ω'}
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω' → H}




theorem hasPathLimit_meanError (R : HarmonicRule E a)
    (hB : IsBrownianPath ν (featureCovariance P Φ) B) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 P)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) :
    HasPathLimit (Measure.infinitePi fun _ : ℕ => P) (meanError R Φ P) ν B := by
  have h1 : (fun n ω => sampleError P Φ n ω + (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))) = meanError R Φ P := by
    funext n ω
    rw [meanError, sampleError]
    abel
  rw [← h1]
  exact (hasPathLimit_sampleError (X := fun ω => ω) hB hΦ hi (MeasurePreserving.id _)).add
    (fun n => (stronglyMeasurable_sampleError hΦ n).measurable)
    (fun n => (((hΦ.integral_kernel (κ := R.opinion n)).sub
      (stronglyMeasurable_empiricalMean hΦ n)).comp_measurable
        (measurable_samplePrefix n)).measurable) hc



theorem IsBrownianPath.ae_forall_eq_zero (hB : IsBrownianPath ν (0 : H →L[ℝ] H) B)
    (hc : ∀ ω, Continuous fun t => B t ω) : ∀ᵐ ω ∂ν, ∀ t, B t ω = 0 := by
  have h1 (t : ℝ≥0) : ∀ᵐ ω ∂ν, B t ω = 0 := by
    have h2 : (ν.map (B t)).toProbabilityMeasure =
        (Measure.dirac (0 : H)).toProbabilityMeasure := by
      refine eq_of_inner_laws fun u => ProbabilityMeasure.toMeasure_injective ?_
      have hu : Measurable fun x : H => ⟪u, x⟫ := by fun_prop
      have h3 := hB.map_inner_eval t u
      rw [_root_.zero_apply, inner_zero_left, mul_zero, Real.toNNReal_zero,
        gaussianReal_zero_var] at h3
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        Measure.map_map hu (hB.measurable_eval t), Measure.map_dirac' hu, inner_zero_right]
      exact h3
    have h3 : ν.map (B t) = Measure.dirac 0 :=
      congrArg (fun q : ProbabilityMeasure H => (q : Measure H)) h2
    have h4 : ∀ᵐ z ∂(ν.map (B t)), z = 0 := by
      rw [h3]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact ae_of_ae_map (hB.measurable_eval t).aemeasurable h4
  filter_upwards [ae_all_iff.2 fun k => h1 (TopologicalSpace.denseSeq ℝ≥0 k)] with ω hω t
  refine congrFun ((hc ω).ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) continuous_const ?_) t
  rintro _ ⟨k, rfl⟩
  exact hω k

end Path

end CovarianceLoss.ExceedanceLimit

namespace CovarianceLoss.Intervention.Mixture

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.ExceedanceLimit
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {M : Mixture R} {m : ℕ → ℝ} {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω' → H}
  {Φ : E → H} {C₀ : ℝ}

omit [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem norm_meanError_affine_le {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [CompleteSpace H₀] {Ψ : E → H₀} (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]
    (hΨ : StronglyMeasurable Ψ) (hb : ∀ y, ‖Ψ y‖ ≤ C₀) (c₀ : H) (T : H₀ →L[ℝ] H) (n : ℕ)
    (ω : ℕ → E) :
    ‖meanError R (fun y => c₀ + T (Ψ y)) P n ω‖ ≤ ‖T‖ * ‖meanError R Ψ P n ω‖ := by
  have hint (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
    Integrable.of_bound hΨ.aestronglyMeasurable C₀ (ae_of_all _ hb)
  have hT (q : Measure E) [IsProbabilityMeasure q] :
      ∫ y, (c₀ + T (Ψ y)) ∂q = c₀ + T (∫ y, Ψ y ∂q) := by
    rw [integral_add (integrable_const _) (T.integrable_comp (hint q)), integral_const,
      probReal_univ, one_smul, T.integral_comp_comm (hint q)]
  rw [meanError, meanError, hT, hT, add_sub_add_left_eq_sub, ← map_sub]
  exact T.le_opNorm _

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem BoundedOperators.exists_fourth_moment_le {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {Ψ : E → H₀} {L : ℝ} (S : M.BoundedOperators Ψ L)
    (ha : 0 < a) (hbud : M.WithinBudget m) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hb : ∀ y, ‖Ψ y‖ ≤ C₀) (c₀ : H) (T : H₀ →L[ℝ] H) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, ‖meanError R (fun y => c₀ + T (Ψ y)) P n ω‖ ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_moment_bounds.{u, v} ha C₀ L hm
  obtain ⟨-, h4, -⟩ := h E H₀ R M Ψ P hbud S hΨ hb
  refine ⟨‖T‖ ^ 4 * C, fun n hn => ?_⟩
  have h1 : ∫ ω, ‖meanError R (fun y => c₀ + T (Ψ y)) P n ω‖ ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ‖T‖ ^ 4 * (C / (n + 1) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h4 n) (by positivity))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      ((integrable_norm_meanError_pow R P hΨ hb n 4).const_mul _) (ae_of_all _ fun ω => ?_)
    simp only [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_meanError_affine_le R P hΨ hb c₀ T n ω) 4
  have h2 : (n : ℝ) ^ 2 / (n + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ n.cast_nonneg (by linarith) 2
  calc (n : ℝ) ^ 2 * ∫ ω, ‖meanError R (fun y => c₀ + T (Ψ y)) P n ω‖ ^ 4
        ∂(Measure.infinitePi fun _ : ℕ => P)
      ≤ (n : ℝ) ^ 2 * (‖T‖ ^ 4 * (C / (n + 1) ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖T‖ ^ 4 * C * ((n : ℝ) ^ 2 / (n + 1) ^ 2) := by ring
    _ ≤ ‖T‖ ^ 4 * C := mul_le_of_le_one_right (by positivity) h2

section SquareRoot

omit [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in


theorem sqrt_mul_norm_centering_le (M : Mixture R) (ha : 0 ≤ a) (hbud : M.WithinBudget m)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ C₀) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    √n * ‖∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x‖ ≤
      2 * C₀ * √n * (a + m n) / (a + n) := by
  refine (mul_le_mul_of_nonneg_left (M.norm_centering_le ha hbud hΦ hb hn x)
    (Real.sqrt_nonneg _)).trans_eq ?_
  ring

 
theorem tendsto_centering_bound (a C₀ : ℝ) (hm : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => 2 * C₀ * √n * (a + m n) / (a + n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => a / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := ((h1.add hm).const_mul (2 * C₀)).mul (tendsto_natCast_div_add_atTop a)
  rw [add_zero, mul_zero, zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h3 : √(n : ℝ) * √n = n := Real.mul_self_sqrt n.cast_nonneg
  have h4 : (a + m n) / √n * n = √n * (a + m n) := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_right_comm, h3, mul_comm]
  calc 2 * C₀ * (a / √n + m n / √n) * ((n : ℝ) / (n + a))
      = 2 * C₀ * ((a + m n) / √n * n) / (a + n) := by ring
    _ = 2 * C₀ * √n * (a + m n) / (a + n) := by rw [h4, ← mul_assoc]

omit [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in


theorem exists_fourth_moment_le_of_sqrt_budget (M : Mixture R) (ha : 0 < a)
    (hbud : M.WithinBudget m) (hm : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0))
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ C₀) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, ‖meanError R Φ P n ω‖ ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C := by
  obtain ⟨D, hD⟩ := (tendsto_centering_bound a C₀ hm).bddAbove_range
  refine ⟨8 * (48 * C₀ ^ 4) + 8 * D ^ 4, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : (ℕ → E) → H := fun ω => ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
    empiricalMean Φ n (samplePrefix n ω) with hc
  have h1 (ω : ℕ → E) : (n : ℝ) ^ 2 * ‖c ω‖ ^ 4 ≤ D ^ 4 := by
    have h2 := (M.sqrt_mul_norm_centering_le ha.le hbud hΦ hb hn (samplePrefix n ω)).trans
      (hD ⟨n, rfl⟩)
    have h3 : (n : ℝ) ^ 2 * ‖c ω‖ ^ 4 = (√n * ‖c ω‖) ^ 4 := by
      rw [mul_pow, show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt hn'.le]
    rw [h3]
    exact pow_le_pow_left₀ (by positivity) h2 4
  have h2 (ω : ℕ → E) : (n : ℝ) ^ 2 * ‖meanError R Φ P n ω‖ ^ 4 ≤
      8 * (n : ℝ) ^ 2 * ‖sampleError P Φ n ω‖ ^ 4 + 8 * D ^ 4 := by
    have h3 : meanError R Φ P n ω = sampleError P Φ n ω + c ω := by
      simp only [hc, meanError, sampleError]
      abel
    have h4 : ‖meanError R Φ P n ω‖ ^ 4 ≤ 8 * (‖sampleError P Φ n ω‖ ^ 4 + ‖c ω‖ ^ 4) := by
      rw [h3]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans
        ((add_pow_le (norm_nonneg _) (norm_nonneg _) 4).trans_eq ?_)
      norm_num
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (n : ℝ)), h1 ω]
  have h3 : Integrable (fun ω => ‖sampleError P Φ n ω‖ ^ 4)
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound
      ((stronglyMeasurable_sampleError hΦ n).norm.pow 4).aestronglyMeasurable
      ((C₀ + ‖∫ y, Φ y ∂P‖) ^ 4) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (norm_empiricalMean_le hb hn _) le_rfl)) 4
  have h4 := integral_mono_of_nonneg (μ := Measure.infinitePi fun _ : ℕ => P)
    (ae_of_all _ fun ω => by positivity) ((h3.const_mul (8 * (n : ℝ) ^ 2)).add
      (integrable_const (8 * D ^ 4))) (ae_of_all _ h2)
  rw [integral_const_mul, integral_add' (h3.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h4
  have h5 := integral_norm_sampleError_pow_four_le (P := P) hΦ hb hn
  rw [le_div_iff₀' (by positivity)] at h5
  linarith

end SquareRoot

section Limit





theorem BoundedOperators.hasCountLimit {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {Ψ : E → H₀} {L : ℝ} (S : M.BoundedOperators Ψ L)
    (ha : 0 < a) (hbud : M.WithinBudget m) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hΨ : StronglyMeasurable Ψ) (hb : ∀ y, ‖Ψ y‖ ≤ C₀) (c₀ : H) (T : H₀ →L[ℝ] H)
    (hB : IsBrownianPath ν (featureCovariance P fun y => c₀ + T (Ψ y)) B) :
    HasCountLimit (Measure.infinitePi fun _ : ℕ => P) (meanError R (fun y => c₀ + T (Ψ y)) P) ν B
      (featureVariance P fun y => c₀ + T (Ψ y)) := by
  have hΦ := stronglyMeasurable_affine c₀ T hΨ
  have hbΦ := norm_affine_le c₀ T hb
  have hi := memLp_two_of_norm_le hΦ hbΦ P
  obtain ⟨C, hC⟩ := S.exists_fourth_moment_le (P := P) ha hbud hm hΨ hb c₀ T
  exact (hasPathLimit_meanError R hB hΦ hi
    (S.tendstoInMeasure_centering ha hbud hm hΨ hb c₀ T)).hasCountLimit_of_fourth_moment hB hi
      (measurable_meanError R hΦ) (fun n => integrable_norm_meanError_pow R P hΦ hbΦ n 4) hC

omit [StandardBorelSpace E] [Nonempty E] in



theorem hasCountLimit_of_sqrt_budget (M : Mixture R) (ha : 0 < a) (hbud : M.WithinBudget m)
    (hm : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ C₀) (hB : IsBrownianPath ν (featureCovariance P Φ) B) :
    HasCountLimit (Measure.infinitePi fun _ : ℕ => P) (meanError R Φ P) ν B
      (featureVariance P Φ) := by
  have hi := memLp_two_of_norm_le hΦ hb P
  obtain ⟨C, hC⟩ := M.exists_fourth_moment_le_of_sqrt_budget (P := P) ha hbud hm hΦ hb
  exact (hasPathLimit_meanError R hB hΦ hi (tendstoInMeasure_of_tendsto_ae
    (fun n => (memLp_centering R hΦ hb n).aestronglyMeasurable) (ae_of_all _
      (M.tendsto_sqrt_centering_zero ha.le hbud hm hΦ hb)))).hasCountLimit_of_fourth_moment hB hi
        (measurable_meanError R hΦ) (fun n => integrable_norm_meanError_pow R P hΦ hb n 4) hC

end Limit

end CovarianceLoss.Intervention.Mixture
