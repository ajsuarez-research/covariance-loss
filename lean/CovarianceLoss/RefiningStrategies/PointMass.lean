import CovarianceLoss.GaussianInterval.MartingaleMoments
import CovarianceLoss.RefiningStrategies.VariationLimit
import Mathlib.Probability.HasLaw























namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter Finset TopologicalSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.GeneralGains CovarianceLoss.Intervention CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

section PointMass

variable (E : Type*) [MetricSpace E] [SeparableSpace E] [Nonempty E]

 
noncomputable def cutDist (k : ℕ) (y : E) : ℝ :=
  min (dist y (denseSeq E k)) 1

variable {E}

theorem abs_cutDist_le (k : ℕ) (y : E) : |cutDist E k y| ≤ 1 := by
  rw [cutDist, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
  exact min_le_right _ _

theorem lipschitzWith_cutDist (k : ℕ) : LipschitzWith 1 (cutDist E k) :=
  (LipschitzWith.dist_left _).min_const 1

 
theorem eq_of_cutDist_eq {y z : E} (h : ∀ k, cutDist E k y = cutDist E k z) : y = z := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hδ : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt z hδ
  have h1 : cutDist E k z < min (ε / 2) 1 := (min_le_left _ _).trans_lt hk
  have h2 : dist y (denseSeq E k) < ε / 2 := by
    have h3 : min (dist y (denseSeq E k)) 1 < min (ε / 2) 1 := (h k).trans_lt h1
    rcases min_lt_iff.1 h3 with h4 | h4
    · exact h4.trans_le (min_le_left _ _)
    · exact absurd h4 (not_lt.2 (min_le_right _ _))
  have h3 : dist (denseSeq E k) z < ε / 2 := by
    rw [dist_comm]
    exact hk.trans_le (min_le_left _ _)
  linarith [dist_triangle y (denseSeq E k) z]

variable [MeasurableSpace E] [BorelSpace E]



theorem exists_eq_dirac_iff {m : Measure E} [IsProbabilityMeasure m] :
    (∃ z, m = Measure.dirac z) ↔ ∀ k, Var[cutDist E k; m] = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ k
    have h1 := (lipschitzWith_cutDist (E := E) k).continuous.measurable
    rw [variance_eq_integral h1.aemeasurable, integral_dirac, integral_dirac, sub_self]
    norm_num
  · intro h
    have h1 (k : ℕ) : ∀ᵐ y ∂m, cutDist E k y = ∫ z, cutDist E k z ∂m :=
      ae_eq_integral_of_variance_eq_zero (.of_bound
        (lipschitzWith_cutDist k).continuous.measurable.aestronglyMeasurable 1
          (ae_of_all _ (abs_cutDist_le k))) (h k)
    obtain ⟨z, hz⟩ := (ae_all_iff.2 h1).exists
    refine ⟨z, ?_⟩
    have h2 : (id : E → E) =ᵐ[m] fun _ => z :=
      (ae_all_iff.2 h1).mono fun y hy => eq_of_cutDist_eq fun k => (hy k).trans (hz k).symm
    simpa using (hasLaw_dirac_of_ae_eq h2).map_eq

end PointMass

section Rows

variable {E : Type u} [MeasurableSpace E] {ν : Measure E} {K : ℕ → Kernel E E}
  {q : ∀ n, (Fin n → E) → ℝ} {Q : ∀ n, Kernel (Fin n → E) E} {f : E → ℝ} {C : ℝ}

 
noncomputable def rowVar (K : ℕ → Kernel E E) (Q : ∀ n, Kernel (Fin n → E) E) (f : E → ℝ) (n : ℕ)
    (x : Fin n → E) : ℝ :=
  ∫ y, (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2 ∂Q n x

theorem rowVar_nonneg (n : ℕ) (x : Fin n → E) : 0 ≤ rowVar K Q f n x :=
  integral_nonneg fun _ => sq_nonneg _

variable [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)]

omit [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] in
theorem measurable_centredRow_sq (hf : Measurable f) (n : ℕ) :
    Measurable fun p : (Fin n → E) × E => (∫ z, f z ∂K n p.2 - ∫ z, f z ∂Q n p.1) ^ 2 :=
  (((hf.stronglyMeasurable.integral_kernel (κ := K n)).measurable.comp measurable_snd).sub
    ((hf.stronglyMeasurable.integral_kernel (κ := Q n)).measurable.comp measurable_fst)).pow_const 2

omit [∀ n, IsMarkovKernel (K n)] in
theorem measurable_rowVar (hf : Measurable f) (n : ℕ) : Measurable (rowVar K Q f n) :=
  ((measurable_centredRow_sq hf n).stronglyMeasurable.integral_kernel_prod_right'
    (κ := Q n)).measurable

theorem centredRow_sq_le (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : Fin n → E) (y : E) :
    (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2 ≤ (2 * C) ^ 2 := by
  have h1 : |∫ z, f z ∂K n y| ≤ C := abs_integral_le_of_abs_le hC
  have h2 : |∫ z, f z ∂Q n x| ≤ C := abs_integral_le_of_abs_le hC
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2

 
theorem variance_le_rowVar (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {n : ℕ} {r : ℝ}
    (hr : ∀ y, |∫ z, f z ∂K n y - f y| ≤ r) (x : Fin n → E) :
    Var[f; Q n x] ≤ 2 * rowVar K Q f n x + 2 * r ^ 2 := by
  have h1 : Integrable (fun y => (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2) (Q n x) :=
    .of_bound ((measurable_centredRow_sq hf n).comp measurable_prodMk_left).aestronglyMeasurable
      ((2 * C) ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact centredRow_sq_le hC n x y)
  have h2 : Integrable (fun y => (f y - ∫ z, f z ∂Q n x) ^ 2) (Q n x) := by
    refine .of_bound ((hf.sub_const _).pow_const 2).aestronglyMeasurable ((2 * C) ^ 2)
      (ae_of_all _ fun y => ?_)
    have h3 : |∫ z, f z ∂Q n x| ≤ C := abs_integral_le_of_abs_le hC
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hC y])) 2
  rw [variance_eq_integral hf.aemeasurable, rowVar, ← integral_const_mul]
  calc ∫ y, (f y - ∫ z, f z ∂Q n x) ^ 2 ∂Q n x
      ≤ ∫ y, (2 * (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2 + 2 * r ^ 2) ∂Q n x := by
        refine integral_mono h2 ((h1.const_mul 2).add (integrable_const _)) fun y => ?_
        have h3 : (∫ z, f z ∂K n y - f y) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hr y) 2
        nlinarith [sq_nonneg (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x + (∫ z, f z ∂K n y - f y))]
    _ = _ := by
        rw [integral_add (h1.const_mul 2) (integrable_const _), integral_const, probReal_univ,
          one_smul]

omit [∀ n, IsMarkovKernel (K n)] in


theorem ae_tendsto_variance {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
    {M : Kernel (ℕ → E) E} [IsMarkovKernel M] (hM : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Var[f; Q n (samplePrefix n ω)]) atTop (𝓝 Var[f; M ω]) := by
  have hC2 (y : E) : |f y ^ 2| ≤ C ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
  have h1 (m : Measure E) [IsProbabilityMeasure m] : Var[f; m] = ∫ y, f y ^ 2 ∂m -
      (∫ y, f y ∂m) ^ 2 :=
    variance_eq_sub (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))
  filter_upwards [ae_tendsto_forecast hM hf hC, ae_tendsto_forecast hM (hf.pow_const 2) hC2]
    with ω h2 h3
  simp only [h1]
  exact h3.sub (h2.pow 2)

end Rows

namespace IsStrategy

section Steps

variable {E : Type u} [MeasurableSpace E] {ν : Measure E} {K : ℕ → Kernel E E}
  {q : ∀ n, (Fin n → E) → ℝ} {Q : ∀ n, Kernel (Fin n → E) E} {f : E → ℝ} {C : ℝ}
  [IsProbabilityMeasure ν] [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (Q n)]

omit [IsProbabilityMeasure ν] in
 
theorem forecast_succ_sub (h : IsStrategy ν K q Q) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C)
    (n : ℕ) (ω : ℕ → E) : forecast Q f (n + 1) ω - forecast Q f n ω =
      (1 - q n (samplePrefix n ω)) * (∫ z, f z ∂K n (ω n) - forecast Q f n ω) := by
  have hi (m : Measure E) [IsProbabilityMeasure m] (c : ℝ) :
      Integrable f (ENNReal.ofReal c • m) :=
    (integrable_of_abs_le hf hC).smul_measure ENNReal.ofReal_ne_top
  have h1 : forecast Q f (n + 1) ω = q n (samplePrefix n ω) * forecast Q f n ω +
      (1 - q n (samplePrefix n ω)) * ∫ z, f z ∂K n (ω n) := by
    rw [forecast, (h.mixingSteps ω).succ n, integral_add_measure (hi _ _) (hi _ _),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (h.nonneg n _),
      ENNReal.toReal_ofReal (sub_nonneg.2 (h.le_one n _))]
    rfl
  rw [h1]
  ring

variable {P : Measure (ℕ → E)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure ν] in
 
theorem lintegral_step_sq (h : IsStrategy ν K q Q) (hq : ∀ n, Measurable (q n))
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((forecast Q f (n + 1) ω - forecast Q f n ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal ((1 - q n (samplePrefix n ω)) ^ 2 * rowVar K Q f n (samplePrefix n ω))
        ∂P := by
  have h1 : Measurable (Function.uncurry fun (x : Fin n → E) (y : E) =>
      ENNReal.ofReal ((1 - q n x) ^ 2 * (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2)) :=
    ((((hq n).const_sub 1).pow_const 2).comp measurable_fst |>.mul
      (measurable_centredRow_sq hf n)).ennreal_ofReal
  have h2 := lintegral_next (hP n) h1
  calc _ = ∫⁻ ω, ENNReal.ofReal ((1 - q n (samplePrefix n ω)) ^ 2 *
        (∫ z, f z ∂K n (ω n) - ∫ z, f z ∂Q n (samplePrefix n ω)) ^ 2) ∂P :=
        lintegral_congr fun ω => by rw [h.forecast_succ_sub hf hC n ω, mul_pow]; rfl
    _ = _ := h2.trans (lintegral_congr fun ω => ?_)
  have h3 : Integrable (fun y => (∫ z, f z ∂K n y - ∫ z, f z ∂Q n (samplePrefix n ω)) ^ 2)
      (Q n (samplePrefix n ω)) :=
    .of_bound ((measurable_centredRow_sq hf n).comp measurable_prodMk_left).aestronglyMeasurable
      ((2 * C) ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact centredRow_sq_le hC n _ y)
  rw [rowVar, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h3.const_mul _)
    (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))]



theorem ae_summable_gain_mul_rowVar [StandardBorelSpace E] [Nonempty E] (h : IsStrategy ν K q Q)
    (hK : NestedKernels ν K) (hq : ∀ n, Measurable (q n))
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) : ∀ᵐ ω ∂P, Summable fun n =>
      (1 - q n (samplePrefix n ω)) ^ 2 * rowVar K Q f n (samplePrefix n ω) := by
  have hm := (isCid_iff_martingale hP).1 (h.isCid hK hP) f hf ⟨C, hC⟩
  have hsm (n : ℕ) := stronglyMeasurable_forecast (Q := Q) hf n
  have hS : BoundedMartingale P (prefixFiltration E)
      (fun n ω => forecast Q f n ω - forecast Q f 0 ω) fun _ => 2 * C := by
    refine ⟨ae_of_all _ fun ω => sub_self _, fun n => (hsm n).sub
      ((hsm 0).mono ((prefixFiltration E).mono n.zero_le)), fun n => ae_of_all _ fun ω => ?_,
        fun n => ?_⟩
    · rw [sub_sub_sub_cancel_right, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        linarith [abs_forecast_le (Q := Q) hC (n + 1) ω, abs_forecast_le (Q := Q) hC n ω])
    · have h1 : (fun ω => forecast Q f (n + 1) ω - forecast Q f 0 ω -
          (forecast Q f n ω - forecast Q f 0 ω)) = forecast Q f (n + 1) - forecast Q f n :=
        funext fun ω => sub_sub_sub_cancel_right _ _ _
      rw [h1]
      have h2 := condExp_sub (integrable_forecast (P := P) (Q := Q) hf hC (n + 1))
        (integrable_forecast (Q := Q) hf hC n) (prefixFiltration E n)
      filter_upwards [h2, hm.condExp_ae_eq n.le_succ] with ω h3 h4
      rw [h3, Pi.sub_apply, h4, condExp_of_stronglyMeasurable ((prefixFiltration E).le n) (hsm n)
        (integrable_forecast (Q := Q) hf hC n), sub_self]
      rfl
  have h1 (N : ℕ) : ∑ n ∈ range N, ∫ ω, (forecast Q f (n + 1) ω - forecast Q f n ω) ^ 2 ∂P ≤
      (2 * C) ^ 2 := by
    have h2 (N : ℕ) : ∑ n ∈ range N, ∫ ω, (forecast Q f (n + 1) ω - forecast Q f n ω) ^ 2 ∂P =
        ∫ ω, ‖forecast Q f N ω - forecast Q f 0 ω‖ ^ 2 ∂P := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih, hS.second_moment_succ N]
        simp only [sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs]
    rw [h2]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
      (integrable_const ((2 * C) ^ 2)) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (by
      linarith [abs_forecast_le (Q := Q) hC N ω, abs_forecast_le (Q := Q) hC 0 ω])) 2
  have hd (n : ℕ) : Integrable (fun ω => (forecast Q f (n + 1) ω - forecast Q f n ω) ^ 2) P := by
    have h2 := (hS.memLp_increment n 2).integrable_sq
    simpa only [sub_sub_sub_cancel_right] using h2
  have h3 : ∑' n, ∫⁻ ω, ENNReal.ofReal ((1 - q n (samplePrefix n ω)) ^ 2 *
      rowVar K Q f n (samplePrefix n ω)) ∂P ≤ ENNReal.ofReal ((2 * C) ^ 2) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    simp only [← h.lintegral_step_sq hq hP hf hC]
    simp only [← ofReal_integral_eq_lintegral_ofReal (hd _) (ae_of_all _ fun ω => sq_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => integral_nonneg fun ω => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal (h1 N)
  have hmeas (n : ℕ) : Measurable fun ω : ℕ → E => ENNReal.ofReal
      ((1 - q n (samplePrefix n ω)) ^ 2 * rowVar K Q f n (samplePrefix n ω)) :=
    (((((hq n).const_sub 1).pow_const 2).mul (measurable_rowVar hf n)).comp
      (measurable_samplePrefix n)).ennreal_ofReal
  rw [← lintegral_tsum fun n => (hmeas n).aemeasurable] at h3
  filter_upwards [ae_lt_top (Measurable.tsum hmeas)
    (h3.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  have h4 := ENNReal.summable_toReal hω.ne
  refine h4.congr fun n => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (rowVar_nonneg _ _))]

variable [StandardBorelSpace E] [Nonempty E] {M : Kernel (ℕ → E) E} [IsMarkovKernel M]



theorem ae_variance_eq_zero (h : IsStrategy ν K q Q) (hK : NestedKernels ν K)
    (hq : ∀ n, Measurable (q n))
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hfr : ∀ n y, |∫ z, f z ∂K n y - f y| ≤ r n) :
    ∀ᵐ ω ∂P, (¬ Summable fun n => (1 - q n (samplePrefix n ω)) ^ 2) → Var[f; M ω] = 0 := by
  filter_upwards [h.ae_summable_gain_mul_rowVar hK hq hP hf hC, ae_tendsto_variance hM hf hC]
    with ω h1 h2 hs
  by_contra hV
  have hV' : 0 < Var[f; M ω] := (variance_nonneg f (M ω)).lt_of_ne' hV
  have h3 : Tendsto (fun n => 2 * r n ^ 2) atTop (𝓝 0) := by
    simpa using (hr.pow 2).const_mul 2
  refine hs (Summable.of_norm_bounded_eventually_nat (h1.mul_left (8 / Var[f; M ω])) ?_)
  filter_upwards [h2.eventually_const_lt (half_lt_self hV'),
    h3.eventually_lt_const (show 0 < Var[f; M ω] / 4 by positivity)] with n h4 h5
  have h6 := variance_le_rowVar (K := K) hf hC (hfr n) (Q := Q) (samplePrefix n ω)
  have h7 : 1 ≤ 8 / Var[f; M ω] * rowVar K Q f n (samplePrefix n ω) := by
    rw [div_mul_eq_mul_div, one_le_div hV']
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc (1 - q n (samplePrefix n ω)) ^ 2
      ≤ (1 - q n (samplePrefix n ω)) ^ 2 * (8 / Var[f; M ω] * rowVar K Q f n (samplePrefix n ω)) :=
        le_mul_of_one_le_right (sq_nonneg _) h7
    _ = _ := by ring

end Steps

section Partition

variable {E : Type u} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsProbabilityMeasure ν] {J : Type*}
  [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] {𝒜 : RefiningPartition ν J}
  {q : ∀ n, (Fin n → E) → ℝ} {Q : ∀ n, Kernel (Fin n → E) E} {P : Measure (ℕ → E)}
  [IsProbabilityMeasure P] {M : Kernel (ℕ → E) E} [IsMarkovKernel M]



theorem ae_exists_eq_dirac (h : IsStrategy ν 𝒜.kernel q Q) (hU : Tendsto (mesh 𝒜) atTop (𝓝 0))
    (hq : ∀ n, Measurable (q n))
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) :
    ∀ᵐ ω ∂P, (¬ Summable fun n => (1 - q n (samplePrefix n ω)) ^ 2) →
      ∃ z, M ω = Measure.dirac z := by
  have := h.isMarkovKernel
  have h1 (k : ℕ) := h.ae_variance_eq_zero 𝒜.nestedKernels hq hP hM
    (lipschitzWith_cutDist (E := E) k).continuous.measurable (abs_cutDist_le k)
    (tendsto_cutMesh 𝒜 hU)
    (abs_integral_kernel_sub_le 𝒜 (abs_cutDist_le k) (lipschitzWith_cutDist k))
  filter_upwards [ae_all_iff.2 h1] with ω hω hs
  exact exists_eq_dirac_iff.2 fun k => hω k hs




theorem ae_exists_eq_dirac_of_le (h : IsStrategy ν 𝒜.kernel q Q)
    (hU : Tendsto (mesh 𝒜) atTop (𝓝 0)) (hq : ∀ n, Measurable (q n))
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hs : ¬ Summable fun n => c n ^ 2) (hqc : ∀ᵐ ω ∂P, ∀ n, q n (samplePrefix n ω) ≤ 1 - c n) :
    ∀ᵐ ω ∂P, ∃ z, M ω = Measure.dirac z := by
  filter_upwards [h.ae_exists_eq_dirac hU hq hP hM, hqc] with ω h1 h2
  refine h1 fun h3 => hs (h3.of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_)
  exact pow_le_pow_left₀ (hc n) (by linarith [h2 n]) 2

end Partition

end IsStrategy

end CovarianceLoss.RefiningStrategies
