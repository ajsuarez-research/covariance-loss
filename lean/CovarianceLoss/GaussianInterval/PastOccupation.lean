import Mathlib.Probability.CentralLimitTheorem
import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.GaussianInterval.PrefixMartingale














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology

universe u

section EmpiricalMean

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def empiricalMean (Φ : E → H) (n : ℕ) (x : Fin n → E) : H :=
  (n : ℝ)⁻¹ • ∑ i, Φ (x i)

theorem empiricalMean_real [MeasurableSpace E] (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    empiricalMean f n x = empMean f n x :=
  rfl

theorem smul_empiricalMean_samplePrefix [MeasurableSpace E] (Φ : E → H) (n : ℕ) (ω : ℕ → E) :
    (n : ℝ) • empiricalMean Φ n (samplePrefix n ω) = ∑ i ∈ Finset.range n, Φ (ω i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [empiricalMean, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul,
      Finset.sum_range]
    rfl

end EmpiricalMean

section CentralLimit

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν]

 
theorem identDistrib_eval {F : Type*} [MeasurableSpace F] {φ : E → F} (hφ : Measurable φ) (i : ℕ) :
    IdentDistrib (fun ω : ℕ → E => φ (ω i)) φ (Measure.infinitePi fun _ : ℕ => P) P where
  aemeasurable_fst := (hφ.comp (measurable_pi_apply i)).aemeasurable
  aemeasurable_snd := hφ.aemeasurable
  map_eq := by
    have h := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
    rw [← h.map_eq, Measure.map_map hφ (measurable_pi_apply i), h.map_eq]
    rfl

 
theorem tendstoInDistribution_empMean {f : E → ℝ} (hf : Measurable f) (hi : MemLp f 2 P)
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 Var[f; P].toNNReal) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P)) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have h0 := identDistrib_eval (P := P) hf 0
  have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := Measure.infinitePi fun _ : ℕ => P)
    (X := fun i ω => f (ω i)) (Y := Z) (P' := ν) (by rwa [h0.variance_eq])
    (h0.memLp_iff.2 hi) (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => f) fun _ => hf)
    fun i => (identDistrib_eval hf i).trans h0.symm
  rw [h0.integral_eq] at h1
  convert h1 using 3 with n ω
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 := smul_empiricalMean_samplePrefix f n ω
    rw [empiricalMean_real, smul_eq_mul] at h2
    have h3 : (√(n : ℝ))⁻¹ * n = √n := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [← h2, ← mul_sub, ← mul_assoc, h3]

 
theorem tendstoInDistribution_empiricalMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : E → EuclideanSpace ℝ ι} (hΦ : Measurable Φ) (hi : MemLp Φ 2 P) {S : Matrix ι ι ℝ}
    (hS : ∀ i j, cov[(Φ · i), (Φ · j); P] = S i j) {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 S) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P))
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have h0 := identDistrib_eval (P := P) hΦ 0
  have hcov (i j : ι) : cov[fun ω : ℕ → E => Φ (ω 0) i, fun ω => Φ (ω 0) j;
      Measure.infinitePi fun _ : ℕ => P] = S i j := by
    have h := measurePreserving_eval_infinitePi (fun _ : ℕ => P) 0
    have h4 (k : ι) : AEStronglyMeasurable (Φ · k)
        ((Measure.infinitePi fun _ : ℕ => P).map (Function.eval 0)) := by
      rw [h.map_eq]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    rw [← hS i j]
    conv_rhs => rw [← h.map_eq]
    rw [covariance_map (h4 i) (h4 j) (measurable_pi_apply 0).aemeasurable]
    rfl
  have h1 := tendstoInDistribution_inv_sqrt_smul_sum_sub
    (P := Measure.infinitePi fun _ : ℕ => P) (X := fun i ω => Φ (ω i)) (Y := Z) (P' := ν) hZ hcov
    (h0.memLp_iff.2 hi) (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => Φ) fun _ => hΦ)
    fun i => (identDistrib_eval hΦ i).trans h0.symm
  rw [h0.integral_eq] at h1
  convert h1 using 3 with n ω
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h3 : (√(n : ℝ))⁻¹ * n = √n := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [← smul_empiricalMean_samplePrefix, ← smul_sub, smul_smul, h3]

end CentralLimit

namespace HarmonicRule

section NormedCentering

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 ≤ a)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F} {B : ℝ}
  (hΨ : StronglyMeasurable Ψ) (hB : ∀ x, ‖Ψ x‖ ≤ B)

include ha hΨ hB

 
theorem smul_integral_opinion_succ (n : ℕ) (ω : ℕ → E) :
    (a + (n + 1 : ℕ)) • ∫ z, Ψ z ∂R.opinion (n + 1) (samplePrefix (n + 1) ω) =
      (a + n) • ∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) +
        ∫ z, Ψ z ∂R.smoothing n (samplePrefix n ω, ω n) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have h0 : 0 < a + n + 1 := by positivity
  rw [samplePrefix_succ, R.update n (samplePrefix n ω) (ω n), CovarianceLoss.HilbertCoupling.integral_mixture (inv_pos.2 h0).le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))) (hi _) (hi _), smul_add,
    smul_smul, smul_smul, Nat.cast_succ, ← add_assoc, mul_sub, mul_one, mul_inv_cancel₀ h0.ne',
    one_smul, add_sub_cancel_right]




theorem telescoped_centering_sum (n : ℕ) (ω : ℕ → E) :
    (a + n) • (∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) -
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) =
      a • (∫ z, Ψ z ∂R.opinion 0 (samplePrefix 0 ω) - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) +
        ∑ i ∈ Finset.range n, (∫ z, Ψ z ∂R.smoothing i (samplePrefix i ω, ω i) - Ψ (ω i)) := by
  have h1 : (a + n) • ∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) =
      a • ∫ z, Ψ z ∂R.opinion 0 (samplePrefix 0 ω) +
        ∑ i ∈ Finset.range n, ∫ z, Ψ z ∂R.smoothing i (samplePrefix i ω, ω i) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [smul_integral_opinion_succ R ha hΨ hB k ω, ih, Finset.sum_range_succ, add_assoc]
  have h2 : (n : ℝ) • (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i) =
      ∑ i ∈ Finset.range n, Ψ (ω i) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  rw [Finset.sum_sub_distrib, smul_sub, h1, smul_sub, add_smul, h2]
  abel

end NormedCentering

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

 
noncomputable def displacement (Φ : E → H) (n : ℕ) (x : Fin n → E) (y : E) : H :=
  ∫ z, Φ z ∂(R.smoothing n (x, y)) - Φ y

theorem stronglyMeasurable_displacement (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable fun z : (Fin n → E) × E => R.displacement Φ n z.1 z.2 :=
  (hΦ.integral_kernel (κ := R.smoothing n)).sub (hΦ.comp_measurable measurable_snd)

theorem norm_displacement_le (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) (x : Fin n → E) (y : E) :
    ‖R.displacement Φ n x y‖ ≤ 2 * B := by
  have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
  rw [probReal_univ, mul_one] at h
  have h1 := norm_sub_le (∫ z, Φ z ∂(R.smoothing n (x, y))) (Φ y)
  rw [displacement]
  linarith [hB y]



theorem integral_displacement_opinion (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ)
    (x : Fin n → E) : ∫ y, R.displacement Φ n x y ∂(R.opinion n x) = 0 := by
  have hi : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := invariant_average (R.invariant n x) hi
  have h2 : Integrable (fun y => ∫ z, Φ z ∂(R.smoothing n (x, y))) (R.opinion n x) :=
    Integrable.of_bound ((hΦ.integral_kernel (κ := R.smoothing n)).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable B (ae_of_all _ fun y => by
        have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
        rwa [probReal_univ, mul_one] at h)
  simp only [Kernel.sectR_apply] at h1
  simp only [displacement]
  rw [integral_sub h2 hi, h1, sub_self]

 
theorem smul_opinion_succ (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ)
    (ω : ℕ → E) :
    (a + (n + 1 : ℕ)) • ∫ y, Φ y ∂(R.opinion (n + 1) (samplePrefix (n + 1) ω)) =
      (a + n) • ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) +
        ∫ y, Φ y ∂(R.smoothing n (samplePrefix n ω, ω n)) := by
  exact R.smul_integral_opinion_succ ha hΦ hB n ω



theorem telescoped_centering (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (n : ℕ) (ω : ℕ → E) :
    (a + n) • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω)) =
      a • (∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)) - empiricalMean Φ n (samplePrefix n ω)) +
        ∑ i ∈ Finset.range n, R.displacement Φ i (samplePrefix i ω) (ω i) := by
  have hm : empiricalMean Φ n (samplePrefix n ω) =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ (ω i) := by
    rw [empiricalMean, Finset.sum_range]
    rfl
  simpa only [hm, displacement] using R.telescoped_centering_sum ha hΦ hB n ω

variable {P : Measure E} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
 
theorem norm_centering_le (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    ‖√n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))‖ ≤
      (√n)⁻¹ * (a * (2 * B)) +
        ‖(√n)⁻¹ * ‖∑ i ∈ Finset.range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖‖ +
          ‖(√n)⁻¹ • centredSum P (R.displacement Φ) n ω‖ := by
  have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs : √(n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set D := ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)
  set M := ∑ i ∈ Finset.range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)
  set S := centredSum P (R.displacement Φ) n ω
  set I := ∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)) - empiricalMean Φ n (samplePrefix n ω)
  have h1 : (a + n) • D = a • I + (M + S) := by
    rw [R.telescoped_centering ha hΦ hB n ω]
    congr 1
    simp only [M, S, centredSum, Finset.sum_sub_distrib]
    abel
  have hI : ‖I‖ ≤ 2 * B := by
    have h2 := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
      (ae_of_all _ hB)
    rw [probReal_univ, mul_one] at h2
    have h3 : ‖empiricalMean Φ n (samplePrefix n ω)‖ ≤ B := by
      have h4 : ‖(n : ℝ) • empiricalMean Φ n (samplePrefix n ω)‖ ≤ n * B := by
        rw [smul_empiricalMean_samplePrefix]
        refine (norm_sum_le _ _).trans ?_
        have h5 := Finset.sum_le_card_nsmul (Finset.range n) (fun i => ‖Φ (ω i)‖) B
          fun i _ => hB _
        rwa [Finset.card_range, nsmul_eq_mul] at h5
      rw [norm_smul, Real.norm_natCast] at h4
      exact le_of_mul_le_mul_left h4 (by exact_mod_cast hn)
    linarith [norm_sub_le (∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)))
      (empiricalMean Φ n (samplePrefix n ω))]
  have h6 : (a + n) * ‖D‖ ≤ a * (2 * B) + ‖M‖ + ‖S‖ := by
    have h7 : ‖(a + n) • D‖ = (a + n) * ‖D‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← h7, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha]
    linarith [norm_add_le M S, mul_le_mul_of_nonneg_left hI ha]
  have h8 : (n : ℝ) * ‖D‖ ≤ a * (2 * B) + ‖M‖ + ‖S‖ :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg D)).trans h6
  have h9 : √(n : ℝ) * ‖D‖ ≤ (√n)⁻¹ * (a * (2 * B) + ‖M‖ + ‖S‖) := by
    rw [le_inv_mul_iff₀ hn0, ← mul_assoc, hs]
    exact h8
  rw [norm_smul, norm_smul, norm_mul, norm_norm, norm_inv, Real.norm_of_nonneg hn0.le]
  linarith

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H]






theorem tendstoInMeasure_centering (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hvar : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, nextVariance P (R.displacement Φ) i (samplePrefix i ω)) atTop 0)
    (hmean : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (√n)⁻¹ *
      ‖∑ i ∈ Finset.range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0 := by
  have hc : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * (a * (2 * B))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).mul_const (a * (2 * B))
    simpa using h
  refine tendstoInMeasure_of_norm_le_add hc hmean (tendstoInMeasure_centredSum
    (R.stronglyMeasurable_displacement hΦ) (R.norm_displacement_le hB) hvar) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  exact R.norm_centering_le ha hΦ hB hn ω

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in


theorem tendstoInDistribution_of_centering [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → H} (hΦ : StronglyMeasurable Φ)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    (hZ : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P))
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hZ ?_ fun n => ?_
  · refine hc.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Pi.sub_apply]
    rw [← smul_sub, sub_sub_sub_cancel_right]
  · exact ((((hΦ.integral_kernel (κ := R.opinion n)).comp_measurable
      (measurable_samplePrefix n)).sub stronglyMeasurable_const).const_smul
        _).measurable.aemeasurable




theorem tendstoInDistribution_opinion {f : E → ℝ} (ha : 0 ≤ a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B)
    (hvar : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, nextVariance P (R.displacement f) i (samplePrefix i ω)) atTop 0)
    (hmean : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (√n)⁻¹ *
      ‖∑ i ∈ Finset.range n, nextMean P (R.displacement f) i (samplePrefix i ω)‖) atTop 0)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[f; P].toNNReal) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, f y ∂P)) atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  R.tendstoInDistribution_of_centering hf.stronglyMeasurable
    (R.tendstoInMeasure_centering ha hf.stronglyMeasurable hB hvar hmean)
    (tendstoInDistribution_empMean hf (memLp_two_of_abs_le hf hB) hZ)




theorem tendstoInDistribution_opinion_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : E → EuclideanSpace ℝ ι} (ha : 0 ≤ a) (hΦ : Measurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hvar : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, nextVariance P (R.displacement Φ) i (samplePrefix i ω)) atTop 0)
    (hmean : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (√n)⁻¹ *
      ‖∑ i ∈ Finset.range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖) atTop 0)
    {S : Matrix ι ι ℝ} (hS : ∀ i j, cov[(Φ · i), (Φ · j); P] = S i j)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (multivariateGaussian 0 S) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        ∫ y, Φ y ∂P)) atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  R.tendstoInDistribution_of_centering hΦ.stronglyMeasurable
    (R.tendstoInMeasure_centering ha hΦ.stronglyMeasurable hB hvar hmean)
    (tendstoInDistribution_empiricalMean hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)) hS hZ)

end HarmonicRule

end CovarianceLoss.GaussianInterval
