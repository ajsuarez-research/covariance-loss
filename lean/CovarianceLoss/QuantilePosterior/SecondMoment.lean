import CovarianceLoss.LocalizedSampling.GaussianPath
import CovarianceLoss.QuantilePosterior.TailLimit














namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

 
theorem integral_norm_sq_le {E : Type*} [NormedAddCommGroup E] {Y : Ω → E}
    (hY : AEStronglyMeasurable Y P) (h4 : Integrable (fun ω => ‖Y ω‖ ^ 4) P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫ ω, ‖Y ω‖ ^ 4 ∂P ≤ C ^ 2) : MemLp Y 2 P ∧ ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ C := by
  have h0 (ω : Ω) : (‖Y ω‖ ^ 2) ^ 2 = ‖Y ω‖ ^ 4 := by ring
  have h1 : MemLp (fun ω => ‖Y ω‖ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (f := fun ω => ‖Y ω‖ ^ 2) (hY.norm.pow 2)).2
      (by simpa only [h0] using h4)
  refine ⟨(memLp_two_iff_integrable_sq_norm hY).2 (h1.integrable one_le_two), ?_⟩
  have h2 := variance_nonneg (fun ω => ‖Y ω‖ ^ 2) P
  rw [variance_eq_sub h1] at h2
  simp only [Pi.pow_apply, h0] at h2
  exact (pow_le_pow_iff_left₀ (integral_nonneg fun ω => sq_nonneg _) hC two_ne_zero).1
    (by linarith)

section Steps

variable {h : ℕ → Ω → Path} (H : RankPaths h P) (L : StrongDual ℝ Path) (w : ℕ → ℝ)

include H

omit [IsProbabilityMeasure P] in
theorem RankPaths.norm_step_le (i : ℕ) (ω : Ω) : ‖identityPath - h i ω‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun u => ?_
  change |(u : ℝ) - h i ω u| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(H.mem_Icc i ω u).1, (H.mem_Icc i ω u).2, u.2.1, u.2.2]

theorem RankPaths.integrable_step (i : ℕ) : Integrable (fun ω => identityPath - h i ω) P :=
  Integrable.of_bound (measurable_const.sub (H.measurable i)).aestronglyMeasurable 1
    (ae_of_all _ (H.norm_step_le i))

theorem RankPaths.integral_dual_step (i : ℕ) : ∫ ω, L (identityPath - h i ω) ∂P = 0 := by
  rw [L.integral_comp_comm (H.integrable_step i)]
  have h1 : ∫ ω, (identityPath - h i ω) ∂P = 0 := by
    ext u
    have h2 := (ContinuousMap.evalCLM ℝ u : Path →L[ℝ] ℝ).integral_comp_comm (H.integrable_step i)
    simp only [ContinuousMap.evalCLM_apply] at h2
    rw [← h2]
    change ∫ ω, ((u : ℝ) - h i ω u) ∂P = 0
    rw [integral_sub (integrable_const _) (H.integrable_apply i u), H.integral_eq, integral_const,
      probReal_univ, one_smul, sub_self]
  rw [h1]
  exact _root_.map_zero L

theorem RankPaths.memLp_dual_step (i : ℕ) :
    MemLp (fun ω => w i * L (identityPath - h i ω)) 2 P := by
  have h1 : MemLp (fun ω => identityPath - h i ω) 2 P :=
    MemLp.of_bound (H.integrable_step i).aestronglyMeasurable 1 (ae_of_all _ (H.norm_step_le i))
  exact (L.comp_memLp' h1).const_mul (w i)

omit H [IsProbabilityMeasure P] [MeasurableSpace Ω] in
theorem dual_partialSum (k : ℕ) (ω : Ω) :
    L (partialSum w h k ω) = ∑ i ∈ range k, w i * L (identityPath - h i ω) := by
  rw [partialSum, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem RankPaths.integral_dual_partialSum (k : ℕ) :
    ∫ ω, L (partialSum w h k ω) ∂P = 0 := by
  simp only [dual_partialSum]
  rw [integral_finsetSum _ fun i _ => (H.memLp_dual_step L w i).integrable one_le_two]
  exact sum_eq_zero fun i _ => by rw [integral_const_mul, H.integral_dual_step, mul_zero]

theorem RankPaths.memLp_dual_partialSum (k : ℕ) :
    MemLp (fun ω => L (partialSum w h k ω)) 2 P := by
  simp only [dual_partialSum]
  exact memLp_finsetSum _ fun i _ => H.memLp_dual_step L w i

 
theorem RankPaths.integral_dual_partialSum_sq (k : ℕ) :
    ∫ ω, L (partialSum w h k ω) ^ 2 ∂P =
      ∑ i ∈ range k, w i ^ 2 * ∫ ω, L (identityPath - h i ω) ^ 2 ∂P := by
  have h1 : iIndepFun (fun i ω => w i * L (identityPath - h i ω)) P :=
    H.indep.comp (fun i x => w i * L (identityPath - x)) fun i => by fun_prop
  have h2 := IndepFun.variance_sum (s := range k) (fun i _ => H.memLp_dual_step L w i)
    fun i _ j _ hij => h1.indepFun hij
  have h3 : (∑ i ∈ range k, fun ω => w i * L (identityPath - h i ω)) =
      fun ω => L (partialSum w h k ω) := by
    funext ω
    rw [Finset.sum_apply, dual_partialSum]
  rw [h3, variance_of_integral_eq_zero (H.memLp_dual_partialSum L w k).aemeasurable
    (H.integral_dual_partialSum L w k)] at h2
  rw [h2]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_of_integral_eq_zero (H.memLp_dual_step L w i).aemeasurable
    (by rw [integral_const_mul, H.integral_dual_step, mul_zero]), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_pow _ _ _)

end Steps

namespace IsLimitSum

variable {h : ℕ → Ω → Path} {w : ℕ → ℝ} {X : Ω → Path}

 
theorem integral_norm_sub_partialSum_sq_le (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) (k : ℕ) :
    MemLp (fun ω => X ω - partialSum w h k ω) 2 P ∧
      ∫ ω, ‖X ω - partialSum w h k ω‖ ^ 2 ∂P ≤ 200 * ∑' i, w (k + i) ^ 2 := by
  obtain ⟨h1, h2⟩ := hX.integral_norm_sub_partialSum_le H hw k
  have h3 : 0 ≤ ∑' i, w (k + i) ^ 2 := tsum_nonneg fun i => sq_nonneg _
  refine integral_norm_sq_le ?_ h1 (by positivity) (h2.trans ?_)
  · exact ((hX.aemeasurable H).sub (H.measurable_partialSum w k).aemeasurable).aestronglyMeasurable
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem memLp_two (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) : MemLp X 2 P := by
  have h1 := (hX.integral_norm_sub_partialSum_sq_le H hw 0).1
  simpa only [partialSum, range_zero, sum_empty, sub_zero] using h1

theorem memLp_dual (hX : IsLimitSum w h X P) (H : RankPaths h P) (hw : Summable fun i => w i ^ 2)
    (L : StrongDual ℝ Path) : MemLp (fun ω => L (X ω)) 2 P :=
  L.comp_memLp' (hX.memLp_two H hw)

 
theorem tendsto_integral_dual_sub_sq (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) (L : StrongDual ℝ Path) :
    Tendsto (fun k => ∫ ω, (L (partialSum w h k ω) - L (X ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ‖L‖ ^ 2 * (200 * ∑' i, w (k + i) ^ 2)) atTop (𝓝 0) := by
    have h2 := ((tendsto_sum_nat_add fun i => w i ^ 2).const_mul 200).const_mul (‖L‖ ^ 2)
    simpa only [mul_zero, add_comm] using h2
  refine squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _) (fun k => ?_) h1
  obtain ⟨h2, h3⟩ := hX.integral_norm_sub_partialSum_sq_le H hw k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖L‖))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    (h2.integrable_norm_pow two_ne_zero |>.const_mul _) (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [← mul_pow, ← map_sub, ← sq_abs, ← Real.norm_eq_abs, norm_sub_rev (X ω)]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

 
theorem integral_dual_eq_zero (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) (L : StrongDual ℝ Path) : ∫ ω, L (X ω) ∂P = 0 := by
  have h1 := hX.tendsto_integral_dual_sub_sq H hw L
  have h2 (k : ℕ) : |∫ ω, L (X ω) ∂P| ≤ √(∫ ω, (L (partialSum w h k ω) - L (X ω)) ^ 2 ∂P) := by
    have h3 := (H.memLp_dual_partialSum L w k).sub (hX.memLp_dual H hw L)
    have h4 := variance_nonneg ((fun ω => L (partialSum w h k ω)) - fun ω => L (X ω)) P
    rw [variance_eq_sub h3, integral_sub' ((H.memLp_dual_partialSum L w k).integrable one_le_two)
      ((hX.memLp_dual H hw L).integrable one_le_two), H.integral_dual_partialSum, zero_sub,
      neg_sq] at h4
    exact Real.abs_le_sqrt (sub_nonneg.1 h4)
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h5
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h5 h2) (abs_nonneg _))

 
theorem integral_dual_sq (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) (L : StrongDual ℝ Path) : ∫ ω, L (X ω) ^ 2 ∂P =
      ∑' i, w i ^ 2 * ∫ ω, L (identityPath - h i ω) ^ 2 ∂P := by
  have h1 := LocalizedSampling.tendsto_integral_sq (hX.memLp_dual H hw L)
    (H.memLp_dual_partialSum L w) (hX.tendsto_integral_dual_sub_sq H hw L)
  simp only [H.integral_dual_partialSum_sq] at h1
  have h2 (i : ℕ) : 0 ≤ w i ^ 2 * ∫ ω, L (identityPath - h i ω) ^ 2 ∂P :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _)
  exact ((hasSum_iff_tendsto_nat_of_nonneg h2 _).2 h1).tsum_eq.symm

end IsLimitSum

 
theorem tendsto_integral_dual_sq_tail {h : ℕ → Ω → Path} (H : RankPaths h P) {γ : ℕ → ℝ}
    (hγ : Summable fun i => γ i ^ 2) {S : ℕ → Ω → Path}
    (hS : ∀ n, IsLimitSum (fun i => γ (n + i)) (fun i => h (n + i)) (S n) P) {c : ℕ → ℝ} {s v : ℝ}
    (hc : Tendsto (fun n => c n ^ 2 * ∑' i, γ (n + i) ^ 2) atTop (𝓝 (s ^ 2)))
    (L : StrongDual ℝ Path)
    (hv : Tendsto (fun i => ∫ ω, L (identityPath - h i ω) ^ 2 ∂P) atTop (𝓝 v)) :
    Tendsto (fun n => c n ^ 2 * ∫ ω, L (S n ω) ^ 2 ∂P) atTop (𝓝 (s ^ 2 * v)) := by
  have h1 (n : ℕ) : Summable fun i => γ (n + i) ^ 2 := by
    simpa only [add_comm] using (summable_nat_add_iff n).2 hγ
  have h2 := tendsto_tsum_mul (a := fun n i => c n ^ 2 * γ (n + i) ^ 2)
    (fun n i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun n => (h1 n).mul_left _)
      (by simpa only [tsum_mul_left] using hc) hv
  refine h2.congr fun n => ?_
  rw [(hS n).integral_dual_sq (H.shift n) (h1 n) L, ← tsum_mul_left]
  exact tsum_congr fun i => mul_assoc _ _ _

end CovarianceLoss.QuantilePosterior
