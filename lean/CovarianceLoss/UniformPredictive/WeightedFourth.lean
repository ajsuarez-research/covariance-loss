import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Process.Filtration

















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {h q : ℕ → Ω → ℝ}



structure Predicted (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (h q : ℕ → Ω → ℝ) : Prop where
  hit_measurable : ∀ k, StronglyMeasurable[ℱ (k + 1)] (h k)
  mean_measurable : ∀ k, StronglyMeasurable[ℱ k] (q k)
  hit_nonneg : ∀ k ω, 0 ≤ h k ω
  hit_le_one : ∀ k ω, h k ω ≤ 1
  mean_nonneg : ∀ k ω, 0 ≤ q k ω
  mean_le_one : ∀ k ω, q k ω ≤ 1
  condExp_hit : ∀ k, μ[h k | ℱ k] =ᵐ[μ] q k

 
noncomputable def weightedSum (β : ℕ → ℝ) (h q : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, β k * (h k ω - q k ω)

theorem weightedSum_succ (β : ℕ → ℝ) (h q : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    weightedSum β h q (n + 1) ω = weightedSum β h q n ω + β n * (h n ω - q n ω) :=
  sum_range_succ _ n

 
theorem pow_four_step_le (M b : ℝ) {d : ℝ} (hd : d ^ 2 ≤ 1) :
    (M + b * d) ^ 4 ≤ M ^ 4 + 4 * b * M ^ 3 * d + (8 * b ^ 2 * M ^ 2 + 3 * b ^ 4) * d ^ 2 := by
  have h1 : 0 ≤ 2 * b ^ 2 * d ^ 2 * (M - b * d) ^ 2 := by positivity
  have h2 : 0 ≤ 3 * b ^ 4 * d ^ 2 * (1 - d ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hd)
  have h3 : M ^ 4 + 4 * b * M ^ 3 * d + (8 * b ^ 2 * M ^ 2 + 3 * b ^ 4) * d ^ 2 - (M + b * d) ^ 4 =
      2 * b ^ 2 * d ^ 2 * (M - b * d) ^ 2 + 3 * b ^ 4 * d ^ 2 * (1 - d ^ 2) := by ring
  linarith

theorem cross_term_le {S : ℝ} (hS : 0 < S) (M x : ℝ) :
    8 * M ^ 2 * x ≤ 1 / (2 * S) * M ^ 4 + 32 * S * x ^ 2 := by
  have h1 : 0 ≤ 1 / (2 * S) * (M ^ 2 - 8 * S * x) ^ 2 := by positivity
  have h2 : 1 / (2 * S) * (M ^ 2 - 8 * S * x) ^ 2 =
      1 / (2 * S) * M ^ 4 - 8 * M ^ 2 * x + 32 * S * x ^ 2 := by
    field_simp
    ring
  linarith

namespace Predicted

variable (H : Predicted μ ℱ h q)

include H

theorem abs_sub_le_one (k : ℕ) (ω : Ω) : |h k ω - q k ω| ≤ 1 := by
  rw [abs_le]
  constructor <;>
    linarith [H.hit_nonneg k ω, H.hit_le_one k ω, H.mean_nonneg k ω, H.mean_le_one k ω]

theorem stronglyMeasurable_weightedSum (β : ℕ → ℝ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (weightedSum β h q n) := by
  have h1 : weightedSum β h q n = ∑ k ∈ range n, fun ω => β k * (h k ω - q k ω) := by
    funext ω
    simp [weightedSum]
  rw [h1]
  refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
  have h2 : k + 1 ≤ n := mem_range.1 hk
  exact (((H.hit_measurable k).mono (ℱ.mono h2)).sub
    ((H.mean_measurable k).mono (ℱ.mono (k.le_succ.trans h2)))).const_mul _

theorem abs_weightedSum_le (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    |weightedSum β h q n ω| ≤ ∑ k ∈ range n, |β k| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (H.abs_sub_le_one k ω)

variable [IsProbabilityMeasure μ]

theorem integrable_hit (k : ℕ) : Integrable (h k) μ :=
  .of_bound ((H.hit_measurable k).mono (ℱ.le _)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (H.hit_nonneg k ω)]
    exact H.hit_le_one k ω)

theorem integrable_mean (k : ℕ) : Integrable (q k) μ :=
  .of_bound ((H.mean_measurable k).mono (ℱ.le _)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (H.mean_nonneg k ω)]
    exact H.mean_le_one k ω)

 
theorem integral_mul_hit {k : ℕ} {Y : Ω → ℝ} (hY : StronglyMeasurable[ℱ k] Y) {C : ℝ}
    (hC : ∀ ω, |Y ω| ≤ C) : ∫ ω, Y ω * h k ω ∂μ = ∫ ω, Y ω * q k ω ∂μ := by
  have h1 : Integrable (fun ω => Y ω * h k ω) μ :=
    (H.integrable_hit k).bdd_mul (hY.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ hC)
  have h2 := condExp_mul_of_stronglyMeasurable_left hY h1 (H.integrable_hit k)
  rw [← integral_condExp (ℱ.le k)]
  refine integral_congr_ae ?_
  filter_upwards [h2, H.condExp_hit k] with ω h3 h4
  exact h3.trans (by rw [Pi.mul_apply, h4])



theorem integral_step_le {k : ℕ} {G A L Y : Ω → ℝ} (hG : Integrable G μ) (hA : Integrable A μ)
    (hL : StronglyMeasurable[ℱ k] L) (hY : StronglyMeasurable[ℱ k] Y) {C D : ℝ}
    (hC : ∀ ω, |L ω| ≤ C) (hD : ∀ ω, |Y ω| ≤ D) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hle : ∀ ω, G ω ≤ A ω + L ω * (h k ω - q k ω) +
      Y ω * (h k ω - 2 * h k ω * q k ω + q k ω ^ 2)) :
    ∫ ω, G ω ∂μ ≤ ∫ ω, A ω ∂μ + ∫ ω, Y ω * q k ω ∂μ := by
  have hq := H.mean_measurable k
  have hT : StronglyMeasurable[ℱ k] fun ω => L ω + Y ω * (1 - 2 * q k ω) :=
    hL.add (hY.mul (stronglyMeasurable_const.sub (hq.const_mul 2)))
  have hq1 (ω : Ω) : |q k ω| ≤ 1 := by
    rw [abs_of_nonneg (H.mean_nonneg k ω)]
    exact H.mean_le_one k ω
  have hq2 (ω : Ω) : |1 - 2 * q k ω| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [H.mean_nonneg k ω, H.mean_le_one k ω]
  have hTb (ω : Ω) : |L ω + Y ω * (1 - 2 * q k ω)| ≤ C + D := by
    refine (abs_add_le _ _).trans (add_le_add (hC ω) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq2 ω)).trans (hD ω)
  have hTi : Integrable (fun ω => (L ω + Y ω * (1 - 2 * q k ω)) * h k ω) μ :=
    (H.integrable_hit k).bdd_mul (hT.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ hTb)
  have hTq : Integrable (fun ω => (L ω + Y ω * (1 - 2 * q k ω)) * q k ω) μ :=
    (H.integrable_mean k).bdd_mul (hT.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ hTb)
  have hU : StronglyMeasurable[ℱ k] fun ω => -L ω + Y ω * q k ω := hL.neg.add (hY.mul hq)
  have hUb (ω : Ω) : |-L ω + Y ω * q k ω| ≤ C + D := by
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hC ω) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq1 ω)).trans (hD ω)
  have hUi : Integrable (fun ω => (-L ω + Y ω * q k ω) * q k ω) μ :=
    (H.integrable_mean k).bdd_mul (hU.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ hUb)
  have hYq : Integrable (fun ω => Y ω * q k ω) μ :=
    (H.integrable_mean k).bdd_mul (hY.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ hD)
  calc ∫ ω, G ω ∂μ ≤ ∫ ω, (A ω + (L ω + Y ω * (1 - 2 * q k ω)) * h k ω +
        (-L ω + Y ω * q k ω) * q k ω) ∂μ := by
        refine integral_mono hG ((hA.add hTi).add hUi) fun ω => (hle ω).trans (le_of_eq ?_)
        ring
    _ = ∫ ω, A ω ∂μ + ∫ ω, (L ω + Y ω * (1 - 2 * q k ω)) * q k ω ∂μ +
        ∫ ω, (-L ω + Y ω * q k ω) * q k ω ∂μ := by
        have h1 := integral_add (hA.add hTi) hUi
        have h2 := integral_add hA hTi
        rw [H.integral_mul_hit hT hTb] at h2
        exact h1.trans (congrArg₂ (· + ·) h2 rfl)
    _ = ∫ ω, A ω ∂μ + ∫ ω, (Y ω * q k ω - Y ω * q k ω ^ 2) ∂μ := by
        rw [add_assoc, ← integral_add hTq hUi]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change (L ω + Y ω * (1 - 2 * q k ω)) * q k ω + (-L ω + Y ω * q k ω) * q k ω =
          Y ω * q k ω - Y ω * q k ω ^ 2
        ring
    _ ≤ ∫ ω, A ω ∂μ + ∫ ω, Y ω * q k ω ∂μ := by
        refine add_le_add le_rfl (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) hYq
          (ae_of_all _ fun ω => ?_))
        · have h1 : Y ω * q k ω - Y ω * q k ω ^ 2 = Y ω * q k ω * (1 - q k ω) := by ring
          change 0 ≤ Y ω * q k ω - Y ω * q k ω ^ 2
          rw [h1]
          exact mul_nonneg (mul_nonneg (hY0 ω) (H.mean_nonneg k ω))
            (sub_nonneg.2 (H.mean_le_one k ω))
        · exact sub_le_self _ (mul_nonneg (hY0 ω) (sq_nonneg _))

theorem integrable_weightedSum_pow (β : ℕ → ℝ) (n m : ℕ) :
    Integrable (fun ω => weightedSum β h q n ω ^ m) μ := by
  refine .of_bound
    (((H.stronglyMeasurable_weightedSum β n).pow m).mono (ℱ.le n)).aestronglyMeasurable
    ((∑ k ∈ range n, |β k|) ^ m) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (H.abs_weightedSum_le β n ω) m

omit [IsProbabilityMeasure μ] in
theorem sq_sub_le (k : ℕ) (ω : Ω) :
    (h k ω - q k ω) ^ 2 ≤ h k ω - 2 * h k ω * q k ω + q k ω ^ 2 := by
  nlinarith [H.hit_nonneg k ω, H.hit_le_one k ω]

variable {p : ℝ} (hp : ∀ k, ∫ ω, q k ω ∂μ = p)

include hp

 
theorem integral_sq_le (β : ℕ → ℝ) (n : ℕ) :
    ∫ ω, weightedSum β h q n ω ^ 2 ∂μ ≤ (∑ k ∈ range n, β k ^ 2) * p := by
  induction n with
  | zero => simp [weightedSum]
  | succ n ih =>
    have hM := H.stronglyMeasurable_weightedSum β n
    have h1 := H.integral_step_le (k := n) (G := fun ω => weightedSum β h q (n + 1) ω ^ 2)
      (A := fun ω => weightedSum β h q n ω ^ 2)
      (L := fun ω => 2 * β n * weightedSum β h q n ω) (Y := fun _ => β n ^ 2)
      (C := |2 * β n| * ∑ k ∈ range n, |β k|) (D := β n ^ 2)
      (H.integrable_weightedSum_pow β (n + 1) 2) (H.integrable_weightedSum_pow β n 2)
      (hM.const_mul _) stronglyMeasurable_const
      (fun ω => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (H.abs_weightedSum_le β n ω) (abs_nonneg _))
      (fun ω => (abs_of_nonneg (sq_nonneg _)).le) (fun ω => sq_nonneg _) (fun ω => by
        rw [weightedSum_succ]
        nlinarith [mul_le_mul_of_nonneg_left (H.sq_sub_le n ω) (sq_nonneg (β n))])
    rw [integral_const_mul, hp n] at h1
    rw [sum_range_succ, add_mul]
    linarith

 
theorem integral_sq_mul_mean_le (β : ℕ → ℝ) (n : ℕ) {S ρ : ℝ} (hS : 0 < S)
    (hρ : ∀ k, ∫ ω, (q k ω - p) ^ 2 ∂μ ≤ ρ * p) :
    8 * ∫ ω, weightedSum β h q n ω ^ 2 * q n ω ∂μ ≤
      1 / (2 * S) * ∫ ω, weightedSum β h q n ω ^ 4 ∂μ + 32 * S * (ρ * p) +
        8 * p * ((∑ k ∈ range n, β k ^ 2) * p) := by
  have hp0 : 0 ≤ p := (hp 0) ▸ integral_nonneg fun ω => H.mean_nonneg 0 ω
  have i1 := H.integrable_weightedSum_pow (μ := μ) β n 4
  have i2 := H.integrable_weightedSum_pow (μ := μ) β n 2
  have i3 : Integrable (fun ω => (q n ω - p) ^ 2) μ := by
    refine .of_bound (((H.mean_measurable n).sub stronglyMeasurable_const).pow 2 |>.mono
      (ℱ.le n)).aestronglyMeasurable ((1 + |p|) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) 2
    rw [abs_of_nonneg (H.mean_nonneg n ω)]
    exact H.mean_le_one n ω
  have h1 (ω : Ω) : 8 * (weightedSum β h q n ω ^ 2 * q n ω) ≤
      1 / (2 * S) * weightedSum β h q n ω ^ 4 + 32 * S * (q n ω - p) ^ 2 +
        8 * p * weightedSum β h q n ω ^ 2 := by
    have h2 := cross_term_le hS (weightedSum β h q n ω) (q n ω - p)
    linarith
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_)
    (((i1.const_mul _).add (i3.const_mul _)).add (i2.const_mul _)) (ae_of_all _ h1)).trans ?_
  · exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (H.mean_nonneg n ω))
  · have h3 : ∫ ω, (1 / (2 * S) * weightedSum β h q n ω ^ 4 + 32 * S * (q n ω - p) ^ 2 +
        8 * p * weightedSum β h q n ω ^ 2) ∂μ =
          1 / (2 * S) * ∫ ω, weightedSum β h q n ω ^ 4 ∂μ + 32 * S * ∫ ω, (q n ω - p) ^ 2 ∂μ +
            8 * p * ∫ ω, weightedSum β h q n ω ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul _) (i3.const_mul _)]
      exact integral_add ((i1.const_mul _).add (i3.const_mul _)) (i2.const_mul _)
    refine h3.le.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (hρ n) (by positivity)
    · exact mul_le_mul_of_nonneg_left (H.integral_sq_le hp β n) (by positivity)

 
theorem integral_pow_four_succ_le (β : ℕ → ℝ) (n : ℕ) :
    ∫ ω, weightedSum β h q (n + 1) ω ^ 4 ∂μ ≤ ∫ ω, weightedSum β h q n ω ^ 4 ∂μ +
      β n ^ 2 * (8 * ∫ ω, weightedSum β h q n ω ^ 2 * q n ω ∂μ) + 3 * β n ^ 4 * p := by
  obtain ⟨M, hM⟩ : ∃ M, M = weightedSum β h q n := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k ∈ range n, |β k| := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = β n := ⟨_, rfl⟩
  have hMm : StronglyMeasurable[ℱ n] M := hM ▸ H.stronglyMeasurable_weightedSum β n
  have hMb (ω : Ω) : |M ω| ≤ T := by
    rw [hM, hT]
    exact H.abs_weightedSum_le β n ω
  have hM2 (ω : Ω) : M ω ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMb ω) 2
  have hi4 : Integrable (fun ω => M ω ^ 4) μ := hM ▸ H.integrable_weightedSum_pow β n 4
  have hG : Integrable (fun ω => (M ω + b * (h n ω - q n ω)) ^ 4) μ := by
    have h1 := H.integrable_weightedSum_pow (μ := μ) β (n + 1) 4
    simp only [weightedSum_succ] at h1
    rwa [hM, hb]
  have hY0 (ω : Ω) : 0 ≤ 8 * b ^ 2 * M ω ^ 2 + 3 * b ^ 4 := by positivity
  have hLb (ω : Ω) : |4 * b * M ω ^ 3| ≤ |4 * b| * T ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMb ω) 3) (abs_nonneg _)
  have hYb (ω : Ω) : |8 * b ^ 2 * M ω ^ 2 + 3 * b ^ 4| ≤ 8 * b ^ 2 * T ^ 2 + 3 * b ^ 4 := by
    rw [abs_of_nonneg (hY0 ω)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hM2 ω) (by positivity)) le_rfl
  have hle (ω : Ω) : (M ω + b * (h n ω - q n ω)) ^ 4 ≤ M ω ^ 4 +
      4 * b * M ω ^ 3 * (h n ω - q n ω) +
        (8 * b ^ 2 * M ω ^ 2 + 3 * b ^ 4) * (h n ω - 2 * h n ω * q n ω + q n ω ^ 2) := by
    have h2 : (h n ω - q n ω) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (H.abs_sub_le_one n ω)
    exact (pow_four_step_le _ _ h2).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (H.sq_sub_le n ω) (hY0 ω)))
  have hL : StronglyMeasurable[ℱ n] fun ω => 4 * b * M ω ^ 3 := (hMm.pow 3).const_mul _
  have hY : StronglyMeasurable[ℱ n] fun ω => 8 * b ^ 2 * M ω ^ 2 + 3 * b ^ 4 :=
    ((hMm.pow 2).const_mul _).add stronglyMeasurable_const
  have h1 := H.integral_step_le hG hi4 hL hY hLb hYb hY0 hle
  have i1 : Integrable (fun ω => M ω ^ 2 * q n ω) μ :=
    (H.integrable_mean n).bdd_mul ((hMm.pow 2).mono (ℱ.le n)).aestronglyMeasurable
      (c := T ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hM2 ω)
  have h2 : ∫ ω, (8 * b ^ 2 * M ω ^ 2 + 3 * b ^ 4) * q n ω ∂μ =
      b ^ 2 * (8 * ∫ ω, M ω ^ 2 * q n ω ∂μ) + 3 * b ^ 4 * p := by
    have h3 : ∫ ω, (8 * b ^ 2 * (M ω ^ 2 * q n ω) + 3 * b ^ 4 * q n ω) ∂μ =
        8 * b ^ 2 * ∫ ω, M ω ^ 2 * q n ω ∂μ + 3 * b ^ 4 * ∫ ω, q n ω ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_add (i1.const_mul _) ((H.integrable_mean n).const_mul _)
    rw [hp n] at h3
    rw [← mul_assoc, mul_comm (b ^ 2) 8, ← h3]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change (8 * b ^ 2 * M ω ^ 2 + 3 * b ^ 4) * q n ω =
      8 * b ^ 2 * (M ω ^ 2 * q n ω) + 3 * b ^ 4 * q n ω
    ring
  rw [h2, hM, hb] at h1
  simp only [weightedSum_succ]
  rw [add_assoc]
  exact h1

 
theorem integral_pow_four_le {β : ℕ → ℝ} {n : ℕ} {S α ρ : ℝ} (hS : 0 < S)
    (hβ : ∀ k < n, 0 ≤ β k ∧ β k ≤ α) (hβS : ∑ k ∈ range n, β k ^ 2 ≤ S)
    (hρ : ∀ k, ∫ ω, (q k ω - p) ^ 2 ∂μ ≤ ρ * p) :
    ∫ ω, weightedSum β h q n ω ^ 4 ∂μ ≤
      16 * S ^ 2 * p ^ 2 + 64 * S ^ 2 * ρ * p + 6 * α ^ 2 * S * p := by
  have hp0 : 0 ≤ p := (hp 0) ▸ integral_nonneg fun ω => H.mean_nonneg 0 ω
  have hρ0 : 0 ≤ ρ * p := (integral_nonneg fun ω => sq_nonneg _).trans (hρ 0)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8 * S * p ^ 2 + 32 * S * (ρ * p) + 3 * α ^ 2 * p := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have key (m : ℕ) (hm : m ≤ n) : ∫ ω, weightedSum β h q m ω ^ 4 ∂μ ≤
      2 * B * ∑ k ∈ range m, β k ^ 2 := by
    induction m with
    | zero => simp [weightedSum]
    | succ m ih =>
      have hmn : m < n := hm
      have hSm : ∑ k ∈ range m, β k ^ 2 ≤ S :=
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hmn.le)
          fun _ _ _ => sq_nonneg _).trans hβS
      have h1 := H.integral_pow_four_succ_le hp β m
      have h2 := H.integral_sq_mul_mean_le hp β m hS hρ
      have h3 : 1 / (2 * S) * ∫ ω, weightedSum β h q m ω ^ 4 ∂μ ≤ B := by
        have h4 := mul_le_mul_of_nonneg_left
          ((ih hmn.le).trans (mul_le_mul_of_nonneg_left hSm (by positivity)))
          (by positivity : 0 ≤ 1 / (2 * S))
        refine h4.trans (le_of_eq ?_)
        field_simp
      have h4 : 8 * p * ((∑ k ∈ range m, β k ^ 2) * p) ≤ 8 * S * p ^ 2 := by
        have h5 := mul_le_mul_of_nonneg_right hSm (by positivity : 0 ≤ 8 * p ^ 2)
        linarith
      have h5 : β m ^ 4 ≤ α ^ 2 * β m ^ 2 := by
        have h6 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hβ m hmn).1 (hβ m hmn).2 2) (sq_nonneg (β m))
        calc β m ^ 4 = β m ^ 2 * β m ^ 2 := by ring
          _ ≤ _ := h6
      have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (add_le_add h3 le_rfl) h4))
        (sq_nonneg (β m))
      have h7 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 3 * p)
      have h8 : β m ^ 2 * (B + 32 * S * (ρ * p) + 8 * S * p ^ 2) +
          α ^ 2 * β m ^ 2 * (3 * p) = 2 * B * β m ^ 2 := by
        rw [hB]
        ring
      rw [sum_range_succ, mul_add]
      linarith [ih hmn.le]
  refine (key n le_rfl).trans ((mul_le_mul_of_nonneg_left hβS (by positivity)).trans
    (le_of_eq ?_))
  rw [hB]
  ring

end Predicted

end CovarianceLoss.UniformPredictive
