import CovarianceLoss.GaussianInterval.CeilingConditions
import CovarianceLoss.GaussianInterval.CellKernel
import CovarianceLoss.GaussianInterval.WidthLimit















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

section Cells

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} {K : Kernel E E} [IsMarkovKernel K]
  {f : E → ℝ} {B : ℝ}

 
theorem IsCellKernel.cellMean_comp (hK : IsCellKernel Q₀ K) (F : Measure E → ℝ) (x : E) :
    cellMean K (fun y => F (K y)) x = F (K x) := by
  have h : (fun y => F (K y)) =ᵐ[K x] fun _ => F (K x) := by
    filter_upwards [hK.carried x] with y hy
    rw [hy]
  rw [cellMean, integral_congr_ae h]
  simp

theorem IsCellKernel.cellMean_cellMean (hK : IsCellKernel Q₀ K) (f : E → ℝ) :
    cellMean K (cellMean K f) = cellMean K f :=
  funext fun x => hK.cellMean_comp (fun q => ∫ y, f y ∂q) x

theorem IsCellKernel.cellMean_sq_cellMean (hK : IsCellKernel Q₀ K) (f : E → ℝ) :
    cellMean K (fun y => cellMean K f y ^ 2) = fun x => cellMean K f x ^ 2 :=
  funext fun x => hK.cellMean_comp (fun q => (∫ y, f y ∂q) ^ 2) x

theorem IsCellKernel.cellMean_cellVariance (hK : IsCellKernel Q₀ K) (f : E → ℝ) :
    cellMean K (cellVariance K f) = cellVariance K f :=
  funext fun x => hK.cellMean_comp (fun q => Var[f; q]) x

theorem cellVariance_nonneg (K : Kernel E E) (f : E → ℝ) (x : E) : 0 ≤ cellVariance K f x :=
  variance_nonneg _ _

theorem abs_cellVariance_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (x : E) :
    |cellVariance K f x| ≤ B ^ 2 := by
  rw [abs_of_nonneg (cellVariance_nonneg K f x)]
  exact variance_le_sq_of_abs_le hf hB

theorem measurable_cellVariance (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    Measurable (cellVariance K f) := by
  have h : cellVariance K f = fun x =>
      cellMean K (fun y => f y ^ 2) x - cellMean K f x ^ 2 := by
    funext x
    rw [cellVariance, variance_eq_sub (memLp_two_of_abs_le hf hB)]
    rfl
  rw [h]
  exact (measurable_cellMean (hf.pow_const 2)).sub ((measurable_cellMean hf).pow_const 2)

end Cells

section Statistics

variable {E : Type*} [MeasurableSpace E] {P : Measure E}

 
theorem converges_of_abs_le {X : ∀ n, (Fin n → E) → ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n x, |X n x| ≤ ε n) : ConvergesInProbability P X 0 := by
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm]
  intro δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hε.eventually_lt_const hδ] with n hn
  have h1 : {ω : ℕ → E | δ ≤ ‖X n (samplePrefix n ω) - 0‖} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    rw [mem_ofPred_eq, sub_zero] at hω
    exact absurd (hω.trans (h n _)) (not_le.mpr hn)
  rw [h1, measure_empty]

theorem ConvergesInProbability.of_abs_sub_le {X Y : ∀ n, (Fin n → E) → ℝ} {c : ℝ} {ε : ℕ → ℝ}
    (hY : ConvergesInProbability P Y c) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n x, |X n x - Y n x| ≤ ε n) : ConvergesInProbability P X c := by
  refine ((converges_of_abs_le hε h).comp₂ hY (φ := fun p => p.1 + p.2) (by fun_prop)).congr
    (fun n x => ?_) ?_ <;> simp

 
theorem tendsto_const_mul_sqrt_div {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun n : ℕ => C * (√(n : ℝ) / (a + n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => √(n : ℝ) / (a + n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr h3),
      Real.mul_self_sqrt h3.le]
    linarith
  simpa using h2.const_mul C

theorem tendsto_const_div_add_nat {a : ℝ} (C : ℝ) :
    Tendsto (fun n : ℕ => C / (a + n)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop).const_div_atTop C

theorem tendsto_nat_div_add {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) / (a + n + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - (a + 1) / (a + 1 + n)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_add_nat (a := a + 1) (a + 1))
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  have h2 : a + 1 + n ≠ 0 := by positivity
  have h3 : a + n + 1 ≠ 0 := by positivity
  field_simp
  ring

omit [MeasurableSpace E] in
theorem abs_empMean_le {φ : E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |φ x| ≤ B) (n : ℕ)
    (x : Fin n → E) : |empMean φ n x| ≤ B := by
  rw [empMean, abs_mul, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hB0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inv_mul_le_iff₀ hn0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hB (x i)).trans ?_)
  simp

end Statistics

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a) (hK : IsCellKernel Q₀ K)
  {f φ : E → ℝ} {B : ℝ}

 
theorem abs_integral_ofCellKernel_sub_le (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    |∫ y, φ y ∂((ofCellKernel ha hK).opinion n x) - empMean (cellMean K φ) n x| ≤
      2 * a * B / (a + n) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_abs_le (q := Q₀) hB)
  have h1 : |∫ y, φ y ∂Q₀| ≤ B := abs_integral_le_of_abs_le hB
  have h2 := abs_empMean_le hB0 (abs_cellMean_le (K := K) hB) n x
  have hn : (0 : ℝ) < a + n := by positivity
  have h3 : ∫ y, φ y ∂((ofCellKernel ha hK).opinion n x) - empMean (cellMean K φ) n x =
      a / (a + n) * (∫ y, φ y ∂Q₀ - empMean (cellMean K φ) n x) := by
    rw [integral_ofCellKernel_opinion ha hK hφ hB, empMean]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
      ring
  rw [h3, abs_mul, abs_of_nonneg (by positivity)]
  calc a / (a + n) * |∫ y, φ y ∂Q₀ - empMean (cellMean K φ) n x|
      ≤ a / (a + n) * (B + B) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = 2 * a * B / (a + n) := by ring

 
theorem abs_sqrt_mul_integral_ofCellKernel_sub_le (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B)
    (n : ℕ) (x : Fin n → E) :
    |√n * (∫ y, φ y ∂((ofCellKernel ha hK).opinion n x) - empMean (cellMean K φ) n x)| ≤
      2 * a * B * (√n / (a + n)) := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_ofCellKernel_sub_le ha hK hφ hB n x)
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  ring

variable {P : Measure E} [IsProbabilityMeasure P]

 
theorem converges_integral_ofCellKernel (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B) :
    ConvergesInProbability P (fun n x => ∫ y, φ y ∂((ofCellKernel ha hK).opinion n x))
      (∫ y, cellMean K φ y ∂P) :=
  (converges_empMean (measurable_cellMean hφ) (abs_cellMean_le hB)).of_abs_sub_le
    (tendsto_const_div_add_nat _) (abs_integral_ofCellKernel_sub_le ha hK hφ hB)

 
theorem converges_variance_cellMean (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ConvergesInProbability P (fun n x => Var[cellMean K f; (ofCellKernel ha hK).opinion n x])
      Var[cellMean K f; P] := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have h1 := converges_integral_ofCellKernel (P := P) ha hK hm hmB
  have h2 := converges_integral_ofCellKernel (P := P) (B := B ^ 2) ha hK (hm.pow_const 2)
    fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmB x) 2
  rw [hK.cellMean_cellMean] at h1
  rw [hK.cellMean_sq_cellMean] at h2
  exact converges_variance_of_moments hm hmB h1 h2

 
theorem converges_integral_cellVariance (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ConvergesInProbability P
      (fun n x => ∫ y, cellVariance K f y ∂((ofCellKernel ha hK).opinion n x))
      (∫ y, cellVariance K f y ∂P) := by
  have h := converges_integral_ofCellKernel (P := P) ha hK (measurable_cellVariance (K := K) hf hB)
    (abs_cellVariance_le hf hB)
  rwa [hK.cellMean_cellVariance] at h

 
theorem converges_variance_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ConvergesInProbability P (fun n x => Var[f; (ofCellKernel ha hK).opinion n x])
      (Var[cellMean K f; P] + ∫ y, cellVariance K f y ∂P) :=
  ((converges_variance_cellMean ha hK hf hB).comp₂ (converges_integral_cellVariance ha hK hf hB)
    (φ := fun p => p.1 + p.2) (by fun_prop)).congr
    (fun n x => by simp only [← variance_opinion_sub ha hK hf hB, add_sub_cancel]) rfl

variable [StandardBorelSpace E] [Nonempty E]

 
theorem converges_futureLoss_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ConvergesInProbability P ((ofCellKernel ha hK).futureLoss f) (∫ y, cellVariance K f y ∂P) := by
  have h1 : ConvergesInProbability P (fun (n : ℕ) (_ : Fin n → E) => (n : ℝ) / (a + n + 1)) 1 := by
    rw [convergesInProbability_iff]
    exact tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_nat_div_add ha)
  exact (h1.comp₂ (converges_integral_cellVariance ha hK hf hB) (φ := fun p => p.1 * p.2)
    (by fun_prop)).congr (fun n x => (futureLoss_ofCellKernel ha hK hf hB n x).symm)
      (one_mul _)



theorem vanishes_centred_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw ((ofCellKernel ha hK).terminalLaw f) n x)
        (gaussianReal 0 Var[cellMean K f; P].toNNReal) := by
  have h := ((ofCellKernel ha hK).futureLoss_vanishes_iff ha (measurable_cellMean hf)
    (abs_cellMean_le hB) (converges_variance_cellMean (P := P) ha hK hf hB)).1
    (converges_of_abs_le tendsto_const_nhds fun n x => by
      rw [futureLoss_cellMean, abs_zero])
  simpa only [centredErrorLaw, terminalLaw_cellMean ha hK hf hB] using h

 
theorem vanishes_empirical_cellMean (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw ((ofCellKernel ha hK).terminalLaw f) (cellMean K f) n x)
        (gaussianReal 0 Var[cellMean K f; P].toNNReal) := by
  have hmk : ∀ n, IsMarkovKernel ((ofCellKernel ha hK).terminalLaw f n) :=
    (ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  refine vanishes_of_displacement (converges_of_abs_le
    (tendsto_const_mul_sqrt_div ha (2 * a * B)) fun n x => ?_)
    (vanishes_centred_ofCellKernel ha hK hf hB)
  rw [(ofCellKernel ha hK).integral_terminalLaw ha hf hB]
  exact abs_sqrt_mul_integral_ofCellKernel_sub_le ha hK hf hB n x

 
theorem converges_reportedWidth_ofCellKernel (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hV : 0 < Var[cellMean K f; P]) :
    ConvergesInProbability P
      (fun n x => reportedWidth ((ofCellKernel ha hK).terminalLaw f n x) Var[f; P] n)
      (Var[cellMean K f; P] / Var[f; P]) := by
  have hmk : ∀ n, IsMarkovKernel ((ofCellKernel ha hK).terminalLaw f n) :=
    (ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  have h1 := GaussianInterval.converges_reportedWidth hV
    (vanishes_empirical_cellMean (P := P) ha hK hf hB)
  refine (h1.comp₂ h1 (φ := fun p => Var[cellMean K f; P] / Var[f; P] * p.1)
    (by fun_prop)).congr (fun n x => ?_) (mul_one _)
  simp only [reportedWidth]
  field_simp

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem tendstoInDistribution_displacement_ofCellKernel (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[fun y => cellMean K f y - f y; P].toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
        √n * (∫ y, f y ∂((ofCellKernel ha hK).opinion n (samplePrefix n ω)) -
          empMean f n (samplePrefix n ω))) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have h1 := tendstoInDistribution_empMean (hm.sub hf)
    ((memLp_two_of_abs_le hm hmB).sub (memLp_two_of_abs_le hf hB)) hZ
  have h2 : ∫ y, (cellMean K f y - f y) ∂P = 0 := by
    rw [integral_sub (integrable_of_abs_le hm hmB) (integrable_of_abs_le hf hB), hmean, sub_self]
  have h3 := convergesInProbability_iff.1 (converges_of_abs_le (P := P)
    (tendsto_const_mul_sqrt_div ha (2 * a * B))
      (abs_sqrt_mul_integral_ofCellKernel_sub_le ha hK hf hB))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z h1 ?_ fun n => ?_
  · refine h3.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Pi.sub_apply]
    have h4 : empMean (fun y => cellMean K f y - f y) n (samplePrefix n ω) =
        empMean (cellMean K f) n (samplePrefix n ω) - empMean f n (samplePrefix n ω) := by
      simp only [empMean, Finset.sum_sub_distrib, mul_sub]
    rw [show ((cellMean K f - f : E → ℝ)) = fun y => cellMean K f y - f y from rfl, h4, h2]
    ring
  · exact ((((ofCellKernel ha hK).measurable_integral_opinion hf n).comp
      (measurable_samplePrefix n)).sub ((measurable_empMean hf n).comp
        (measurable_samplePrefix n))).const_mul _ |>.aemeasurable

end HarmonicRule

end CovarianceLoss.GaussianInterval
