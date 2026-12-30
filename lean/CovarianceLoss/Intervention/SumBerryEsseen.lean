import CovarianceLoss.GaussianInterval.PosteriorLaw
import CovarianceLoss.Intervention.KolmogorovBound











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval

section Sum

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b v : ℝ}



theorem kolmogorovBound_sum (hL : ∀ i, MemLp (X i) 2 μ) (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (h3 : ∀ i, Integrable (fun ω => |X i ω| ^ 3) μ) (hv : 0 < v) (hvar : ∑ i, Var[X i; μ] = v)
    (hb : ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ ≤ b * v) :
    KolmogorovBound (μ.map fun ω => ∑ i, X i ω) (fun x => stdCDF (x / √v)) (30 * b / √v) := by
  classical
  intro x
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hcube (i : ι) (ω : Ω) : |X i ω / √v| ^ 3 = |X i ω| ^ 3 / √v ^ 3 := by
    rw [abs_div, abs_of_pos hs, div_pow]
  have hsum : ∑ i, Var[fun ω => X i ω / √v; μ] = 1 := by
    simp only [div_eq_mul_inv, variance_mul_const, inv_pow, Real.sq_sqrt hv.le]
    rw [← Finset.sum_mul, hvar, mul_inv_cancel₀ hv.ne']
  have hBE := uniformBerryEsseen_thirdMoment (μ := μ) (X := fun i ω => X i ω / √v)
    (fun i => by simpa only [div_eq_mul_inv] using (hL i).mul_const _)
    (fun i => (hm i).div_const _)
    (hind.comp (fun _ t => t / √v) fun _ => measurable_id.div_const _)
    (fun i => by rw [integral_div, hmean, zero_div]) hsum
    (fun i => by simpa only [hcube] using (h3 i).div_const _) (x / √v)
  have hthird : thirdMomentSum (X := fun i ω => X i ω / √v) μ ≤ b / √v := by
    simp only [thirdMomentSum, hcube, integral_div]
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hs]
    calc (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) * √v ≤ b * v * √v := mul_le_mul_of_nonneg_right hb hs.le
      _ = b * √v ^ 3 := by rw [pow_succ, Real.sq_sqrt hv.le, mul_assoc]
  have hcdf : (μ.map fun ω => ∑ i, X i ω).real (Iic x) =
      cdf (μ.map fun ω => ∑ i, X i ω / √v) (x / √v) := by
    have h1 : Measurable fun ω => ∑ i, X i ω := Finset.measurable_fun_sum _ fun i _ => hm i
    have h2 : Measurable fun ω => ∑ i, X i ω / √v :=
      Finset.measurable_fun_sum _ fun i _ => (hm i).div_const _
    rw [cdf_eq_real, map_measureReal_apply h1 measurableSet_Iic,
      map_measureReal_apply h2 measurableSet_Iic]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iic, ← Finset.sum_div, div_le_div_iff_of_pos_right hs]
  rw [hcdf]
  refine hBE.trans ?_
  rw [thirdMomentBerryEsseenConstant, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hthird (by norm_num)

 
theorem kolmogorovBound_sum_of_bounded (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ b) (hv : 0 < v)
    (hvar : ∑ i, Var[X i; μ] = v) :
    KolmogorovBound (μ.map fun ω => ∑ i, X i ω) (fun x => stdCDF (x / √v)) (30 * b / √v) := by
  have hL (i : ι) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hm i).aestronglyMeasurable b (ae_of_all _ (hb i))
  have h3 (i : ι) : Integrable (fun ω => |X i ω| ^ 3) μ :=
    Integrable.of_bound ((hm i).norm.pow_const 3).aestronglyMeasurable (b ^ 3)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb i ω) 3)
  refine kolmogorovBound_sum hL hm hind hmean h3 hv hvar ?_
  rw [← hvar, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [variance_of_integral_eq_zero (hm i).aemeasurable (hmean i), ← integral_const_mul]
  refine integral_mono (h3 i) ((hL i).integrable_sq.const_mul _) fun ω => ?_
  change |X i ω| ^ 3 ≤ b * X i ω ^ 2
  rw [← sq_abs (X i ω), pow_succ']
  exact mul_le_mul_of_nonneg_right (hb i ω) (sq_nonneg _)

end Sum

section Sampling

variable {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ}

theorem integral_eval_pi {g : E → ℝ} (hg : Measurable g) {n : ℕ} (i : Fin n) :
    ∫ x, g (x i) ∂(Measure.pi fun _ : Fin n => P) = ∫ y, g y ∂P :=
  integral_comp_eval (μ := fun _ : Fin n => P) (i := i) (f := g) hg.aestronglyMeasurable

theorem variance_eval_pi {g : E → ℝ} (hg : Measurable g) {n : ℕ} (i : Fin n) :
    Var[fun x => g (x i); Measure.pi fun _ : Fin n => P] = Var[g; P] :=
  (measurePreserving_eval (fun _ : Fin n => P) i).variance_fun_comp hg.aemeasurable

omit [MeasurableSpace E] in
theorem sqrt_mul_empMean_sub {n : ℕ} (hn : 0 < n) (x : Fin n → E) (c : ℝ) :
    √n * (empMean f n x - c) = ∑ i, (f (x i) - c) / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, empMean, eq_div_iff hs.ne', mul_right_comm,
    Real.mul_self_sqrt hn'.le, mul_sub, mul_inv_cancel_left₀ hn'.ne']

 
theorem kolmogorovBound_empMean_pi (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hσ : 0 < Var[f; P])
    {n : ℕ} (hn : 0 < n) :
    KolmogorovBound ((Measure.pi fun _ : Fin n => P).map fun x =>
        √n * (empMean f n x - ∫ y, f y ∂P))
      (fun x => stdCDF (x / √Var[f; P])) (60 * B / (√n * √Var[f; P])) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  simp only [sqrt_mul_empMean_sub hn]
  set c : ℝ := ∫ y, f y ∂P with hc
  have hcB : |c| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := B) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have hfL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hg : Measurable fun y => (f y - c) / √n := (hf.sub_const c).div_const _
  have hind := iIndepFun_pi (μ := fun _ : Fin n => P)
    (X := fun _ : Fin n => fun y : E => (f y - c) / √n) fun _ => hg.aemeasurable
  have hmean (i : Fin n) :
      ∫ x, (f (x i) - c) / √n ∂(Measure.pi fun _ : Fin n => P) = 0 := by
    rw [integral_eval_pi P hg i, integral_div,
      integral_sub (hfL.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  have hbound (i : Fin n) (x : Fin n → E) : |(f (x i) - c) / √n| ≤ 2 * B / √n := by
    rw [abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hs.le
    linarith [hB (x i)]
  have hvar : ∑ i : Fin n, Var[fun x => (f (x i) - c) / √n; Measure.pi fun _ : Fin n => P] =
      Var[f; P] := by
    have h1 : Var[fun y => (f y - c) / √n; P] = Var[f; P] / n := by
      simp only [div_eq_mul_inv, variance_mul_const, inv_pow, Real.sq_sqrt hn'.le]
      rw [variance_sub_const hf.aestronglyMeasurable]
    rw [Finset.sum_congr rfl fun i _ => (variance_eval_pi P hg i).trans h1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
  refine (kolmogorovBound_sum_of_bounded (fun i => hg.comp (measurable_pi_apply i)) hind hmean
    hbound hσ hvar).mono (le_of_eq ?_)
  rw [mul_div_assoc', div_div]
  ring



theorem kolmogorovBound_empMean (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hσ : 0 < Var[f; P])
    {n : ℕ} (hn : 0 < n) :
    KolmogorovBound ((Measure.infinitePi fun _ : ℕ => P).map fun ω =>
        √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P))
      (fun x => stdCDF (x / √Var[f; P])) (60 * B / (√n * √Var[f; P])) := by
  have hm : Measurable fun x : Fin n → E => √n * (empMean f n x - ∫ y, f y ∂P) :=
    ((measurable_empMean hf n).sub_const _).const_mul _
  have h := kolmogorovBound_empMean_pi P hf hB hσ hn
  rw [← map_samplePrefix P n, Measure.map_map hm (measurable_samplePrefix n)] at h
  exact h

end Sampling

end CovarianceLoss.Intervention
