import CovarianceLoss.Intervention.GammaBlocks




















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ}
  {κ : ℝ}

 
theorem kolmogorovBound_iid {Z : Ω → ℝ} {b : ℝ} (hZ : Measurable Z) (hL : MemLp Z 2 μ)
    (h0 : ∫ ω, Z ω ∂μ = 0) (hv : 0 < Var[Z; μ]) (h3i : Integrable (fun ω => |Z ω| ^ 3) μ)
    (h3 : ∫ ω, |Z ω| ^ 3 ∂μ ≤ b * Var[Z; μ]) {n : ℕ} (hn : 0 < n) :
    KolmogorovBound ((Measure.pi fun _ : Fin n => μ).map fun x => ∑ i, Z (x i))
      (fun t => stdCDF (t / √(n * Var[Z; μ]))) (30 * b / √(n * Var[Z; μ])) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpres (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  have h1 (i : Fin n) : ∫ x : Fin n → Ω, Z (x i) ∂(Measure.pi fun _ : Fin n => μ) = 0 :=
    (integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hZ.aestronglyMeasurable).trans h0
  have h2 (i : Fin n) : Var[fun x : Fin n → Ω => Z (x i); Measure.pi fun _ : Fin n => μ] =
      Var[Z; μ] := (hpres i).variance_fun_comp hZ.aemeasurable
  have h4 (i : Fin n) : ∫ x : Fin n → Ω, |Z (x i)| ^ 3 ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ ω, |Z ω| ^ 3 ∂μ :=
    integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) (f := fun ω => |Z ω| ^ 3)
      h3i.aestronglyMeasurable
  have h5 : iIndepFun (fun (i : Fin n) (x : Fin n → Ω) => Z (x i)) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (X := fun _ => Z) fun _ => hZ.aemeasurable
  have h6 : ∑ i : Fin n, Var[fun x : Fin n → Ω => Z (x i); Measure.pi fun _ : Fin n => μ] =
      n * Var[Z; μ] := by
    simp only [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h7 : ∑ i : Fin n, ∫ x : Fin n → Ω, |Z (x i)| ^ 3 ∂(Measure.pi fun _ : Fin n => μ) ≤
      b * (n * Var[Z; μ]) := by
    simp only [h4]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ) * ∫ ω, |Z ω| ^ 3 ∂μ ≤ n * (b * Var[Z; μ]) :=
          mul_le_mul_of_nonneg_left h3 hn'.le
      _ = b * (n * Var[Z; μ]) := by ring
  have h8 (i : Fin n) : MemLp (fun x : Fin n → Ω => Z (x i)) 2 (Measure.pi fun _ : Fin n => μ) :=
    hL.comp_measurePreserving (hpres i)
  have h9 (i : Fin n) : Integrable (fun x : Fin n → Ω => |Z (x i)| ^ 3)
      (Measure.pi fun _ : Fin n => μ) :=
    integrable_comp_eval (μ := fun _ : Fin n => μ) (i := i) (f := fun ω => |Z ω| ^ 3) h3i
  exact kolmogorovBound_sum (μ := Measure.pi fun _ : Fin n => μ)
    (X := fun i (x : Fin n → Ω) => Z (x i)) h8 (fun i => hZ.comp (measurable_pi_apply i)) h5 h1 h9
    (mul_pos hn' hv) h6 h7




theorem kolmogorovBound_row (hW : Measurable W) (hL : MemLp W 4 μ) (hv : 0 < Var[W; μ])
    (hκ : ∫ ω, (W ω - ∫ ω', W ω' ∂μ) ^ 4 ∂μ ≤ κ * Var[W; μ] ^ 2) {n : ℕ} (hn : 0 < n) :
    KolmogorovBound ((Measure.pi fun _ : Fin n => μ).map fun x =>
        ∑ i, (W (x i) - ∫ ω, W ω ∂μ))
      (fun t => stdCDF (t / √(n * Var[W; μ]))) (30 * √κ / √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hW1 : Integrable W μ := hL.integrable (by norm_num)
  have hσ0 : 0 < √Var[W; μ] := Real.sqrt_pos.2 hv
  have hκ0 : 0 ≤ κ := by
    have h1 : 0 ≤ κ * Var[W; μ] ^ 2 :=
      (integral_nonneg fun ω => by positivity).trans hκ
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  obtain ⟨h3i, h3⟩ := integral_abs_sub_mean_pow_three_le hL
  have hvar : Var[fun ω => W ω - ∫ ω', W ω' ∂μ; μ] = Var[W; μ] :=
    variance_sub_const hW.aestronglyMeasurable _
  have h0 : ∫ ω, (W ω - ∫ ω', W ω' ∂μ) ∂μ = 0 := by
    rw [integral_sub hW1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have h4 : √(∫ ω, (W ω - ∫ ω', W ω' ∂μ) ^ 4 ∂μ) ≤ √κ * Var[W; μ] := by
    have h8 := Real.sqrt_le_sqrt hκ
    rwa [Real.sqrt_mul hκ0, Real.sqrt_sq hv.le] at h8
  have h5 : ∫ ω, |W ω - ∫ ω', W ω' ∂μ| ^ 3 ∂μ ≤ √κ * √Var[W; μ] * Var[W; μ] := by
    have h8 := mul_le_mul_of_nonneg_left h4 hσ0.le
    have h9 : √Var[W; μ] * (√κ * Var[W; μ]) = √κ * √Var[W; μ] * Var[W; μ] := by ring
    exact h3.trans (h8.trans h9.le)
  have hL2 : MemLp (fun ω => W ω - ∫ ω', W ω' ∂μ) 2 μ :=
    (hL.mono_exponent (by norm_num)).sub (memLp_const _)
  have h6 := kolmogorovBound_iid (hW.sub_const _) hL2 h0 (by rwa [hvar]) h3i (by rwa [hvar]) hn
  rw [hvar] at h6
  have h7 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h8 : 30 * (√κ * √Var[W; μ]) / √(n * Var[W; μ]) = 30 * √κ / √n := by
    rw [Real.sqrt_mul hn'.le]
    field_simp
  exact h6.mono h8.le

end Row

section Arguments



theorem abs_stdCDF_sub_le_mul {x y C : ℝ} (h : ∀ ξ ∈ uIcc x y, stdPDF ξ ≤ C) :
    |stdCDF y - stdCDF x| ≤ C * |y - x| :=
  (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := stdPDF)
    (fun ξ _ => (hasDerivAt_stdCDF ξ).hasDerivWithinAt)
    (fun ξ hξ => by
      rw [Real.norm_eq_abs, abs_of_pos (stdPDF_pos ξ)]
      exact h ξ hξ) left_mem_uIcc right_mem_uIcc

theorem stdPDF_le_of_sq_le {ξ z : ℝ} (h : z ^ 2 ≤ 2 * ξ ^ 2) :
    stdPDF ξ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 4) := by
  rw [stdPDF_eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

 
theorem abs_mul_one_add_sq_mul_exp_le (z : ℝ) :
    |z| * (1 + z ^ 2) * Real.exp (-z ^ 2 / 4) ≤ 8 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ z ^ 2 / 4)
  have h2 : Real.exp (-z ^ 2 / 4) * Real.exp (z ^ 2 / 4) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have h3 : |z| * (1 + z ^ 2) ≤ 8 * Real.exp (z ^ 2 / 4) := by
    have h4 : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith [sq_nonneg (|z| ^ 2 / 2 - |z|), sq_nonneg (|z| - 1), abs_nonneg z]
  calc |z| * (1 + z ^ 2) * Real.exp (-z ^ 2 / 4)
      ≤ 8 * Real.exp (z ^ 2 / 4) * Real.exp (-z ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 8 := by
        rw [mul_assoc, mul_comm (Real.exp (z ^ 2 / 4)), h2, mul_one]



noncomputable def blockArg (a : ℝ) (n : ℕ) (z : ℝ) : ℝ := √((a + n) / n) * z / √(1 + z ^ 2 / n)

theorem blockArg_neg (a : ℝ) (n : ℕ) (z : ℝ) : blockArg a n (-z) = -blockArg a n z := by
  rw [blockArg, blockArg, neg_sq, mul_neg, neg_div]

variable {a : ℝ} {n : ℕ}

 
theorem abs_blockArg_sub_le (ha : 0 ≤ a) (hn : 0 < n) (z : ℝ) :
    |blockArg a n z - z| ≤ max a 1 * (|z| * (1 + z ^ 2)) / (2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ z ^ 2 / n := by positivity
  have hR : 1 ≤ √(1 + z ^ 2 / n) := Real.one_le_sqrt.2 (le_add_of_nonneg_right ht)
  have hR0 : 0 < √(1 + z ^ 2 / n) := one_pos.trans_le hR
  have hS : 1 ≤ √((a + n) / n) := Real.one_le_sqrt.2 ((one_le_div hn').2 (by linarith))
  have hS' : √((a + n) / n) ≤ 1 + a / n / 2 := by
    have h1 : (a + n) / n = 1 + a / n := by
      rw [add_div, div_self hn'.ne', add_comm]
    rw [h1]
    exact Real.sqrt_one_add_le (by linarith [div_nonneg ha hn'.le])
  have hR' : √(1 + z ^ 2 / n) ≤ 1 + z ^ 2 / n / 2 := Real.sqrt_one_add_le (by linarith)
  have hupper : √((a + n) / n) / √(1 + z ^ 2 / n) - 1 ≤ a / n / 2 := by
    have h1 : √((a + n) / n) / √(1 + z ^ 2 / n) ≤ √((a + n) / n) := div_le_self (by linarith) hR
    linarith
  have hlower : -(z ^ 2 / n / 2) ≤ √((a + n) / n) / √(1 + z ^ 2 / n) - 1 := by
    have h1 : 1 - z ^ 2 / n / 2 ≤ √((a + n) / n) / √(1 + z ^ 2 / n) := by
      rw [le_div_iff₀ hR0]
      rcases le_total (1 - z ^ 2 / n / 2) 0 with h2 | h2
      · exact (mul_nonpos_of_nonpos_of_nonneg h2 hR0.le).trans (by linarith)
      · refine (mul_le_mul_of_nonneg_left hR' h2).trans (le_trans ?_ hS)
        nlinarith [sq_nonneg (z ^ 2 / n / 2)]
    linarith
  have hm1 : a ≤ max a 1 := le_max_left _ _
  have hm2 : 1 ≤ max a 1 := le_max_right _ _
  have hratio : |√((a + n) / n) / √(1 + z ^ 2 / n) - 1| ≤ max a 1 * (1 + z ^ 2) / (2 * n) := by
    have h1 : max a 1 * (1 + z ^ 2) / (2 * n) = max a 1 / n / 2 + max a 1 * (z ^ 2 / n) / 2 := by
      field_simp
    have h2 : a / n ≤ max a 1 / n := div_le_div_of_nonneg_right hm1 hn'.le
    have h3 : z ^ 2 / n ≤ max a 1 * (z ^ 2 / n) := le_mul_of_one_le_left ht hm2
    have h4 : 0 ≤ max a 1 / n := by positivity
    rw [h1, abs_le]
    constructor <;> linarith
  have h5 : blockArg a n z - z = (√((a + n) / n) / √(1 + z ^ 2 / n) - 1) * z := by
    rw [blockArg]
    ring
  rw [h5, abs_mul]
  refine (mul_le_mul_of_nonneg_right hratio (abs_nonneg z)).trans (le_of_eq ?_)
  ring

theorem sq_blockArg (ha : 0 ≤ a) (hn : 0 < n) (z : ℝ) :
    blockArg a n z ^ 2 = (a + n) / n * (z ^ 2 / (1 + z ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [blockArg, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    mul_div_assoc]

theorem le_sq_blockArg (ha : 0 ≤ a) (hn : 0 < n) (z : ℝ) :
    z ^ 2 / (1 + z ^ 2 / n) ≤ blockArg a n z ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sq_blockArg ha hn]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div hn').2 (by linarith))

theorem blockArg_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ blockArg a n z := by
  rw [blockArg]
  positivity

theorem sq_le_two_mul_sq_of_mem_uIcc (ha : 0 ≤ a) (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z)
    (hzn : z ^ 2 ≤ n) {ξ : ℝ} (hξ : ξ ∈ uIcc z (blockArg a n z)) : z ^ 2 ≤ 2 * ξ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : z ^ 2 ≤ 2 * blockArg a n z ^ 2 := by
    have h2 : z ^ 2 / 2 ≤ z ^ 2 / (1 + z ^ 2 / n) := by
      refine div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) ?_
      have h3 : z ^ 2 / n ≤ 1 := (div_le_one hn').2 hzn
      linarith
    linarith [le_sq_blockArg ha hn z]
  have hA := blockArg_nonneg (a := a) (n := n) hz
  rcases le_total z (blockArg a n z) with h | h
  · rw [uIcc_of_le h] at hξ
    nlinarith [hξ.1]
  · rw [uIcc_of_ge h] at hξ
    have h4 : blockArg a n z ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hA hξ.1 2
    linarith

 
theorem stdPDF_le_of_mem_uIcc (ha : 0 ≤ a) (hn : 0 < n) {z : ℝ} (hzn : z ^ 2 ≤ n) {ξ : ℝ}
    (hξ : ξ ∈ uIcc z (blockArg a n z)) :
    stdPDF ξ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 4) := by
  refine stdPDF_le_of_sq_le ?_
  rcases le_total 0 z with hz | hz
  · exact sq_le_two_mul_sq_of_mem_uIcc ha hn hz hzn hξ
  · have h1 : -ξ ∈ uIcc (-z) (blockArg a n (-z)) := by
      rw [blockArg_neg, ← image_neg_uIcc]
      exact mem_image_of_mem _ hξ
    have h2 := sq_le_two_mul_sq_of_mem_uIcc ha hn (neg_nonneg.2 hz) (by rwa [neg_sq]) h1
    rwa [neg_sq, neg_sq] at h2



theorem sqrt_le_abs_blockArg (ha : 0 ≤ a) (hn : 0 < n) {M z : ℝ} (hM : 1 ≤ M)
    (hz : n / M ≤ z ^ 2) :
    √(n / (2 * M)) ≤ |z| ∧ √(n / (2 * M)) ≤ |blockArg a n z| ∧ 0 ≤ blockArg a n z * z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 < M := one_pos.trans_le hM
  have key {x y : ℝ} (h : x ≤ y ^ 2) : √x ≤ |y| :=
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq_eq_abs y)
  have h1 : n / (2 * M) ≤ n / M := div_le_div_of_nonneg_left hn'.le hM0 (by linarith)
  refine ⟨key (h1.trans hz), key (le_trans ?_ (le_sq_blockArg ha hn z)), ?_⟩
  · have h2 : n / (2 * M) = n / M / 2 := by
      field_simp
    have h3 : n / (2 * M) * (1 + z ^ 2 / n) = n / M / 2 + z ^ 2 / M / 2 := by
      field_simp
    have h4 : z ^ 2 / M ≤ z ^ 2 := div_le_self (sq_nonneg z) hM
    rw [le_div_iff₀ (by positivity), h3]
    linarith
  · have h2 : blockArg a n z * z = √((a + n) / n) * z ^ 2 / √(1 + z ^ 2 / n) := by
      rw [blockArg]
      ring
    rw [h2]
    positivity



theorem abs_stdCDF_blockArg_sub_le (ha : 0 ≤ a) (hn : 0 < n) (z : ℝ) :
    |stdCDF (blockArg a n z) - stdCDF z| ≤ 2 * max a 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : 1 ≤ max a 1 := le_max_right _ _
  have key {z : ℝ} (hz : 0 ≤ z) :
      |stdCDF (blockArg a n z) - stdCDF z| ≤ 2 * max a 1 / n := by
    rcases le_total (z ^ 2) n with hzn | hzn
    · refine (abs_stdCDF_sub_le_mul fun ξ hξ => stdPDF_le_of_mem_uIcc ha hn hzn hξ).trans ?_
      have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num), one_div, inv_inv]
        refine Real.le_sqrt_of_sq_le ?_
        linarith [Real.pi_gt_three]
      have h2 := abs_mul_one_add_sq_mul_exp_le z
      have h3 : 0 ≤ |z| * (1 + z ^ 2) * Real.exp (-z ^ 2 / 4) := by positivity
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 4) * |blockArg a n z - z|
          ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 4) *
              (max a 1 * (|z| * (1 + z ^ 2)) / (2 * n)) :=
            mul_le_mul_of_nonneg_left (abs_blockArg_sub_le ha hn z) (by positivity)
        _ = (√(2 * Real.pi))⁻¹ * (|z| * (1 + z ^ 2) * Real.exp (-z ^ 2 / 4)) *
              (max a 1 / (2 * n)) := by ring
        _ ≤ 1 / 2 * 8 * (max a 1 / (2 * n)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (by norm_num)) (by positivity)
        _ = 2 * max a 1 / n := by
            field_simp
            norm_num
    · obtain ⟨h1, h2, -⟩ := sqrt_le_abs_blockArg ha hn le_rfl (z := z) (by rwa [div_one])
      rw [abs_of_nonneg hz] at h1
      rw [abs_of_nonneg (blockArg_nonneg hz)] at h2
      have h3 : 0 < √((n : ℝ) / (2 * 1)) := Real.sqrt_pos.2 (by positivity)
      refine (abs_stdCDF_sub_le_of_le h3 h2 h1).trans ?_
      rw [Real.sq_sqrt (by positivity), one_div_div, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) hn'.le
  rcases le_total 0 z with hz | hz
  · exact key hz
  · have h := key (neg_nonneg.2 hz)
    rw [blockArg_neg, stdCDF_neg, stdCDF_neg, abs_sub_comm] at h
    convert h using 2
    ring

end Arguments

section Dirichlet

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {f : E → ℝ}
  {B : ℝ}

 
theorem moments_shifted (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (d : ℝ) :
    ∫ y, (f y - (∫ z, f z ∂q + d)) ∂q = -d ∧
      ∫ y, (f y - (∫ z, f z ∂q + d)) ^ 2 ∂q = Var[f; q] + d ^ 2 ∧
      ∫ y, (f y - (∫ z, f z ∂q + d)) ^ 4 ∂q ≤ (2 * B + |d|) ^ 2 * (Var[f; q] + d ^ 2) := by
  have hL : MemLp f 2 q := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hfi := hL.integrable one_le_two
  have hm : |∫ z, f z ∂q| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := f) (C := B) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  set p := ∫ z, f z ∂q with hp
  have h0 : ∫ y, (f y - p) ∂q = 0 := by
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hc : Integrable (fun y => f y - p) q := hfi.sub (integrable_const _)
  have hc2 : Integrable (fun y => (f y - p) ^ 2) q := (hL.sub (memLp_const p)).integrable_sq
  have hsq : ∫ y, (f y - (p + d)) ^ 2 ∂q = Var[f; q] + d ^ 2 := by
    have h1 (y : E) : (f y - (p + d)) ^ 2 = (f y - p) ^ 2 + (-(2 * d) * (f y - p) + d ^ 2) := by
      ring
    have h2 : Integrable (fun y => -(2 * d) * (f y - p) + d ^ 2) q :=
      (hc.const_mul _).add (integrable_const _)
    simp only [h1]
    rw [integral_add hc2 h2, integral_add (hc.const_mul _) (integrable_const _),
      integral_const_mul, h0, integral_const, probReal_univ, one_smul, mul_zero, zero_add,
      variance_eq_integral hf.aemeasurable]
  have hbd (y : E) : |f y - (p + d)| ≤ 2 * B + |d| := by
    refine (abs_sub _ _).trans ?_
    linarith [hB y, abs_add_le p d]
  refine ⟨?_, hsq, ?_⟩
  · have h1 (y : E) : f y - (p + d) = (f y - p) - d := by ring
    simp only [h1]
    rw [integral_sub hc (integrable_const _), h0, integral_const, probReal_univ, one_smul, zero_sub]
  · rw [← hsq, ← integral_const_mul]
    have h2 (y : E) : (f y - (p + d)) ^ 2 ≤ (2 * B + |d|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd y) 2
    have hi : Integrable (fun y => (f y - (p + d)) ^ 2) q :=
      (hL.sub (memLp_const (p + d))).integrable_sq
    refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) (hi.const_mul _)
      (ae_of_all _ fun y => ?_)
    change (f y - (p + d)) ^ 4 ≤ (2 * B + |d|) ^ 2 * (f y - (p + d)) ^ 2
    calc (f y - (p + d)) ^ 4 = (f y - (p + d)) ^ 2 * (f y - (p + d)) ^ 2 := by ring
      _ ≤ (2 * B + |d|) ^ 2 * (f y - (p + d)) ^ 2 :=
          mul_le_mul_of_nonneg_right (h2 y) (sq_nonneg _)




theorem integral_pow_four_gammaIntegral_le {r : ℝ} (hr : 0 < r) (hr1 : 1 ≤ r) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hv : 0 < Var[f; q]) (d : ℝ) :
    ∫ p, (gammaIntegral (fun y => f y - (∫ z, f z ∂q + d)) p - ∫ p', gammaIntegral
        (fun y => f y - (∫ z, f z ∂q + d)) p' ∂(gammaRandomLaw r hr q)) ^ 4
          ∂(gammaRandomLaw r hr q) ≤
      (15 + 48 * B ^ 2 / Var[f; q]) *
        Var[gammaIntegral (fun y => f y - (∫ z, f z ∂q + d)); gammaRandomLaw r hr q] ^ 2 := by
  obtain ⟨-, h2, h4⟩ := moments_shifted (q := q) hf hB d
  have hm : |∫ z, f z ∂q| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := f) (C := B) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have hbd (y : E) : |f y - (∫ z, f z ∂q + d)| ≤ 2 * B + |d| := by
    refine (abs_sub _ _).trans ?_
    linarith [hB y, abs_add_le (∫ z, f z ∂q) d]
  obtain ⟨-, hvar, hκ⟩ := moments_gammaIntegral hr q (hf.sub_const (∫ z, f z ∂q + d)) hbd
  rw [integral_sub_mean_pow_four, hκ, hvar, h2]
  set v := Var[f; q] with hvdef
  have hvd : 0 < v + d ^ 2 := by positivity
  have h5 : (2 * B + |d|) ^ 2 ≤ (8 * B ^ 2 / v + 2) * (v + d ^ 2) := by
    have h6 : 8 * B ^ 2 ≤ 8 * B ^ 2 / v * (v + d ^ 2) := by
      rw [mul_add, div_mul_cancel₀ _ hv.ne']
      exact le_add_of_nonneg_right (by positivity)
    have h7 : |d| ^ 2 = d ^ 2 := sq_abs d
    nlinarith [sq_nonneg (2 * B - |d|)]
  have h6 : 6 * r * ∫ y, (f y - (∫ z, f z ∂q + d)) ^ 4 ∂q ≤
      6 * r ^ 2 * ((8 * B ^ 2 / v + 2) * (v + d ^ 2) ^ 2) := by
    have h7 : (2 * B + |d|) ^ 2 * (v + d ^ 2) ≤ (8 * B ^ 2 / v + 2) * (v + d ^ 2) ^ 2 := by
      rw [sq (v + d ^ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h5 hvd.le
    have h8 : r ≤ r ^ 2 := by nlinarith
    exact mul_le_mul (by linarith) (h4.trans h7) (integral_nonneg fun y => by positivity)
      (by positivity)
  refine (add_le_add h6 le_rfl).trans (le_of_eq ?_)
  ring




theorem abs_real_stickLaw_sub_le [StandardBorelSpace E] [Nonempty E] {s : ℝ} (hs : 0 < s) {n : ℕ}
    (hn : 0 < n) (hns : (n : ℝ) ≤ s) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hv : 0 < Var[f; q]) (d : ℝ) :
    |(stickLaw s hs q).real {p | ∫ y, f y ∂(p : Measure E) ≤ ∫ y, f y ∂q + d} -
        stdCDF (√s * d / √(Var[f; q] + d ^ 2))| ≤ 30 * √(15 + 48 * B ^ 2 / Var[f; q]) / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := div_natCast_pos hs hn
  have hr1 : 1 ≤ s / n := (one_le_div hn').2 hns
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := isProbabilityMeasure_gammaRandomLaw hr q
  have hvd : 0 < Var[f; q] + d ^ 2 := by positivity
  have hm : |∫ z, f z ∂q| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := f) (C := B) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have hbd (y : E) : |f y - (∫ z, f z ∂q + d)| ≤ 2 * B + |d| := by
    refine (abs_sub _ _).trans ?_
    linarith [hB y, abs_add_le (∫ z, f z ∂q) d]
  have hhm : Measurable fun y => f y - (∫ z, f z ∂q + d) := hf.sub_const _
  obtain ⟨h1, h2, -⟩ := moments_shifted (q := q) hf hB d
  obtain ⟨hmean, hvar, -⟩ := moments_gammaIntegral hr q hhm hbd
  have hκ := integral_pow_four_gammaIntegral_le hr hr1 hf hB hv d
  rw [h1] at hmean
  rw [h2] at hvar
  have hWm := measurable_gammaIntegral hhm
  have hWL := memLp_four_gammaIntegral hr q hhm hbd
  set W := gammaIntegral (fun y => f y - (∫ z, f z ∂q + d)) with hW
  have hrow := kolmogorovBound_row hWm hWL (by rw [hvar]; positivity) hκ hn (s * d)
  have hS : Measurable fun x : Fin n → ℝ × ProbabilityMeasure E =>
      ∑ i, (W (x i) - ∫ p, W p ∂(gammaRandomLaw (s / n) hr q)) :=
    Finset.measurable_fun_sum _ fun i _ => (hWm.comp (measurable_pi_apply i)).sub_const _
  have hset : MeasurableSet {p : ProbabilityMeasure E |
      ∫ y, f y ∂(p : Measure E) ≤ ∫ y, f y ∂q + d} :=
    measurableSet_le (measurable_integral_probabilityMeasure hf) measurable_const
  have hlaw : (stickLaw s hs q).real {p | ∫ y, f y ∂(p : Measure E) ≤ ∫ y, f y ∂q + d} =
      ((Measure.pi fun _ : Fin n => gammaRandomLaw (s / n) hr q).map fun x =>
        ∑ i, (W (x i) - ∫ p, W p ∂(gammaRandomLaw (s / n) hr q))).real (Iic (s * d)) := by
    have hN : Measurable fun x : Fin n → ℝ × ProbabilityMeasure E =>
        normalizedMeasure (blockSum x) := measurable_normalizedMeasure.comp measurable_blockSum
    rw [← map_normalizedMeasure_blockLaw hs q hn, map_measureReal_apply hN hset,
      map_measureReal_apply hS measurableSet_Iic]
    refine measureReal_congr ?_
    filter_upwards [ae_pos_blockLaw hs q hn] with x hx
    change ∫ y, f y ∂(normalizedMeasure (blockSum x) : Measure E) ≤ ∫ y, f y ∂q + d ↔
      ∑ i, (W (x i) - ∫ p, W p ∂(gammaRandomLaw (s / n) hr q)) ≤ s * d
    have h3 : ∑ i, (W (x i) - ∫ p, W p ∂(gammaRandomLaw (s / n) hr q)) = ∑ i, W (x i) + s * d := by
      rw [Finset.sum_sub_distrib, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    rw [integral_normalized_blockSum_le_iff hx hf hB, h3]
    constructor <;> intro h4 <;> linarith
  have harg : s * d / √(n * Var[W; gammaRandomLaw (s / n) hr q]) =
      √s * d / √(Var[f; q] + d ^ 2) := by
    have h3 : n * (s / n * (Var[f; q] + d ^ 2)) = s * (Var[f; q] + d ^ 2) := by
      field_simp
    have h4 : 0 < √s := Real.sqrt_pos.2 hs
    have h5 : 0 < √(Var[f; q] + d ^ 2) := Real.sqrt_pos.2 hvd
    rw [hvar, h3, Real.sqrt_mul hs.le, div_eq_div_iff (by positivity) h5.ne']
    calc s * d * √(Var[f; q] + d ^ 2) = √s * √s * d * √(Var[f; q] + d ^ 2) := by
          rw [Real.mul_self_sqrt hs.le]
      _ = √s * d * (√s * √(Var[f; q] + d ^ 2)) := by ring
  rw [hlaw, ← harg]
  exact hrow




theorem kolmogorovBound_stickLaw_blocks [StandardBorelSpace E] [Nonempty E] {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) (q : Measure E) [IsProbabilityMeasure q] (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hv : 0 < Var[f; q]) :
    KolmogorovBound ((stickLaw (a + n) (by positivity) q).map fun p : ProbabilityMeasure E =>
        √n * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q))
      (fun x => stdCDF (x / √Var[f; q]))
      ((30 * √(15 + 48 * B ^ 2 / Var[f; q]) + 2 * max a 1) / √n) := by
  intro x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have han : 0 < a + n := by positivity
  have hσ : 0 < √Var[f; q] := Real.sqrt_pos.2 hv
  have h1 := abs_real_stickLaw_sub_le han hn (by linarith) hf hB hv (x / √n)
  have h2 := abs_stdCDF_blockArg_sub_le ha.le hn (x / √Var[f; q])
  have hev : ((stickLaw (a + n) han q).map fun p : ProbabilityMeasure E =>
      √n * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q)).real (Iic x) =
      (stickLaw (a + n) han q).real
        {p | ∫ y, f y ∂(p : Measure E) ≤ ∫ y, f y ∂q + x / √n} := by
    rw [map_measureReal_apply (((measurable_integral_probabilityMeasure hf).sub_const _).const_mul
      _) measurableSet_Iic]
    congr 1
    ext p
    rw [mem_preimage, mem_Iic, mem_ofPred_eq, ← le_div_iff₀' hs, sub_le_iff_le_add']
  have harg : blockArg a n (x / √Var[f; q]) =
      √(a + n) * (x / √n) / √(Var[f; q] + (x / √n) ^ 2) := by
    have h3 : 1 + (x / √Var[f; q]) ^ 2 / n = (Var[f; q] + (x / √n) ^ 2) / Var[f; q] := by
      rw [div_pow, div_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hn'.le]
      field_simp
    have h4 : 0 < √(Var[f; q] + (x / √n) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [blockArg, h3, Real.sqrt_div han.le, Real.sqrt_div (by positivity)]
    field_simp
  rw [harg] at h2
  rw [hev]
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  have h5 : 2 * max a 1 / n ≤ 2 * max a 1 / √n := by
    refine div_le_div_of_nonneg_left (by positivity) hs ?_
    rw [Real.sqrt_le_left hn'.le]
    have h6 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [add_div]
  linarith

 
theorem kolmogorovBound_stickLaw_blocks_of_le [StandardBorelSpace E] [Nonempty E] {a : ℝ}
    (ha : 0 < a) {n : ℕ} (hn : 0 < n) (q : Measure E) [IsProbabilityMeasure q] (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {v : ℝ} (hv : 0 < v) (hq : v / 2 ≤ Var[f; q]) :
    KolmogorovBound ((stickLaw (a + n) (by positivity) q).map fun p : ProbabilityMeasure E =>
        √n * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q))
      (fun x => stdCDF (x / √Var[f; q]))
      ((30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1) / √n) := by
  refine (kolmogorovBound_stickLaw_blocks ha hn q hf hB (by linarith)).mono ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : 48 * B ^ 2 / Var[f; q] ≤ 96 * B ^ 2 / v := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hq).trans (le_of_eq ?_)
    rw [div_div_eq_mul_div]
    ring
  have h2 := Real.sqrt_le_sqrt (add_le_add (le_refl (15 : ℝ)) h1)
  linarith

end Dirichlet

end CovarianceLoss.Intervention
