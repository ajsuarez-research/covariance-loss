import CovarianceLoss.GaussianInterval.LocalTilt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

 
theorem abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2)| ≤ 2 * |y| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 2
  have he : (∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -y) =
      Real.log (1 + y) - (y - y ^ 2 / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, sub_neg_eq_add]
    push_cast
    ring
  rw [he, abs_neg] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ |y| ^ 3 := by positivity
  change |y| ^ 3 ≤ 2 * |y| ^ 3 * (1 - |y|)
  nlinarith [mul_nonneg h3 (show 0 ≤ 1 - 2 * |y| by linarith)]

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {g : E → ℝ} {B : ℝ}



theorem IsBoundedScore.abs_log_likelihood_sub_le (hg : IsBoundedScore P g B) {n : ℕ}
    (hpos : 0 < n) {h : ℝ} (hn : 4 * (h ^ 2 * B ^ 2) ≤ n) (x : Fin n → E) :
    |Real.log (likelihood g (h * (√n)⁻¹) n x) -
      (h * scoreSum g n x - h ^ 2 / 2 * empMean (fun y => g y ^ 2) n x)| ≤
        2 * (|h| * B) ^ 3 * (√n)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  set c : ℝ := h * (√n)⁻¹ with hc
  have hcabs : |c| = |h| * (√n)⁻¹ := by rw [hc, abs_mul, abs_inv, abs_of_pos hs]
  have hcB : |c| * B ≤ 1 / 2 := by
    have h1 : 2 * (|h| * B) ≤ √n := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (2 * (|h| * B)) ^ 2 = 4 * (|h| ^ 2 * B ^ 2) := by ring
        _ = 4 * (h ^ 2 * B ^ 2) := by rw [sq_abs]
        _ ≤ n := hn
    rw [hcabs, show |h| * (√n)⁻¹ * B = (|h| * B) / √n by rw [div_eq_mul_inv]; ring,
      div_le_iff₀ hs]
    linarith
  have hy : ∀ i, |c * g (x i)| ≤ |c| * B := fun i => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.bound _) (abs_nonneg c)
  have hne : ∀ i ∈ Finset.univ, 1 + c * g (x i) ≠ 0 := fun i _ => by
    have h1 := (abs_le.mp ((hy i).trans hcB)).1
    linarith
  have hc2 : c ^ 2 = h ^ 2 * (n : ℝ)⁻¹ := by rw [hc, mul_pow, inv_pow, hsq]
  have hsum : h * scoreSum g n x - h ^ 2 / 2 * empMean (fun y => g y ^ 2) n x =
      ∑ i, (c * g (x i) - (c * g (x i)) ^ 2 / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    simp only [mul_pow]
    rw [← Finset.mul_sum, hc2, scoreSum, empMean, hc]
    ring
  rw [likelihood, Real.log_prod hne, hsum, ← Finset.sum_sub_distrib]
  calc |∑ i, (Real.log (1 + c * g (x i)) - (c * g (x i) - (c * g (x i)) ^ 2 / 2))|
      ≤ ∑ i, |Real.log (1 + c * g (x i)) - (c * g (x i) - (c * g (x i)) ^ 2 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 2 * (|c| * B) ^ 3 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (abs_log_one_add_sub_le ((hy i).trans hcB)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hy i) 3) (by norm_num)
    _ = 2 * (|h| * B) ^ 3 * (√n)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcabs]
        have h2 : (n : ℝ) * ((√n)⁻¹) ^ 3 = (√n)⁻¹ := by
          nth_rewrite 1 [← hsq]
          field_simp
        calc (n : ℝ) * (2 * (|h| * (√n)⁻¹ * B) ^ 3) =
              2 * (|h| * B) ^ 3 * ((n : ℝ) * ((√n)⁻¹) ^ 3) := by ring
          _ = 2 * (|h| * B) ^ 3 * (√n)⁻¹ := by rw [h2]

variable [IsProbabilityMeasure P]

 
theorem variance_empMean {f : E → ℝ} (hf : MemLp f 2 P) (n : ℕ) :
    Var[empMean f n; Measure.pi fun _ : Fin n => P] = Var[f; P] / n := by
  have h1 := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => f) fun _ => hf
  have h2 : (∑ i, fun x : Fin n → E => f (x i)) = fun x => ∑ i, f (x i) := by
    funext x
    rw [Finset.sum_apply]
  rw [h2] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h3 : empMean f n = fun x => (n : ℝ)⁻¹ * (fun x : Fin n → E => ∑ i, f (x i)) x := rfl
  rw [h3, variance_const_mul, h1]
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · rw [h, zero_mul, mul_zero, div_zero]
  · field_simp

theorem measure_le_abs_empMean_sub_le_variance {φ : E → ℝ} (hφ : Measurable φ)
    (hL : MemLp φ 2 P) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => P) {x | δ ≤ |empMean φ n x - ∫ y, φ y ∂P|} ≤
      ENNReal.ofReal (Var[φ; P] / δ ^ 2 * (n : ℝ)⁻¹) := by
  have hi : Integrable φ P := hL.integrable (by norm_num)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hML : MemLp (empMean φ n) 2 (Measure.pi fun _ : Fin n => P) := by
    refine MemLp.const_mul ?_ _
    exact memLp_finsetSum _ fun i _ => hL.comp_measurePreserving (measurePreserving_eval _ i)
  have hmean : ∫ x, empMean φ n x ∂(Measure.pi fun _ : Fin n => P) = ∫ y, φ y ∂P := by
    simp only [empMean]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin n => P) (i := i) hi]
    have h1 : ∀ i : Fin n, ∫ x : Fin n → E, φ (x i) ∂(Measure.pi fun _ : Fin n => P) =
        ∫ y, φ y ∂P := fun i =>
      integral_comp_eval (μ := fun _ : Fin n => P) (i := i) hφ.aestronglyMeasurable
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvar : Var[empMean φ n; Measure.pi fun _ : Fin n => P] = Var[φ; P] * (n : ℝ)⁻¹ := by
    rw [variance_empMean hL n, div_eq_mul_inv]
  have h := meas_ge_le_variance_div_sq hML hδ
  rw [hmean, hvar] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

 
theorem tendsto_measure_empMean {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x | δ ≤ |empMean φ n x - ∫ y, φ y ∂P|})
      atTop (𝓝 0) := by
  have hL : MemLp φ 2 P := MemLp.of_bound hφ.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Var[φ; P] / δ ^ 2 * (n : ℝ)⁻¹)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Var[φ; P] / δ ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Var[φ; P] / δ ^ 2)
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact measure_le_abs_empMean_sub_le_variance hφ hL hn hδ

 
theorem IsBoundedScore.tendsto_measure_log_likelihood (hg : IsBoundedScore P g B) (h : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x |
      δ ≤ |Real.log (likelihood g (h * (√n)⁻¹) n x) - (h * scoreSum g n x - h ^ 2 / 2)|})
      atTop (𝓝 0) := by
  set η : ℝ := δ / (h ^ 2 + 1) with hη
  have hη0 : 0 < η := by positivity
  have hLLN := tendsto_measure_empMean (P := P) (φ := fun y => g y ^ 2)
    (hg.measurable.pow_const 2) (C := B ^ 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg.bound x) 2) hη0
  rw [hg.second] at hLLN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLLN
    (Eventually.of_forall fun _ => zero_le) ?_
  have hrem : Tendsto (fun n : ℕ => 2 * (|h| * B) ^ 3 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.const_mul (2 * (|h| * B) ^ 3)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * (h ^ 2 * B ^ 2)),
    hrem.eventually (eventually_lt_nhds (show 0 < δ / 2 by positivity))] with n hpos hn hsmall
  refine measure_mono fun x hx => ?_
  have hx' : δ ≤ |Real.log (likelihood g (h * (√n)⁻¹) n x) -
    (h * scoreSum g n x - h ^ 2 / 2)| := hx
  change η ≤ |empMean (fun y => g y ^ 2) n x - 1|
  by_contra hlt
  have hlt' := not_le.mp hlt
  have h1 := hg.abs_log_likelihood_sub_le hpos hn x
  have h2 : Real.log (likelihood g (h * (√n)⁻¹) n x) - (h * scoreSum g n x - h ^ 2 / 2) =
      (Real.log (likelihood g (h * (√n)⁻¹) n x) -
        (h * scoreSum g n x - h ^ 2 / 2 * empMean (fun y => g y ^ 2) n x)) -
      h ^ 2 / 2 * (empMean (fun y => g y ^ 2) n x - 1) := by ring
  rw [h2] at hx'
  have h3 := hx'.trans (abs_sub _ _)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ h ^ 2 / 2 by positivity)] at h3
  have h4 : h ^ 2 / 2 * |empMean (fun y => g y ^ 2) n x - 1| ≤ δ / 2 := by
    calc h ^ 2 / 2 * |empMean (fun y => g y ^ 2) n x - 1| ≤ h ^ 2 / 2 * η :=
          mul_le_mul_of_nonneg_left hlt'.le (by positivity)
      _ ≤ (h ^ 2 + 1) / 2 * η := mul_le_mul_of_nonneg_right (by linarith) hη0.le
      _ = δ / 2 := by
          rw [hη]
          field_simp
  linarith



theorem tendsto_measure_add_le_exp {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {R : ∀ n, Measure (𝒳 n)} {L D : ∀ n, 𝒳 n → ℝ} (hL : ∀ n, Measurable (L n))
    (hpos : ∀ᶠ n in atTop, ∀ x, 0 < L n x)
    (hmass : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (L n x) ∂(R n) ≤ 1)
    (hlog : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => R n {x | δ ≤ |Real.log (L n x) - D n x|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => R n {x | L n x + ε ≤ Real.exp (D n x)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, hM1, hMη⟩ : ∃ M : ℝ, 1 ≤ M ∧ (ENNReal.ofReal M)⁻¹ ≤ η / 2 := by
    rcases eq_or_ne η ∞ with rfl | hne
    · exact ⟨1, le_rfl, by simp [ENNReal.top_div_of_ne_top]⟩
    · have h0 : 0 < (η / 2).toReal :=
        ENNReal.toReal_pos (ENNReal.half_pos hη.ne').ne' (ENNReal.div_lt_top hne (by simp)).ne
      refine ⟨max 1 (η / 2).toReal⁻¹, le_max_left _ _, ?_⟩
      calc (ENNReal.ofReal (max 1 (η / 2).toReal⁻¹))⁻¹
          ≤ (ENNReal.ofReal (η / 2).toReal⁻¹)⁻¹ :=
            ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        _ = ENNReal.ofReal (η / 2).toReal := by rw [ENNReal.ofReal_inv_of_pos h0, inv_inv]
        _ = η / 2 := ENNReal.ofReal_toReal (ENNReal.div_lt_top hne (by simp)).ne
  have hM0 : 0 < M := by linarith
  set δ : ℝ := Real.log (1 + ε / (2 * M)) with hδ
  have hr : 0 < ε / (2 * M) := by positivity
  have hδ0 : 0 < δ := Real.log_pos (by linarith)
  have hexpδ : Real.exp δ = 1 + ε / (2 * M) := Real.exp_log (by linarith)
  have hev := (ENNReal.tendsto_nhds_zero.mp (hlog δ hδ0)) (η / 2) (ENNReal.half_pos hη.ne')
  filter_upwards [hpos, hmass, hev] with n hp hm hs
  have hsub : {x | L n x + ε ≤ Real.exp (D n x)} ⊆
      {x | ENNReal.ofReal M ≤ ENNReal.ofReal (L n x)} ∪
        {x | δ ≤ |Real.log (L n x) - D n x|} := by
    intro x hx
    have hx' : L n x + ε ≤ Real.exp (D n x) := hx
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 : L n x < M := by
      by_contra hge
      exact hcon.1 (ENNReal.ofReal_le_ofReal (not_lt.mp hge))
    have h2 : |Real.log (L n x) - D n x| < δ := not_le.mp hcon.2
    have h3 : D n x ≤ Real.log (L n x) + δ := by linarith [(abs_lt.mp h2).1]
    have h4 : Real.exp (D n x) ≤ L n x * (1 + ε / (2 * M)) := by
      calc Real.exp (D n x) ≤ Real.exp (Real.log (L n x) + δ) := Real.exp_le_exp.mpr h3
        _ = L n x * (1 + ε / (2 * M)) := by rw [Real.exp_add, Real.exp_log (hp x), hexpδ]
    have h5 : L n x * (ε / (2 * M)) ≤ ε / 2 := by
      calc L n x * (ε / (2 * M)) ≤ M * (ε / (2 * M)) :=
            mul_le_mul_of_nonneg_right h1.le hr.le
        _ = ε / 2 := by field_simp
    linarith
  calc R n {x | L n x + ε ≤ Real.exp (D n x)}
      ≤ R n {x | ENNReal.ofReal M ≤ ENNReal.ofReal (L n x)} +
        R n {x | δ ≤ |Real.log (L n x) - D n x|} := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add ?_ hs
        refine (meas_ge_le_lintegral_div (hL n).ennreal_ofReal.aemeasurable
          (ENNReal.ofReal_pos.mpr hM0).ne' ENNReal.ofReal_ne_top).trans ?_
        refine le_trans ?_ hMη
        rw [ENNReal.div_eq_inv_mul]
        exact mul_le_of_le_one_right' hm
    _ = η := ENNReal.add_halves η



theorem IsBoundedScore.tendsto_measure_likelihood_add_le (hg : IsBoundedScore P g B) (h : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x |
      likelihood g (h * (√n)⁻¹) n x + ε ≤ Real.exp (h * scoreSum g n x - h ^ 2 / 2)})
      atTop (𝓝 0) := by
  refine tendsto_measure_add_le_exp (R := fun n => Measure.pi fun _ : Fin n => P)
    (L := fun n => likelihood g (h * (√n)⁻¹) n) (D := fun n x => h * scoreSum g n x - h ^ 2 / 2)
    (fun n => measurable_likelihood hg.measurable _ n) ?_ ?_
    (fun δ hδ => hg.tendsto_measure_log_likelihood h hδ) hε
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (4 * (h ^ 2 * B ^ 2))] with n hn x
    have hB := hg.nonneg
    have h1 : |2 * h * (√(n : ℝ))⁻¹| * B ≤ 1 := local_scale_le (by linarith)
    refine Finset.prod_pos fun i _ => ?_
    have h2 : |h * (√(n : ℝ))⁻¹ * g (x i)| ≤ |h * (√(n : ℝ))⁻¹| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg.bound _) (abs_nonneg _)
    have h3 : |2 * h * (√(n : ℝ))⁻¹| = 2 * |h * (√(n : ℝ))⁻¹| := by
      rw [mul_assoc, abs_mul, abs_two]
    rw [h3] at h1
    linarith [(abs_le.mp h2).1]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * B ^ 2)] with n hn
    exact (hg.lintegral_likelihood (local_scale_le hn) n).le

end CovarianceLoss.GaussianInterval
