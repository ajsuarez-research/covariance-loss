import CovarianceLoss.FixedKernel.RowCouplingMean










namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E]

 
theorem map_zero_shiftDraws (ν : Measure (ℝ × E)) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => (ω 0, shiftDraws ω)) =
      ν.prod (Measure.infinitePi fun _ : ℕ => ν) := by
  have hi : iIndepFun (fun i (ω : ℕ → ℝ × E) => ω i) (Measure.infinitePi fun _ : ℕ => ν) :=
    iIndepFun_infinitePi (X := fun _ x => x) (P := fun _ : ℕ => ν) (by fun_prop)
  have hd : Disjoint ({0} : Set ℕ) (Set.Ioi 0) := by simp
  have ht := hi.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  have ha : Measurable fun u : ({0} : Set ℕ) → ℝ × E => u ⟨0, rfl⟩ := measurable_pi_apply _
  have hb : Measurable fun (v : Set.Ioi (0 : ℕ) → ℝ × E) (i : ℕ) => v ⟨i + 1, Nat.succ_pos i⟩ :=
    Measurable.of_eval fun i => measurable_pi_apply (⟨i + 1, Nat.succ_pos i⟩ : Set.Ioi (0 : ℕ))
  have hind : IndepFun (fun ω => ω 0) shiftDraws (Measure.infinitePi fun _ : ℕ => ν) :=
    ht.comp ha hb
  refine (hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    measurable_shiftDraws.aemeasurable).trans ?_
  rw [Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0, iid_shift ν]

omit [MeasurableSpace E] in
 
theorem tsum_sq_stickWeight_step (ω : ℕ → ℝ × E) :
    ∑' j, stickWeight ω j ^ 2 = (1 - retained (ω 0).1) ^ 2 +
      retained (ω 0).1 ^ 2 * ∑' j, stickWeight (shiftDraws ω) j ^ 2 := by
  have h0 : stickWeight ω 0 ^ 2 = (1 - retained (ω 0).1) ^ 2 := by simp [stickWeight]
  rw [← h0]
  refine weighted_series_step _ _ _ fun k => ?_
  rw [stickWeight_succ, mul_pow]

theorem tsum_sq_stickWeight_le_one (ω : ℕ → ℝ × E) : ∑' j, stickWeight ω j ^ 2 ≤ 1 := by
  have h1 : ∑' j, stickWeight ω j = rawStick ω Set.univ := by
    rw [rawStick_apply _ MeasurableSet.univ]
    simp only [measure_univ, mul_one]
  have h2 (j : ℕ) : stickWeight ω j ≤ 1 :=
    (le_tsum (stickWeight ω) j).trans (h1.trans_le (rawStick_le_one ω))
  refine (tsum_le_tsum fun j => ?_).trans (h1.trans_le (rawStick_le_one ω))
  rw [sq]
  exact mul_le_of_le_one_right' (h2 j)

theorem measurable_tsum_sq_stickWeight :
    Measurable fun ω : ℕ → ℝ × E => ∑' j, stickWeight ω j ^ 2 :=
  Measurable.tsum fun j => (measurable_stickWeight j).pow_const 2

theorem retained_of_mem {r : ℝ} (h : 0 < r ∧ r < 1) : retained r = ENNReal.ofReal r := by
  rw [retained, min_eq_left (ENNReal.ofReal_lt_one.mpr h.2).le]

theorem lintegral_sq_retained {s : ℝ} (hs : 0 < s) :
    ∫⁻ r, retained r ^ 2 ∂(betaMeasure s 1) = ENNReal.ofReal (s / (s + 2)) := by
  have := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have h1 : ∫⁻ r, retained r ^ 2 ∂(betaMeasure s 1) =
      ∫⁻ r, ENNReal.ofReal (r ^ 2) ∂(betaMeasure s 1) := by
    refine lintegral_congr_ae ?_
    filter_upwards [beta_open_interval s 1] with r hr
    rw [retained_of_mem hr, ENNReal.ofReal_pow hr.1.le]
  have h2 : Integrable (fun r : ℝ => r ^ 2) (betaMeasure s 1) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [beta_open_interval s 1] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    nlinarith [hr.1, hr.2]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun r => sq_nonneg r),
    beta_second_moment hs (by norm_num : (0 : ℝ) < 1)]
  congr 1
  field_simp
  ring

theorem lintegral_sq_one_sub_retained {s : ℝ} (hs : 0 < s) :
    ∫⁻ r, (1 - retained r) ^ 2 ∂(betaMeasure s 1) =
      ENNReal.ofReal (2 / ((s + 1) * (s + 2))) := by
  have := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have h1 : ∫⁻ r, (1 - retained r) ^ 2 ∂(betaMeasure s 1) =
      ∫⁻ r, ENNReal.ofReal ((1 - r) ^ 2) ∂(betaMeasure s 1) := by
    refine lintegral_congr_ae ?_
    filter_upwards [beta_open_interval s 1] with r hr
    rw [retained_of_mem hr, ENNReal.ofReal_pow (sub_nonneg.2 hr.2.le),
      ENNReal.ofReal_sub 1 hr.1.le, ENNReal.ofReal_one]
  have h2 : Integrable (fun r : ℝ => (1 - r) ^ 2) (betaMeasure s 1) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [beta_open_interval s 1] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hr.1, hr.2]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun r => sq_nonneg _),
    beta_residual_weight hs]

 
theorem lintegral_tsum_sq_stickWeight {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] :
    ∫⁻ ω, ∑' j, stickWeight ω j ^ 2 ∂(stickSource s q) = ENNReal.ofReal (1 / (s + 1)) := by
  have := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have := isProbabilityMeasure_stickSource hs q
  let S : (ℕ → ℝ × E) → ℝ≥0∞ := fun ω => ∑' j, stickWeight ω j ^ 2
  have hS : Measurable S := measurable_tsum_sq_stickWeight
  have hL : ∫⁻ ω, S ω ∂(stickSource s q) ≤ 1 :=
    (lintegral_mono (g := fun _ => 1) fun ω => tsum_sq_stickWeight_le_one ω).trans (by simp)
  have hm : Measurable fun ω : ℕ → ℝ × E => (ω 0, shiftDraws ω) :=
    (measurable_pi_apply 0).prodMk measurable_shiftDraws
  have hr : Measurable fun r : ℝ => (1 - retained r) ^ 2 :=
    (measurable_const.sub measurable_retained).pow_const 2
  have hr' : Measurable fun p : (ℝ × E) × (ℕ → ℝ × E) => (1 - retained p.1.1) ^ 2 :=
    hr.comp measurable_fst.fst
  have hg : Measurable fun p : (ℝ × E) × (ℕ → ℝ × E) =>
      (1 - retained p.1.1) ^ 2 + retained p.1.1 ^ 2 * S p.2 :=
    hr'.add (((measurable_retained.comp measurable_fst.fst).pow_const 2).mul
      (hS.comp measurable_snd))
  have h1 : ∫⁻ ω, S ω ∂(stickSource s q) =
      ∫⁻ p, (1 - retained p.1.1) ^ 2 + retained p.1.1 ^ 2 * S p.2
        ∂(((betaMeasure s 1).prod q).prod (stickSource s q)) := by
    rw [show ((betaMeasure s 1).prod q).prod (stickSource s q) =
      (stickSource s q).map (fun ω => (ω 0, shiftDraws ω)) from (map_zero_shiftDraws _).symm,
      lintegral_map hg hm]
    exact lintegral_congr fun ω => tsum_sq_stickWeight_step ω
  have hfst : (((betaMeasure s 1).prod q).prod (stickSource s q)).map (fun p => p.1.1) =
      betaMeasure s 1 := by
    rw [show (fun p : (ℝ × E) × (ℕ → ℝ × E) => p.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : ∫⁻ p, (1 - retained p.1.1) ^ 2
      ∂(((betaMeasure s 1).prod q).prod (stickSource s q)) =
        ENNReal.ofReal (2 / ((s + 1) * (s + 2))) := by
    rw [← lintegral_sq_one_sub_retained hs]
    nth_rewrite 2 [← hfst]
    rw [lintegral_map hr measurable_fst.fst]
  have h3 : ∫⁻ p, retained p.1.1 ^ 2 * S p.2
      ∂(((betaMeasure s 1).prod q).prod (stickSource s q)) =
        ENNReal.ofReal (s / (s + 2)) * ∫⁻ ω, S ω ∂(stickSource s q) := by
    rw [lintegral_prod_mul (f := fun p : ℝ × E => retained p.1 ^ 2)
      ((measurable_retained.comp measurable_fst).pow_const 2).aemeasurable hS.aemeasurable]
    congr 1
    rw [← lintegral_sq_retained hs]
    nth_rewrite 2 [← show ((betaMeasure s 1).prod q).map Prod.fst = betaMeasure s 1 by
      rw [Measure.map_fst_prod, measure_univ, one_smul]]
    rw [lintegral_map (measurable_retained.pow_const 2) measurable_fst]
  have h4 : ∫⁻ ω, S ω ∂(stickSource s q) = ENNReal.ofReal (2 / ((s + 1) * (s + 2))) +
      ENNReal.ofReal (s / (s + 2)) * ∫⁻ ω, S ω ∂(stickSource s q) := by
    nth_rewrite 1 [h1]
    rw [lintegral_add_left hr', h2, h3]
  change ∫⁻ ω, S ω ∂(stickSource s q) = _
  generalize ∫⁻ ω, S ω ∂(stickSource s q) = L at h4 hL
  have hfin : L ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hL
  have hA : 0 ≤ 2 / ((s + 1) * (s + 2)) := by positivity
  have hB : 0 ≤ s / (s + 2) := by positivity
  have h5 : L.toReal = 2 / ((s + 1) * (s + 2)) + s / (s + 2) * L.toReal := by
    have h6 := congrArg ENNReal.toReal h4
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB] at h6
  have h6 : L.toReal = 1 / (s + 1) := by
    have h7 : L.toReal * 2 * (s + 1) = 2 := by
      field_simp at h5
      nlinarith [h5]
    rw [eq_div_iff (by positivity)]
    linarith
  rw [← ENNReal.ofReal_toReal hfin, h6]

 
theorem integral_tsum_sq_stickWeight {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] :
    ∫ ω, ∑' j, (stickWeight ω j).toReal ^ 2 ∂(stickSource s q) = 1 / (s + 1) := by
  have h1 (ω : ℕ → ℝ × E) : ∑' j, (stickWeight ω j).toReal ^ 2 =
      (∑' j, stickWeight ω j ^ 2).toReal := by
    rw [ENNReal.tsum_toReal_eq fun j => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_tsum (fun j => stickWeight ω j ^ 2) j).trans (tsum_sq_stickWeight_le_one ω))]
    exact tsum_congr fun j => (ENNReal.toReal_pow _ 2).symm
  simp_rw [h1]
  rw [integral_toReal measurable_tsum_sq_stickWeight.aemeasurable (ae_of_all _ fun ω =>
    (tsum_sq_stickWeight_le_one ω).trans_lt ENNReal.one_lt_top),
    lintegral_tsum_sq_stickWeight hs q, ENNReal.toReal_ofReal (by positivity)]

section Error

variable [StandardBorelSpace E] [Nonempty E] {K : Kernel E E} [IsMarkovKernel K]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
theorem integral_norm_sq_coupling_eq_tsum {s : ℝ} (hs : 0 < s) {q : Measure E}
    [IsProbabilityMeasure q] (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    ∫ p, ‖∫ x, Φ x ∂(atomDraw p.1 p.2.2 : Measure E) - ∫ x, Φ x ∂(directing K p.1 : Measure E)‖ ^ 2
        ∂(rowCoupling K s q) =
      (∫ ω, ∑' j, (stickWeight ω j).toReal ^ 2 ∂(stickSource s q)) * kernelLoss q K Φ := by
  rw [integral_norm_sq_coupling hs hq hΦ hi, integral_tsum_sq_stickWeight hs q]
  ring

end Error

end CovarianceLoss.FixedKernel
