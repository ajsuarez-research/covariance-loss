import CovarianceLoss.GaussianInterval.RowSumCLT











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

 
theorem norm_cexp_sub_quadratic_le_sq (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤ 4 * y ^ 2 := by
  have h2 : ‖(y : ℂ) ^ 2 / 2‖ = y ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  refine (norm_add_le _ _).trans ?_
  rw [h2]
  linarith [norm_cexp_sub_linear_le y, sq_nonneg y]



theorem norm_cexp_remainder_le (t z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖Complex.exp (((t * z : ℝ) : ℂ) * Complex.I) - 1 - ((t * z : ℝ) : ℂ) * Complex.I +
      ((t * z : ℝ) : ℂ) ^ 2 / 2‖ ≤
        4 * |t| ^ 3 * ε * z ^ 2 + 4 * t ^ 2 * if ε < |z| then z ^ 2 else 0 := by
  split_ifs with h
  · refine (norm_cexp_sub_quadratic_le_sq (t * z)).trans ?_
    have h1 : 0 ≤ 4 * |t| ^ 3 * ε * z ^ 2 := by positivity
    rw [mul_pow]
    linarith
  · refine (norm_cexp_sub_quadratic_le (t * z)).trans ?_
    have h2 : |z| ^ 3 ≤ ε * z ^ 2 := by
      rw [← sq_abs z]
      calc |z| ^ 3 = |z| * |z| ^ 2 := by ring
        _ ≤ ε * |z| ^ 2 := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
    rw [abs_mul, mul_pow, mul_zero, add_zero]
    calc 4 * (|t| ^ 3 * |z| ^ 3) = 4 * |t| ^ 3 * |z| ^ 3 := by ring
      _ ≤ 4 * |t| ^ 3 * (ε * z ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * |t| ^ 3 * ε * z ^ 2 := by ring

section Single

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {Z : Ω → ℝ}

private theorem integrable_character (hZ : Measurable Z) (t : ℝ) :
    Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I)) Q := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

private theorem character_sub_one_eq (hZ : Measurable Z) (h2 : MemLp Z 2 Q)
    (hmean : ∫ x, Z x ∂Q = 0) (t : ℝ) :
    (∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1 =
      ∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q := by
  have hc := integrable_character (Q := Q) hZ t
  have hl : Integrable (fun x => ((t * Z x : ℝ) : ℂ) * Complex.I) Q :=
    (((h2.integrable (by norm_num)).const_mul t).ofReal).mul_const _
  have hc1 : Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1) Q :=
    hc.sub (integrable_const _)
  rw [integral_sub hc1 hl, integral_sub hc (integrable_const _), integral_mul_const,
    integral_complex_ofReal, integral_const_mul, hmean]
  simp

private theorem norm_character_sub_one_le (hZ : Measurable Z) (h2 : MemLp Z 2 Q)
    (hmean : ∫ x, Z x ∂Q = 0) (t : ℝ) :
    ‖(∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1‖ ≤
      3 * t ^ 2 * ∫ x, Z x ^ 2 ∂Q := by
  rw [character_sub_one_eq hZ h2 hmean]
  calc ‖∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q‖
      ≤ ∫ x, 3 * t ^ 2 * Z x ^ 2 ∂Q := by
        refine norm_integral_le_of_norm_le (h2.integrable_sq.const_mul _)
          (ae_of_all _ fun x => (norm_cexp_sub_linear_le _).trans (le_of_eq ?_))
        ring
    _ = 3 * t ^ 2 * ∫ x, Z x ^ 2 ∂Q := integral_const_mul _ _

private theorem measurableSet_large (hZ : Measurable Z) (ε : ℝ) :
    MeasurableSet {x | ε < |Z x|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ)

private theorem norm_character_remainder_le (hZ : Measurable Z) (h2 : MemLp Z 2 Q)
    (hmean : ∫ x, Z x ∂Q = 0) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1 +
      ((t ^ 2 / 2 * ∫ x, Z x ^ 2 ∂Q : ℝ) : ℂ)‖ ≤
        4 * |t| ^ 3 * ε * (∫ x, Z x ^ 2 ∂Q) +
          4 * t ^ 2 * ∫ x in {x | ε < |Z x|}, Z x ^ 2 ∂Q := by
  have hS := measurableSet_large hZ ε
  have hsq := h2.integrable_sq
  have hc1 : Integrable (fun x => Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
      ((t * Z x : ℝ) : ℂ) * Complex.I) Q :=
    ((integrable_character hZ t).sub (integrable_const _)).sub
      ((((h2.integrable (by norm_num)).const_mul t).ofReal).mul_const _)
  have h : (fun x => ((t * Z x : ℝ) : ℂ) ^ 2 / 2) = fun x => ((t ^ 2 / 2 * Z x ^ 2 : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  have hq : Integrable (fun x => ((t * Z x : ℝ) : ℂ) ^ 2 / 2) Q := by
    rw [h]
    exact (hsq.const_mul _).ofReal
  have he : (∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q) - 1 +
      ((t ^ 2 / 2 * ∫ x, Z x ^ 2 ∂Q : ℝ) : ℂ) =
      ∫ x, (Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * Z x : ℝ) : ℂ) * Complex.I + ((t * Z x : ℝ) : ℂ) ^ 2 / 2) ∂Q := by
    rw [integral_add hc1 hq, ← character_sub_one_eq hZ h2 hmean, h, integral_complex_ofReal,
      integral_const_mul]
  have hi : Integrable (({x | ε < |Z x|} : Set Ω).indicator fun x => Z x ^ 2) Q :=
    hsq.indicator hS
  rw [he, ← integral_indicator hS, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hsq.const_mul _) (hi.const_mul _)]
  refine norm_integral_le_of_norm_le ((hsq.const_mul _).add (hi.const_mul _))
    (ae_of_all _ fun x => (norm_cexp_remainder_le t (Z x) hε).trans (le_of_eq ?_))
  simp only [indicator_apply, mem_ofPred_eq]

private theorem second_moment_le (hZ : Measurable Z) (h2 : MemLp Z 2 Q) (ε : ℝ) :
    ∫ x, Z x ^ 2 ∂Q ≤ ε ^ 2 + ∫ x in {x | ε < |Z x|}, Z x ^ 2 ∂Q := by
  have hS := measurableSet_large hZ ε
  have hi : Integrable (({x | ε < |Z x|} : Set Ω).indicator fun x => Z x ^ 2) Q :=
    h2.integrable_sq.indicator hS
  have h1 : ∫ _x, ε ^ 2 ∂Q = ε ^ 2 := by simp
  calc ∫ x, Z x ^ 2 ∂Q
      ≤ ∫ x, (ε ^ 2 + ({x | ε < |Z x|} : Set Ω).indicator (fun x => Z x ^ 2) x) ∂Q := by
        refine integral_mono h2.integrable_sq ((integrable_const _).add hi) fun x => ?_
        simp only [indicator_apply, mem_ofPred_eq]
        split_ifs with h
        · linarith [sq_nonneg ε]
        · rw [add_zero, ← sq_abs (Z x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h) 2
    _ = ε ^ 2 + ∫ x in {x | ε < |Z x|}, Z x ^ 2 ∂Q := by
        rw [integral_add (integrable_const _) hi, h1, integral_indicator hS]

private theorem norm_character_le_one (t : ℝ) :
    ‖∫ x, Complex.exp (((t * Z x : ℝ) : ℂ) * Complex.I) ∂Q‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Complex.norm_exp_ofReal_mul_I]
  · simp

end Single

section Array

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {Ω : ∀ n, ι n → Type*}
  [∀ n i, MeasurableSpace (Ω n i)] {Q : ∀ n i, Measure (Ω n i)}
  [∀ n i, IsProbabilityMeasure (Q n i)] {Z : ∀ n i, Ω n i → ℝ} {v : ℝ≥0}

 
theorem eventually_second_moment_le (hZ : ∀ n i, Measurable (Z n i))
    (h2 : ∀ n i, MemLp (Z n i) 2 (Q n i))
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∑ i, ∫ x in {x | ε < |Z n i x|}, Z n i x ^ 2 ∂(Q n i)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ i, ∫ x, Z n i x ^ 2 ∂(Q n i) ≤ δ := by
  have hε : 0 < √(δ / 2) := Real.sqrt_pos.2 (by positivity)
  filter_upwards [(hlind _ hε).eventually (gt_mem_nhds (half_pos hδ))] with n hn i
  have h1 := second_moment_le (hZ n i) (h2 n i) √(δ / 2)
  have h3 : ∫ x in {x | √(δ / 2) < |Z n i x|}, Z n i x ^ 2 ∂(Q n i) ≤
      ∑ i, ∫ x in {x | √(δ / 2) < |Z n i x|}, Z n i x ^ 2 ∂(Q n i) :=
    Finset.single_le_sum (f := fun i => ∫ x in {x | √(δ / 2) < |Z n i x|}, Z n i x ^ 2 ∂(Q n i))
      (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.sq_sqrt (by positivity)] at h1
  linarith



theorem tendsto_rowSum_of_lindeberg (hZ : ∀ n i, Measurable (Z n i))
    (h2 : ∀ n i, MemLp (Z n i) 2 (Q n i))
    (hmean : ∀ᶠ n in atTop, ∀ i, ∫ x, Z n i x ∂(Q n i) = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ x, Z n i x ^ 2 ∂(Q n i)) atTop (𝓝 (v : ℝ)))
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∑ i, ∫ x in {x | ε < |Z n i x|}, Z n i x ^ 2 ∂(Q n i)) atTop (𝓝 0)) :
    Tendsto (fun n => ((Measure.pi (Q n)).map fun x => ∑ i, Z n i (x i)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  simp only [charFun_rowSum (hZ _)]
  set s : ∀ n, ι n → ℝ := fun n i => ∫ x, Z n i x ^ 2 ∂(Q n i) with hs
  set w : ∀ n, ι n → ℂ :=
    fun n i => (∫ x, Complex.exp (((t * Z n i x : ℝ) : ℂ) * Complex.I) ∂(Q n i)) - 1 with hw
  have hs0 : ∀ n i, 0 ≤ s n i := fun n i => integral_nonneg fun x => sq_nonneg _
  have hsmall := fun {δ : ℝ} (hδ : 0 < δ) => eventually_second_moment_le hZ h2 hlind hδ
  have hbdd : ∀ᶠ n in atTop, ∑ i, s n i ≤ v + 1 :=
    (hvar.eventually (gt_mem_nhds (lt_add_one (v : ℝ)))).mono fun _ h => h.le
  have h1 : Tendsto (fun n => ∑ i, w n i + ((t ^ 2 / 2 * ∑ i, s n i : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (norm_nonneg _),
      fun δ hδ => ?_⟩
    obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * |t| ^ 3 * ε * (v + 1) ≤ δ / 2 := by
      refine ⟨δ / 2 / (4 * |t| ^ 3 * (v + 1) + 1), by positivity, ?_⟩
      have h4 : 4 * |t| ^ 3 * (δ / 2 / (4 * |t| ^ 3 * (v + 1) + 1)) * (v + 1) =
          δ / 2 * ((4 * |t| ^ 3 * (v + 1)) / (4 * |t| ^ 3 * (v + 1) + 1)) := by ring
      rw [h4]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    have h5 : Tendsto (fun n => 4 * t ^ 2 *
        ∑ i, ∫ x in {x | ε < |Z n i x|}, Z n i x ^ 2 ∂(Q n i)) atTop (𝓝 0) := by
      simpa using (hlind ε hε).const_mul (4 * t ^ 2)
    filter_upwards [hmean, hbdd, h5.eventually (gt_mem_nhds (half_pos hδ))] with n h0 hb h6
    have he : ∑ i, w n i + ((t ^ 2 / 2 * ∑ i, s n i : ℝ) : ℂ) =
        ∑ i, (w n i + ((t ^ 2 / 2 * s n i : ℝ) : ℂ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      push_cast
      rfl
    rw [he]
    calc ‖∑ i, (w n i + ((t ^ 2 / 2 * s n i : ℝ) : ℂ))‖
        ≤ ∑ i, (4 * |t| ^ 3 * ε * s n i +
            4 * t ^ 2 * ∫ x in {x | ε < |Z n i x|}, Z n i x ^ 2 ∂(Q n i)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            norm_character_remainder_le (hZ n i) (h2 n i) (h0 i) t hε)
      _ = 4 * |t| ^ 3 * ε * (∑ i, s n i) +
            4 * t ^ 2 * ∑ i, ∫ x in {x | ε < |Z n i x|}, Z n i x ^ 2 ∂(Q n i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ < δ := by
          have h7 : 4 * |t| ^ 3 * ε * (∑ i, s n i) ≤ 4 * |t| ^ 3 * ε * (v + 1) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          linarith
  have hsum : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 (((-(t ^ 2 / 2 * v) : ℝ)) : ℂ)) := by
    have h3 : Tendsto (fun n => ((t ^ 2 / 2 * ∑ i, s n i : ℝ) : ℂ)) atTop
        (𝓝 ((t ^ 2 / 2 * v : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hvar.const_mul _)
    simpa using h1.sub h3
  have hsq : Tendsto (fun n => ∑ i, ‖w n i‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
      (Finset.sum_nonneg fun i _ => sq_nonneg _), fun δ hδ => ?_⟩
    obtain ⟨η, hη, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ 9 * t ^ 4 * (η * (v + 1)) < δ := by
      refine ⟨δ / (9 * t ^ 4 * (v + 1) + 1), by positivity, ?_⟩
      have h4 : 9 * t ^ 4 * (δ / (9 * t ^ 4 * (v + 1) + 1) * (v + 1)) =
          δ * ((9 * t ^ 4 * (v + 1)) / (9 * t ^ 4 * (v + 1) + 1)) := by ring
      rw [h4]
      refine mul_lt_of_lt_one_right hδ ?_
      rw [div_lt_one (by positivity)]
      linarith
    filter_upwards [hmean, hbdd, hsmall hη] with n h0 hb h3
    refine lt_of_le_of_lt ?_ hηδ
    calc ∑ i, ‖w n i‖ ^ 2 ≤ ∑ i, 9 * t ^ 4 * (η * s n i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := norm_character_sub_one_le (hZ n i) (h2 n i) (h0 i) t
          calc ‖w n i‖ ^ 2 ≤ (3 * t ^ 2 * s n i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
            _ = 9 * t ^ 4 * (s n i * s n i) := by ring
            _ ≤ 9 * t ^ 4 * (η * s n i) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right (h3 i) (hs0 n i)
      _ = 9 * t ^ 4 * (η * ∑ i, s n i) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 9 * t ^ 4 * (η * (v + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hη.le) (by positivity)
  have hdiff : Tendsto (fun n => ∏ i, (1 + w n i) - Complex.exp (∑ i, w n i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [hmean, hsmall (δ := 1 / (3 * t ^ 2 + 1)) (by positivity)] with n h0 h3
    refine norm_prod_one_add_sub_exp_le _ (fun i _ => ?_) fun i _ => ?_
    · rw [hw, add_sub_cancel]
      exact norm_character_le_one t
    · refine (norm_character_sub_one_le (hZ n i) (h2 n i) (h0 i) t).trans ?_
      refine (mul_le_mul_of_nonneg_left (h3 i) (by positivity)).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
  have hexp : Tendsto (fun n => Complex.exp (∑ i, w n i)) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ))) :=
    (Complex.continuous_exp.tendsto _).comp hsum
  have hfin := hdiff.add hexp
  rw [charFun_gaussianReal]
  have he : Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ) =
      Complex.exp (t * (0 : ℝ) * Complex.I - (v : ℝ≥0) * t ^ 2 / 2) := by
    congr 1
    push_cast
    ring
  rw [← he]
  refine (hfin.congr fun n => ?_).trans (by rw [zero_add])
  rw [sub_add_cancel]
  exact Finset.prod_congr rfl fun i _ => by rw [hw, add_sub_cancel]



theorem tendsto_rowSum_of_bounded (hZ : ∀ n i, Measurable (Z n i)) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hb : ∀ n i x, |Z n i x| ≤ c n)
    (hmean : ∀ᶠ n in atTop, ∀ i, ∫ x, Z n i x ∂(Q n i) = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ x, Z n i x ^ 2 ∂(Q n i)) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((Measure.pi (Q n)).map fun x => ∑ i, Z n i (x i)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine tendsto_rowSum_of_lindeberg hZ (fun n i => MemLp.of_bound (hZ n i).aestronglyMeasurable
    (c n) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb n i x)) hmean hvar fun ε hε => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with n hn
  refine (Finset.sum_eq_zero fun i _ => ?_).symm
  have h1 : {x | ε < |Z n i x|} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => absurd ((hb n i x).trans hn.le) (not_le.2 hx)
  rw [h1, setIntegral_empty]

end Array

end CovarianceLoss.GaussianInterval
