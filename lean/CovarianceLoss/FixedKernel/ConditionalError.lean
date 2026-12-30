import CovarianceLoss.FixedKernel.FeatureLoss















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace Topology

universe u

section Series

variable {E : Type u} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {κ : ℕ → Measure E} [∀ j, IsProbabilityMeasure (κ j)]
  {g : ℕ → E → H} {w : ℕ → ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
 
theorem memLp_eval (hg : ∀ j, MemLp (g j) 2 (κ j)) (j : ℕ) :
    MemLp (fun y : ℕ → E => g j (y j)) 2 (Measure.infinitePi κ) :=
  (hg j).comp_measurePreserving (measurePreserving_eval_infinitePi κ j)

 
theorem integral_inner_eval {i j : ℕ} (hij : i ≠ j) (hg : ∀ j, MemLp (g j) 2 (κ j))
    (h0 : ∀ j, ∫ y, g j y ∂(κ j) = 0) :
    ∫ y, ⟪g i (y i), g j (y j)⟫ ∂(Measure.infinitePi κ) = 0 := by
  have hi : iIndepFun (fun (i : ℕ) (y : ℕ → E) => y i) (Measure.infinitePi κ) :=
    iIndepFun_infinitePi (P := κ) (X := fun _ => id) fun _ => measurable_id
  have he (i : ℕ) : (Measure.infinitePi κ).map (fun y => y i) = κ i :=
    (measurePreserving_eval_infinitePi κ i).map_eq
  have hint (i : ℕ) : Integrable (g i) ((Measure.infinitePi κ).map fun y => y i) := by
    rw [he i]
    exact (hg i).integrable (by norm_num)
  have h1 := (hi.indepFun hij).integral_bilin_comp_comp (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable (hint i) (hint j) (innerSL ℝ)
  have h2 : ∫ y : ℕ → E, g i (y i) ∂(Measure.infinitePi κ) = 0 := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hint i).aestronglyMeasurable, he i,
      h0 i]
  rw [h2, map_zero] at h1
  exact h1

 
theorem integral_norm_sq_partial (hg : ∀ j, MemLp (g j) 2 (κ j))
    (h0 : ∀ j, ∫ y, g j y ∂(κ j) = 0) (n : ℕ) :
    ∫ y, ‖∑ j ∈ range n, w j • g j (y j)‖ ^ 2 ∂(Measure.infinitePi κ) =
      ∑ j ∈ range n, w j ^ 2 * ∫ y, ‖g j y‖ ^ 2 ∂(κ j) := by
  have hL (j : ℕ) : MemLp (fun y : ℕ → E => w j • g j (y j)) 2 (Measure.infinitePi κ) :=
    (memLp_eval hg j).const_smul (w j)
  have hS (n : ℕ) : MemLp (fun y : ℕ → E => ∑ j ∈ range n, w j • g j (y j)) 2
      (Measure.infinitePi κ) := memLp_finsetSum _ fun j _ => hL j
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 (y : ℕ → E) : ‖∑ j ∈ range (n + 1), w j • g j (y j)‖ ^ 2 =
        ‖∑ j ∈ range n, w j • g j (y j)‖ ^ 2 +
          2 * ⟪∑ j ∈ range n, w j • g j (y j), w n • g n (y n)⟫ + ‖w n • g n (y n)‖ ^ 2 := by
      rw [sum_range_succ, norm_add_sq_real]
    have h2 : Integrable (fun y : ℕ → E => ⟪∑ j ∈ range n, w j • g j (y j), w n • g n (y n)⟫)
        (Measure.infinitePi κ) := integrable_inner_of_memLp (hS n) (hL n)
    have h3 : ∫ y : ℕ → E, ⟪∑ j ∈ range n, w j • g j (y j), w n • g n (y n)⟫
        ∂(Measure.infinitePi κ) = 0 := by
      simp_rw [sum_inner]
      rw [integral_finsetSum _ fun j _ => integrable_inner_of_memLp (hL j) (hL n)]
      refine sum_eq_zero fun j hj => ?_
      have h4 (y : ℕ → E) : ⟪w j • g j (y j), w n • g n (y n)⟫ =
          w j * w n * ⟪g j (y j), g n (y n)⟫ := by
        rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
      simp_rw [h4]
      rw [integral_const_mul, integral_inner_eval (mem_range.1 hj).ne hg h0, mul_zero]
    have h5 : ∫ y : ℕ → E, ‖w n • g n (y n)‖ ^ 2 ∂(Measure.infinitePi κ) =
        w n ^ 2 * ∫ y, ‖g n y‖ ^ 2 ∂(κ n) := by
      have h6 (y : ℕ → E) : ‖w n • g n (y n)‖ ^ 2 = w n ^ 2 * ‖g n (y n)‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp_rw [h6]
      rw [integral_const_mul]
      congr 1
      have h7 : (Measure.infinitePi κ).map (fun y : ℕ → E => y n) = κ n :=
        (measurePreserving_eval_infinitePi κ n).map_eq
      have h9 := integral_map (μ := Measure.infinitePi κ) (φ := fun y : ℕ → E => y n)
        (f := fun y => ‖g n y‖ ^ 2) (measurable_pi_apply n).aemeasurable (by
          rw [h7]
          exact (hg n).norm.integrable_sq.aestronglyMeasurable)
      rw [h7] at h9
      exact h9.symm
    have h8 : Integrable (fun y : ℕ → E => ‖∑ j ∈ range n, w j • g j (y j)‖ ^ 2 +
        2 * ⟪∑ j ∈ range n, w j • g j (y j), w n • g n (y n)⟫) (Measure.infinitePi κ) :=
      (hS n).norm.integrable_sq.add (h2.const_mul 2)
    simp_rw [h1]
    rw [integral_add h8 (hL n).norm.integrable_sq,
      integral_add (hS n).norm.integrable_sq (h2.const_mul 2), integral_const_mul, h3, mul_zero,
      add_zero, ih, h5, sum_range_succ]



theorem integral_norm_sq_tsum (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ n, ∑ j ∈ range n, w j ≤ 1)
    (hgm : ∀ j, StronglyMeasurable (g j)) (hg : ∀ j, MemLp (g j) 2 (κ j))
    (h0 : ∀ j, ∫ y, g j y ∂(κ j) = 0) (hs : Summable fun j => w j * ∫ y, ‖g j y‖ ^ 2 ∂(κ j)) :
    ∫ y, ‖∑' j, w j • g j (y j)‖ ^ 2 ∂(Measure.infinitePi κ) =
      ∑' j, w j ^ 2 * ∫ y, ‖g j y‖ ^ 2 ∂(κ j) := by
  set μ := Measure.infinitePi κ with hμ
  let G : (ℕ → E) → ℝ≥0∞ := fun y => ∑' j, ENNReal.ofReal (w j * ‖g j (y j)‖ ^ 2)
  have hterm (j : ℕ) : Measurable fun y : ℕ → E => ENNReal.ofReal (w j * ‖g j (y j)‖ ^ 2) :=
    ((((hgm j).norm.pow 2).measurable.comp (measurable_pi_apply j)).const_mul _).ennreal_ofReal
  have hGm : Measurable G := Measurable.tsum hterm
  have hsq (j : ℕ) : Integrable (fun y : ℕ → E => ‖g j (y j)‖ ^ 2) μ :=
    (memLp_eval hg j).norm.integrable_sq
  have hsqv (j : ℕ) : ∫ y : ℕ → E, ‖g j (y j)‖ ^ 2 ∂μ = ∫ y, ‖g j y‖ ^ 2 ∂(κ j) := by
    have h7 : μ.map (fun y : ℕ → E => y j) = κ j :=
      (measurePreserving_eval_infinitePi κ j).map_eq
    have h9 := integral_map (μ := μ) (φ := fun y : ℕ → E => y j)
      (f := fun y => ‖g j y‖ ^ 2) (measurable_pi_apply j).aemeasurable
      ((hgm j).norm.pow 2).aestronglyMeasurable
    rw [h7] at h9
    exact h9.symm
  have hGi : ∫⁻ y, G y ∂μ ≠ ∞ := by
    have h1 : ∫⁻ y, G y ∂μ = ∑' j, ENNReal.ofReal (w j * ∫ y, ‖g j y‖ ^ 2 ∂(κ j)) := by
      rw [lintegral_tsum fun j => (hterm j).aemeasurable]
      refine tsum_congr fun j => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((hsq j).const_mul _)
        (ae_of_all _ fun y => mul_nonneg (hw j) (sq_nonneg _)), integral_const_mul, hsqv j]
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hw j)
      (integral_nonneg fun y => sq_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  have hfin : ∀ᵐ y ∂μ, G y < ∞ := ae_lt_top hGm hGi
  have hsum {y : ℕ → E} (hy : G y < ∞) : Summable fun j => w j * ‖g j (y j)‖ ^ 2 :=
    (ENNReal.summable_toReal hy.ne).congr fun j =>
      ENNReal.toReal_ofReal (mul_nonneg (hw j) (sq_nonneg _))
  have hGr {y : ℕ → E} (hy : G y < ∞) : (G y).toReal = ∑' j, w j * ‖g j (y j)‖ ^ 2 := by
    rw [ENNReal.tsum_toReal_eq fun j => ENNReal.ofReal_ne_top]
    exact tsum_congr fun j => ENNReal.toReal_ofReal (mul_nonneg (hw j) (sq_nonneg _))
  have hbound {y : ℕ → E} (hy : G y < ∞) (n : ℕ) :
      (∑ j ∈ range n, w j * ‖g j (y j)‖) ^ 2 ≤ (G y).toReal := by
    have h1 : (∑ j ∈ range n, w j * ‖g j (y j)‖) ^ 2 ≤
        (∑ j ∈ range n, w j) * ∑ j ∈ range n, w j * ‖g j (y j)‖ ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw j)
        (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) fun j _ => le_of_eq (by ring)
    have h2 : 0 ≤ ∑ j ∈ range n, w j * ‖g j (y j)‖ ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    have h3 : ∑ j ∈ range n, w j * ‖g j (y j)‖ ^ 2 ≤ (G y).toReal := by
      rw [hGr hy]
      exact (hsum hy).sum_le_tsum _ fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    refine h1.trans ((mul_le_mul_of_nonneg_right (hw1 n) h2).trans ?_)
    rwa [one_mul]
  have hser {y : ℕ → E} (hy : G y < ∞) : Summable fun j => w j • g j (y j) := by
    refine Summable.of_norm ?_
    refine summable_of_sum_range_le (c := (G y).toReal + 1) (fun j => norm_nonneg _) fun n => ?_
    have h1 : ∑ j ∈ range n, ‖w j • g j (y j)‖ = ∑ j ∈ range n, w j * ‖g j (y j)‖ :=
      sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_of_nonneg (hw j)]
    rw [h1]
    nlinarith [hbound hy n, sq_nonneg (∑ j ∈ range n, w j * ‖g j (y j)‖ - 1)]
  have hlim : Tendsto (fun n => ∫ y, ‖∑ j ∈ range n, w j • g j (y j)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ y, ‖∑' j, w j • g j (y j)‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => (G y).toReal) (fun n => ?_)
      (integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGi) (fun n => ?_) ?_
    · exact ((memLp_finsetSum (range n) fun j _ =>
        (memLp_eval hg j).const_smul (w j)).norm.integrable_sq).aestronglyMeasurable
    · filter_upwards [hfin] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hbound hy n)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hw j)]
    · filter_upwards [hfin] with y hy
      exact ((hser hy).hasSum.tendsto_sum_nat.norm).pow 2
  have hw2 (j : ℕ) : w j ≤ 1 :=
    (single_le_sum (fun i _ => hw i) (self_mem_range_succ j)).trans (hw1 (j + 1))
  have hs2 : Summable fun j => w j ^ 2 * ∫ y, ‖g j y‖ ^ 2 ∂(κ j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _)
      (integral_nonneg fun y => sq_nonneg _)) (fun j => ?_) hs
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => sq_nonneg _)
    nlinarith [hw j, hw2 j]
  exact tendsto_nhds_unique hlim (hs2.hasSum.tendsto_sum_nat.congr fun n =>
    (integral_norm_sq_partial hg h0 n).symm)

end Series

section Weights

variable {F : Type*} [MeasurableSpace F]

 
theorem hasSum_rawStick {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {ω : ℕ → ℝ × F} {f : F → H} (hf : StronglyMeasurable f) (hi : Integrable f (rawStick ω)) :
    HasSum (fun j => (stickWeight ω j).toReal • f (ω j).2) (∫ x, f x ∂(rawStick ω)) := by
  have h := hasSum_integral_measure (μ := fun j => stickWeight ω j • Measure.dirac (ω j).2) hi
  have e : (fun j => ∫ x, f x ∂(stickWeight ω j • Measure.dirac (ω j).2)) =
      fun j => (stickWeight ω j).toReal • f (ω j).2 :=
    funext fun j => by rw [integral_smul_measure, integral_dirac' _ _ hf]
  rw [e] at h
  exact h

theorem sum_toReal_stickWeight_le (ω : ℕ → ℝ × F) (n : ℕ) :
    ∑ j ∈ range n, (stickWeight ω j).toReal ≤ 1 := by
  have h1 : ∑' j, stickWeight ω j ≤ 1 := by
    have h := rawStick_le_one ω
    rw [rawStick_apply _ MeasurableSet.univ] at h
    simpa only [measure_univ, mul_one] using h
  have h2 (j : ℕ) : stickWeight ω j ≠ ∞ :=
    (((le_tsum _ j).trans h1).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_sum fun j _ => h2 j]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact (sum_le_tsum _).trans h1

end Weights

section Coupling

variable {E : Type u} [MeasurableSpace E] {K : Kernel E E} [IsMarkovKernel K] {s : ℝ}
  {q : Measure E} [IsProbabilityMeasure q] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
theorem map_location (hs : 0 < s) (j : ℕ) : (stickSource s q).map (fun ω => (ω j).2) = q := by
  have := isProbabilityMeasureBeta hs (zero_lt_one' ℝ)
  have h2 : (stickSource s q).map (fun ω => ω j) = (betaMeasure s 1).prod q :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (betaMeasure s 1).prod q) j
  have h3 := Measure.map_map (μ := stickSource s q) measurable_snd
    (show Measurable fun ω : ℕ → ℝ × E => ω j from measurable_pi_apply j)
  rw [h2] at h3
  exact h3.symm.trans Measure.snd_prod

variable [StandardBorelSpace E] [Nonempty E]



theorem ae_ae_sub_eq_tsum (hs : 0 < s) (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) :
    ∀ᵐ ω ∂(stickSource s q), ∀ᵐ y ∂(drawRows (K.comap Prod.snd measurable_snd) ω),
      ∫ z, Φ z ∂(atomDraw ω y : Measure E) - ∫ z, Φ z ∂(directing K ω : Measure E) =
        ∑' j, (stickWeight ω j).toReal • (Φ (y j) - ∫ z, Φ z ∂K (ω j).2) := by
  have := isProbabilityMeasure_stickSource hs q
  filter_upwards [Measure.ae_ae_of_ae_compProd (ae_sub_eq hs hq hΦ hi), ae_rawStick_univ hs q]
    with ω hω hu
  rw [Kernel.prod_apply] at hω
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hω).exists
  filter_upwards [hx] with y hy
  have hy' : Integrable Φ (atomDraw ω y : Measure E) ∧ Integrable Φ (directing K ω : Measure E) ∧
      ∫ z, Φ z ∂(atomDraw ω y : Measure E) - ∫ z, Φ z ∂(directing K ω : Measure E) =
        ∫ r, residual K Φ r ∂(pairDraw ω y : Measure (E × E)) := hy
  obtain ⟨hy1, hy2, hy3⟩ := hy'
  have hu2 : rawStick (fun j => ((ω j).1, ((ω j).2, y j))) Set.univ = 1 := by
    rw [rawStick_apply _ MeasurableSet.univ] at hu ⊢
    simp only [measure_univ, mul_one] at hu ⊢
    exact hu
  have e : (pairDraw ω y : Measure (E × E)) = rawStick fun j => ((ω j).1, ((ω j).2, y j)) :=
    stick_eq hu2
  have e1 : (atomDraw ω y : Measure E) = (pairDraw ω y : Measure (E × E)).map Prod.snd :=
    congrArg (fun r : ProbabilityMeasure E => (r : Measure E)) (atomDraw_eq ω y)
  have e2 : (stick ω : Measure E) = (pairDraw ω y : Measure (E × E)).map Prod.fst :=
    congrArg (fun r : ProbabilityMeasure E => (r : Measure E)) (stick_eq_pairDraw ω y)
  have hr1 : Integrable (fun r : E × E => Φ r.2) (pairDraw ω y : Measure (E × E)) := by
    rw [e1] at hy1
    exact (integrable_map_measure hΦ.aestronglyMeasurable measurable_snd.aemeasurable).1 hy1
  have hr2 : Integrable (fun r : E × E => ∫ z, Φ z ∂K r.1) (pairDraw ω y : Measure (E × E)) := by
    have h1 : Integrable (fun x => ∫ z, Φ z ∂K x) (stick ω : Measure E) :=
      integrable_feature_mean (M := K) hy2
    rw [e2] at h1
    exact (integrable_map_measure hΦ.integral_kernel.aestronglyMeasurable
      measurable_fst.aemeasurable).1 h1
  have hr : Integrable (residual K Φ) (pairDraw ω y : Measure (E × E)) := hr1.sub hr2
  rw [e] at hr
  rw [hy3, e]
  exact (hasSum_rawStick (stronglyMeasurable_residual hΦ) hr).tsum_eq.symm



theorem ae_integral_norm_sq_coupling (hs : 0 < s) (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) :
    ∀ᵐ ω ∂(stickSource s q),
      ∫ y, ‖∫ z, Φ z ∂(atomDraw ω y : Measure E) - ∫ z, Φ z ∂(directing K ω : Measure E)‖ ^ 2
          ∂(drawRows (K.comap Prod.snd measurable_snd) ω) =
        ∑' j, (stickWeight ω j).toReal ^ 2 * featureVariance (K (ω j).2) Φ := by
  have := isProbabilityMeasure_stickSource hs q
  have hv : Integrable (fun x => featureVariance (K x) Φ) q := (invariant_variance hq hi).2.1
  have hvm : StronglyMeasurable fun x => featureVariance (K x) Φ :=
    (hΦ.norm.pow 2).integral_kernel.sub (hΦ.integral_kernel.norm.pow 2)
  have h1 : ∀ᵐ x ∂q, MemLp Φ 2 (K x) := by
    have h2 : Integrable (fun y => ‖Φ y‖ ^ 2) (K ∘ₘ q) := by
      rw [hq]
      exact hi.norm.integrable_sq
    filter_upwards [Measure.ae_integrable_of_integrable_comp h2] with x hx
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hx
  have h3 : ∀ᵐ ω ∂(stickSource s q), ∀ j, MemLp Φ 2 (K (ω j).2) := by
    refine ae_all_iff.2 fun j => ?_
    refine ae_of_ae_map (p := fun x => MemLp Φ 2 (K x)) (measurable_pi_apply j).snd.aemeasurable ?_
    rw [map_location hs j]
    exact h1
  have h4 : ∀ᵐ ω ∂(stickSource s q),
      Integrable (fun x => featureVariance (K x) Φ) (stick ω : Measure E) := by
    have h5 : Integrable (fun x => featureVariance (K x) Φ) (evaluation E ∘ₘ stickLaw s hs q) := by
      rwa [evaluation_comp_stickLaw]
    exact ae_of_ae_map measurable_stick.aemeasurable (Measure.ae_integrable_of_integrable_comp h5)
  filter_upwards [ae_ae_sub_eq_tsum hs hq hΦ hi, ae_rawStick_univ hs q, h3, h4] with ω hω hu h5 h6
  have e : (stick ω : Measure E) = rawStick ω := stick_eq hu
  rw [e] at h6
  have h7 : Summable fun j => (stickWeight ω j).toReal * featureVariance (K (ω j).2) Φ :=
    (hasSum_rawStick hvm h6).summable
  have h8 (j : ℕ) : ∫ y, ‖Φ y - ∫ z, Φ z ∂K (ω j).2‖ ^ 2 ∂K (ω j).2 =
      featureVariance (K (ω j).2) Φ := (featureVariance_eq (h5 j)).symm
  have h9 : ∫ y, ‖∫ z, Φ z ∂(atomDraw ω y : Measure E) -
        ∫ z, Φ z ∂(directing K ω : Measure E)‖ ^ 2
          ∂(drawRows (K.comap Prod.snd measurable_snd) ω) =
      ∫ y, ‖∑' j, (stickWeight ω j).toReal • (Φ (y j) - ∫ z, Φ z ∂K (ω j).2)‖ ^ 2
        ∂(Measure.infinitePi fun j => K (ω j).2) :=
    integral_congr_ae (hω.mono fun y hy => congrArg (fun v : H => ‖v‖ ^ 2) hy)
  have h10 := integral_norm_sq_tsum (κ := fun j => K (ω j).2)
    (g := fun j y => Φ y - ∫ z, Φ z ∂K (ω j).2) (w := fun j => (stickWeight ω j).toReal)
    (fun j => ENNReal.toReal_nonneg) (sum_toReal_stickWeight_le ω)
    (fun j => hΦ.sub stronglyMeasurable_const) (fun j => (h5 j).sub (memLp_const _))
    (fun j => by
      rw [integral_sub ((h5 j).integrable (by norm_num)) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self])
    (by simpa only [h8] using h7)
  rw [h9, h10]
  exact tsum_congr fun j => by rw [h8 j]

 
theorem UsesKernel.ae_integral_norm_sq_rowCoupling {a : ℝ} {R : HarmonicRule E a}
    (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ ω ∂(stickSource (a + n) (R.opinion n x)),
      ∫ y, ‖∫ z, Φ z ∂(atomDraw ω y : Measure E) - ∫ z, Φ z ∂(directing K ω : Measure E)‖ ^ 2
          ∂(drawRows (K.comap Prod.snd measurable_snd) ω) =
        ∑' j, (stickWeight ω j).toReal ^ 2 * featureVariance (K (ω j).2) Φ :=
  ae_integral_norm_sq_coupling (by positivity) (h.comp_opinion n x) hΦ hi

end Coupling

end CovarianceLoss.FixedKernel
