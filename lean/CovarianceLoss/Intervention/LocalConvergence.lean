import CovarianceLoss.Intervention.LocalIncrement
import CovarianceLoss.Intervention.SamplingNecessity
import CovarianceLoss.SpectralCollapse.MaximalNorm
import CovarianceLoss.RealL2














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Maximal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → ℝ} {b v : ℕ → ℝ}



theorem lintegral_iSup_sq_le (h : BoundedMartingale μ ℱ S b)
    (hv : ∀ k, ∫ ω, (S (k + 1) ω - S k ω) ^ 2 ∂μ ≤ v k) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (S k ω ^ 2) ∂μ ≤ 4 * ∑' k, ENNReal.ofReal (v k) := by
  let T : ℝ≥0∞ := ∑' k, ENNReal.ofReal (v k)
  change (∫⁻ ω, ⨆ k, ENNReal.ofReal (S k ω ^ 2) ∂μ) ≤ 4 * T
  by_cases hT : T = ⊤
  · rw [hT, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hv0 (k : ℕ) : 0 ≤ v k := (integral_nonneg fun ω => sq_nonneg _).trans (hv k)
  have hbound (n : ℕ) : ∫ ω, ‖S n ω‖ ^ 2 ∂μ ≤ T.toReal := by
    simp only [Real.norm_eq_abs, sq_abs]
    refine (integral_sq_le_sum h hv n).trans ?_
    have hle : ENNReal.ofReal (∑ j ∈ range n, v j) ≤ T := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hv0 j]
      exact sum_le_tsum _
    have hr := ENNReal.toReal_mono hT hle
    rwa [ENNReal.toReal_ofReal (sum_nonneg fun j _ => hv0 j)] at hr
  have hmax := h.lintegral_iSup_norm_sq_le_of_moment_le hbound
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_toReal hT] at hmax
  rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num] at hmax
  simpa only [Real.norm_eq_abs, sq_abs] using hmax

 
theorem eLpNorm_two_eq {E : Type*} [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν = (∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
  exact CovarianceLoss.eLpNorm_two_eq_lintegral_sq hf

 
theorem eLpNorm_two_sq {E : Type*} [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
  rw [eLpNorm_two_eq hf, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

 
theorem ofReal_sq_sub_le {p q : ℝ} {G : ℝ≥0∞} (hp : ENNReal.ofReal (p ^ 2) ≤ G)
    (hq : ENNReal.ofReal (q ^ 2) ≤ G) : ENNReal.ofReal ((p - q) ^ 2) ≤ 4 * G := by
  calc ENNReal.ofReal ((p - q) ^ 2) ≤ ENNReal.ofReal (2 * p ^ 2 + 2 * q ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p + q)])
    _ = 2 * ENNReal.ofReal (p ^ 2) + 2 * ENNReal.ofReal (q ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul zero_le_two]
        norm_num
    _ ≤ 2 * G + 2 * G := add_le_add (mul_le_mul_right hp _) (mul_le_mul_right hq _)
    _ = 4 * G := by rw [← add_mul]; norm_num

 
theorem tendsto_eLpNorm_one {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    {f : ℕ → E → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) ν)
    (h : Tendsto (fun k => eLpNorm (f k) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) 1 ν) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.mul_const (b := ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal -
    1 / (2 : ℝ≥0∞).toReal)) h (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ne_top ν _)))
  rw [zero_mul] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (hf k)

end Maximal

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

 
theorem setLIntegral_step_bound_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) {D : Set E}
    {t : Finset J} (ht : ∀ y ∈ D, 𝒜.index (n + k) y ∈ t) :
    ∫⁻ y in D, ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2 * (Q₀.real (𝒜.cell (n + k) y))⁻¹ *
        𝒜.density a n x y) ∂Q₀ ≤
      ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2) *
        (ENNReal.ofReal (𝒜.densitySup a n x) * t.card) := by
  have h1 (y : E) : ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2 *
      (Q₀.real (𝒜.cell (n + k) y))⁻¹ * 𝒜.density a n x y) ≤
        ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2) * ENNReal.ofReal (𝒜.densitySup a n x) *
          (Q₀ (𝒜.cell (n + k) y))⁻¹ := by
    rw [mul_right_comm, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _)
      (𝒜.density_pos ha n x y).le), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_inv_of_pos (𝒜.cell_real_pos _ _), ofReal_measureReal]
    exact mul_le_mul_left (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (𝒜.density_le_densitySup ha n x y)) _) _
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right
    (setLIntegral_inv_cell_le (𝒜.charges (n + k)).measurable ht) _) _

omit [IsProbabilityMeasure Q₀] in
theorem measurable_sq_pathDensity_sub (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable (Function.uncurry fun (ω : ℕ → E) (y : E) =>
      ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2)) := by
  have h1 : Measurable fun p : (ℕ → E) × E => 𝒜.density a n x p.2 :=
    (𝒜.measurable_density_right n x).comp measurable_snd
  exact (((𝒜.measurable_pathDensity n x k).sub h1).pow_const 2).ennreal_ofReal

omit [IsProbabilityMeasure Q₀] in
theorem measurable_step_bound (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable fun y => ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2 *
      (Q₀.real (𝒜.cell (n + k) y))⁻¹ * 𝒜.density a n x y) := by
  have h1 : Measurable fun y => (Q₀.real (𝒜.cell (n + k) y))⁻¹ :=
    (measurable_of_countable fun j => (Q₀.real (𝒜.index (n + k) ⁻¹' {j}))⁻¹).comp
      (𝒜.charges (n + k)).measurable
  exact ((h1.const_mul _).mul (𝒜.measurable_density_right n x)).ennreal_ofReal

variable [StandardBorelSpace E] [Nonempty E]

 
theorem lintegral_iSup_sq_pathDensity_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2)
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      4 * ∑' k : ℕ, ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2 *
        (Q₀.real (𝒜.cell (n + k) y))⁻¹ * 𝒜.density a n x y) := by
  refine lintegral_iSup_sq_le (𝒜.boundedMartingale_pathDensity ha n x y) fun k => ?_
  simp_rw [sub_sub_sub_cancel_right]
  exact 𝒜.integral_sq_pathDensity_step_le ha n x k y



theorem lintegral_lintegral_iSup_sq_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) {D : Set E}
    {t : ℕ → Finset J} (ht : ∀ k, ∀ y ∈ D, 𝒜.index (n + k) y ∈ t k) :
    ∫⁻ ω, ∫⁻ y in D, ⨆ k,
        ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2) ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      4 * ∑' k : ℕ, ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2) *
        (ENNReal.ofReal (𝒜.densitySup a n x) * (t k).card) := by
  have hm : Measurable (Function.uncurry fun (ω : ℕ → E) (y : E) => ⨆ k,
      ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2)) :=
    Measurable.iSup fun k => 𝒜.measurable_sq_pathDensity_sub n x k
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono fun y => 𝒜.lintegral_iSup_sq_pathDensity_le ha n x y).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_tsum fun k => (𝒜.measurable_step_bound n x k).aemeasurable]
  exact mul_le_mul_right (tsum_le_tsum fun k => 𝒜.setLIntegral_step_bound_le ha n x k (ht k)) _

 
theorem integral_sq_pathDensity_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) :
    ∫ ω, 𝒜.pathDensity a n x k ω y ^ 2 ∂(continuation ((𝒜.rule ha).future n) x) ≤
      𝒜.density a n x y ^ 2 + ∑ j ∈ range k, (a + (n + j : ℕ) + 1)⁻¹ ^ 2 *
        (Q₀.real (𝒜.cell (n + j) y))⁻¹ * 𝒜.density a n x y := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  have h1 := integral_sq_le_sum (𝒜.boundedMartingale_pathDensity ha n x y) (fun j => by
    simp_rw [sub_sub_sub_cancel_right]
    exact 𝒜.integral_sq_pathDensity_step_le ha n x j y) k
  have hL := 𝒜.memLp_pathDensity ha n x k y 2 μ
  have h2 := variance_eq_sub hL
  have h3 := variance_eq_integral hL.aestronglyMeasurable.aemeasurable
  rw [𝒜.integral_pathDensity ha n x k y] at h2 h3
  simp only [Pi.pow_apply] at h2
  linarith



theorem lintegral_sq_pathDensity_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) {D : Set E}
    {t : ℕ → Finset J} (ht : ∀ k, ∀ y ∈ D, 𝒜.index (n + k) y ∈ t k) :
    ∫⁻ ω, ∫⁻ y in D, ENNReal.ofReal (𝒜.pathDensity a n x k ω y ^ 2) ∂Q₀
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      ∫⁻ y in D, ENNReal.ofReal (𝒜.density a n x y ^ 2) ∂Q₀ +
        ∑ j ∈ range k, ENNReal.ofReal ((a + (n + j : ℕ) + 1)⁻¹ ^ 2) *
          (ENNReal.ofReal (𝒜.densitySup a n x) * (t j).card) := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  have hm : Measurable (Function.uncurry fun (ω : ℕ → E) (y : E) =>
      ENNReal.ofReal (𝒜.pathDensity a n x k ω y ^ 2)) :=
    ((𝒜.measurable_pathDensity n x k).pow_const 2).ennreal_ofReal
  have hv0 (j : ℕ) (y : E) : 0 ≤ (a + (n + j : ℕ) + 1)⁻¹ ^ 2 *
      (Q₀.real (𝒜.cell (n + j) y))⁻¹ * 𝒜.density a n x y :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 measureReal_nonneg))
      (𝒜.density_pos ha n x y).le
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 (y : E) : ∫⁻ ω, ENNReal.ofReal (𝒜.pathDensity a n x k ω y ^ 2) ∂μ ≤
      ENNReal.ofReal (𝒜.density a n x y ^ 2) + ∑ j ∈ range k, ENNReal.ofReal
        ((a + (n + j : ℕ) + 1)⁻¹ ^ 2 * (Q₀.real (𝒜.cell (n + j) y))⁻¹ * 𝒜.density a n x y) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (𝒜.memLp_pathDensity ha n x k y 2 μ).integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _), ← ENNReal.ofReal_sum_of_nonneg fun j _ => hv0 j y,
      ← ENNReal.ofReal_add (sq_nonneg _) (sum_nonneg fun j _ => hv0 j y)]
    exact ENNReal.ofReal_le_ofReal (𝒜.integral_sq_pathDensity_le ha n x k y)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left ((𝒜.measurable_density_right n x).pow_const 2).ennreal_ofReal,
    lintegral_finsetSum _ fun j _ => 𝒜.measurable_step_bound n x j]
  exact add_le_add le_rfl (sum_le_sum fun j _ => 𝒜.setLIntegral_step_bound_le ha n x j (ht j))



theorem local_l2_convergence (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hS : ∀ᵐ y ∂Q₀, Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹)
    {D : Set E} {t : ℕ → Finset J} (ht : ∀ k, ∀ y ∈ D, 𝒜.index (n + k) y ∈ t k)
    (hs : Summable fun k : ℕ => (a + (n + k : ℕ) + 1)⁻¹ ^ 2 * ((t k).card : ℝ)) :
    (∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      Tendsto (fun k => eLpNorm (fun y => 𝒜.pathDensity a n x k ω y -
        (𝒜.terminalDensity a n x ω y).toReal) 2 (Q₀.restrict D)) atTop (𝓝 0)) ∧
    Tendsto (fun k => ∫⁻ ω, eLpNorm (fun y => 𝒜.pathDensity a n x k ω y -
      (𝒜.terminalDensity a n x ω y).toReal) 2 (Q₀.restrict D) ^ 2
        ∂(continuation ((𝒜.rule ha).future n) x)) atTop (𝓝 0) := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  set G : (ℕ → E) → E → ℝ≥0∞ := fun ω y => ⨆ k,
    ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2) with hG
  set F : ℕ → (ℕ → E) → ℝ≥0∞ := fun k ω => ∫⁻ y in D, ENNReal.ofReal
    ((𝒜.pathDensity a n x k ω y - (𝒜.terminalDensity a n x ω y).toReal) ^ 2) ∂Q₀ with hF
  have hGm : Measurable (Function.uncurry G) :=
    Measurable.iSup fun k => 𝒜.measurable_sq_pathDensity_sub n x k
  have hdm (k : ℕ) : Measurable (Function.uncurry fun (ω : ℕ → E) (y : E) =>
      𝒜.pathDensity a n x k ω y - (𝒜.terminalDensity a n x ω y).toReal) :=
    (𝒜.measurable_pathDensity n x k).sub (𝒜.measurable_terminalDensity n x).ennreal_toReal
  have hFm (k : ℕ) : Measurable (F k) :=
    ((hdm k).pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hGfin : ∫⁻ ω, ∫⁻ y in D, G ω y ∂Q₀ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (𝒜.lintegral_lintegral_iSup_sq_le ha n x ht)
    refine ENNReal.mul_ne_top (by norm_num) ?_
    have h1 : ∀ k : ℕ, ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2) *
        (ENNReal.ofReal (𝒜.densitySup a n x) * (t k).card) =
          ENNReal.ofReal (𝒜.densitySup a n x) *
            ENNReal.ofReal ((a + (n + k : ℕ) + 1)⁻¹ ^ 2 * ((t k).card : ℝ)) := fun k => by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_natCast]
      ring
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.tsum_ofReal_ne_top
  have hGD : Measurable fun ω => ∫⁻ y in D, G ω y ∂Q₀ := hGm.lintegral_prod_right'
  have key : ∀ᵐ ω ∂μ, (∀ k, F k ω ≤ 4 * ∫⁻ y in D, G ω y ∂Q₀) ∧
      Tendsto (fun k => F k ω) atTop (𝓝 0) := by
    filter_upwards [𝒜.ae_tendsto_terminalDensity ha n x hS,
      𝒜.ae_lintegral_terminalDensity ha n x hS, ae_lt_top hGD hGfin] with ω h1 h2 h3
    have hTm : Measurable (𝒜.terminalDensity a n x ω) :=
      (𝒜.measurable_terminalDensity (a := a) n x).comp
        (g := fun q : (ℕ → E) × E => 𝒜.terminalDensity a n x q.1 q.2) (f := fun y => (ω, y))
        measurable_prodMk_left
    have h4 : ∀ᵐ y ∂Q₀, Tendsto (fun k => 𝒜.pathDensity a n x k ω y) atTop
        (𝓝 (𝒜.terminalDensity a n x ω y).toReal) := by
      filter_upwards [h1, ae_lt_top hTm (h2 ▸ ENNReal.one_ne_top)] with y hy hy'
      refine ((ENNReal.tendsto_toReal hy'.ne).comp hy).congr fun k => ?_
      exact ENNReal.toReal_ofReal (𝒜.pathDensity_pos ha n x k ω y).le
    have h5 : ∀ᵐ y ∂(Q₀.restrict D), ∀ k, ENNReal.ofReal ((𝒜.pathDensity a n x k ω y -
        (𝒜.terminalDensity a n x ω y).toReal) ^ 2) ≤ 4 * G ω y := by
      filter_upwards [ae_restrict_of_ae h4] with y hy k
      have h6 (k : ℕ) : ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2) ≤
          G ω y :=
        le_iSup (fun k => ENNReal.ofReal ((𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2)) k
      have h7 : ENNReal.ofReal (((𝒜.terminalDensity a n x ω y).toReal -
          𝒜.density a n x y) ^ 2) ≤ G ω y :=
        le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
          ((hy.sub_const (𝒜.density a n x y)).pow 2)) h6
      have h8 := ofReal_sq_sub_le (h6 k) h7
      rwa [sub_sub_sub_cancel_right] at h8
    have h9 : ∫⁻ y in D, 4 * G ω y ∂Q₀ = 4 * ∫⁻ y in D, G ω y ∂Q₀ :=
      lintegral_const_mul' _ _ (by norm_num)
    refine ⟨fun k => (lintegral_mono_ae (h5.mono fun y hy => hy k)).trans_eq h9, ?_⟩
    have h10 := tendsto_lintegral_of_dominated_convergence (μ := Q₀.restrict D)
      (F := fun k y => ENNReal.ofReal ((𝒜.pathDensity a n x k ω y -
        (𝒜.terminalDensity a n x ω y).toReal) ^ 2)) (f := fun _ => 0) (fun y => 4 * G ω y)
      (fun k => (((hdm k).comp measurable_prodMk_left).pow_const 2).ennreal_ofReal)
      (fun k => h5.mono fun y hy => hy k)
      (h9 ▸ ENNReal.mul_ne_top (by norm_num) h3.ne) (by
        filter_upwards [ae_restrict_of_ae h4] with y hy
        have h11 := (hy.sub_const (𝒜.terminalDensity a n x ω y).toReal).pow 2
        rw [sub_self, zero_pow two_ne_zero] at h11
        have h12 := (ENNReal.continuous_ofReal.tendsto _).comp h11
        rw [ENNReal.ofReal_zero] at h12
        exact h12)
    rwa [lintegral_zero] at h10
  have hsm (k : ℕ) (ω : ℕ → E) : AEStronglyMeasurable (fun y => 𝒜.pathDensity a n x k ω y -
      (𝒜.terminalDensity a n x ω y).toReal) (Q₀.restrict D) :=
    ((hdm k).comp measurable_prodMk_left).aestronglyMeasurable
  constructor
  · filter_upwards [key] with ω hω
    simp_rw [fun k => eLpNorm_two_eq (hsm k ω)]
    have h1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    exact h1.comp hω.2
  · simp_rw [fun k ω => eLpNorm_two_sq (hsm k ω)]
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => 0)
      (fun ω => 4 * ∫⁻ y in D, G ω y ∂Q₀) hFm (fun k => key.mono fun ω hω => hω.1 k)
      (by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        exact ENNReal.mul_ne_top (by norm_num) hGfin) (key.mono fun ω hω => hω.2)
    rwa [lintegral_zero] at h1

end RefiningPartition

section Grid

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a K : ℝ}



theorem summable_card_meetingCells (ha : 0 < a) (hK : 0 ≤ K)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ) :
    Summable fun k : ℕ =>
      (a + (n + k : ℕ) + 1)⁻¹ ^ 2 * ((meetingCells (J (n + k)) K).card : ℝ) := by
  have h1 : Summable fun i : ℕ => (2 * K + 2) * (cellWidth J i * (a + i + 1) ^ 2)⁻¹ :=
    hs.mul_left _
  have h2 : Summable fun i : ℕ => (a + i + 1)⁻¹ ^ 2 * ((meetingCells (J i) K).card : ℝ) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) h1
    have hw := cellWidth_pos J i
    have h3 : ((meetingCells (J i) K).card : ℝ) ≤ (2 * K + 2) * (cellWidth J i)⁻¹ := by
      have h4 : (1 : ℝ) ≤ (cellWidth J i)⁻¹ := (one_le_inv₀ hw).2 (cellWidth_le_one J i)
      have h5 := card_meetingCells_le hK (J i)
      change ((meetingCells (J i) K).card : ℝ) ≤ 2 * K / cellWidth J i + 2 at h5
      rw [div_eq_mul_inv] at h5
      linarith
    calc (a + i + 1)⁻¹ ^ 2 * ((meetingCells (J i) K).card : ℝ)
        ≤ (a + i + 1)⁻¹ ^ 2 * ((2 * K + 2) * (cellWidth J i)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (2 * K + 2) * (cellWidth J i * (a + i + 1) ^ 2)⁻¹ := by
          rw [mul_inv, inv_pow]
          ring
  exact ((summable_nat_add_iff n).2 h2).congr fun k => by rw [add_comm k n]




theorem grid_local_l2_convergence (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J) (hK : 0 ≤ K)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ) (x : Fin n → ℝ) :
    let 𝒜 := dyadicGrid hQ hJ
    let μ := continuation ((𝒜.rule ha).future n) x
    let ν := Q₀.restrict (Set.Icc (-K) K)
    let R : ℕ → (ℕ → ℝ) → ℝ → ℝ := fun k ω y =>
      𝒜.pathDensity a n x k ω y - (𝒜.terminalDensity a n x ω y).toReal
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧
        ∀ k, ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (𝒜.pathDensity a n x k ω y ^ 2) ∂ν ∂μ ≤ C) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k => eLpNorm (R k ω) 2 ν) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (R k ω) 1 ν) atTop (𝓝 0)) ∧
      Tendsto (fun k => ∫⁻ ω, eLpNorm (R k ω) 2 ν ^ 2 ∂μ) atTop (𝓝 0) := by
  intro 𝒜 μ ν R
  have hsum := summable_card_meetingCells (K := K) ha hK hs n
  have ht : ∀ k, ∀ y ∈ Set.Icc (-K) K, 𝒜.index (n + k) y ∈ meetingCells (J (n + k)) K :=
    fun k y hy => mem_meetingCells_of_mem (J (n + k)) hy
  have h1 := 𝒜.local_l2_convergence ha n x (ae_summable_dyadicGrid ha hQ hJ hs) ht hsum
  refine ⟨?_, ?_, h1.2⟩
  · refine ⟨∫⁻ y, ENNReal.ofReal (𝒜.density a n x y ^ 2) ∂ν +
      ∑' j : ℕ, ENNReal.ofReal ((a + (n + j : ℕ) + 1)⁻¹ ^ 2) *
        (ENNReal.ofReal (𝒜.densitySup a n x) * (meetingCells (J (n + j)) K).card),
      ENNReal.add_ne_top.2 ⟨?_, ?_⟩, fun k => ?_⟩
    · have h2 (y : ℝ) : ENNReal.ofReal (𝒜.density a n x y ^ 2) ≤
          ENNReal.ofReal (𝒜.densitySup a n x ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (𝒜.density_pos ha n x y).le
          (𝒜.density_le_densitySup ha n x y) 2)
      refine ne_top_of_le_ne_top ?_ (lintegral_mono h2)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · have h3 (j : ℕ) : ENNReal.ofReal ((a + (n + j : ℕ) + 1)⁻¹ ^ 2) *
          (ENNReal.ofReal (𝒜.densitySup a n x) * (meetingCells (J (n + j)) K).card) =
            ENNReal.ofReal (𝒜.densitySup a n x) * ENNReal.ofReal
              ((a + (n + j : ℕ) + 1)⁻¹ ^ 2 * ((meetingCells (J (n + j)) K).card : ℝ)) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_natCast]
        ring
      simp_rw [h3]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum.tsum_ofReal_ne_top
    · exact (𝒜.lintegral_sq_pathDensity_le ha n x k ht).trans
        (add_le_add le_rfl (sum_le_tsum _))
  · filter_upwards [h1.1] with ω hω
    refine ⟨hω, tendsto_eLpNorm_one (fun k => ?_) hω⟩
    exact (((𝒜.measurable_pathDensity n x k).sub
      (𝒜.measurable_terminalDensity n x).ennreal_toReal).comp
        measurable_prodMk_left).aestronglyMeasurable

end Grid

end CovarianceLoss.Intervention
